module

public import EthLib.Consensus.Proofs.ForkChoice.RstsDirectHonestHeads
public import EthLib.Consensus.Proofs.ForkChoice.RstsDirectDutySupport
public import EthLib.Consensus.Proofs.ForkChoice.RstsDirectWindows
public import EthLib.Consensus.Proofs.ForkChoice.RstsDirectSigners
public import EthLib.Consensus.Proofs.ForkChoice.RstsDirectTransport
import all EthLib.Consensus.Proofs.ForkChoice.RstsDirectDutyVotes
import all EthLib.Consensus.Proofs.ForkChoice.RstsDirectWindows
import all EthLib.Consensus.Proofs.ForkChoice.RstsDirectSigners
import all EthLib.Consensus.Proofs.ForkChoice.RstsDirectMiddle
import all EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.SourceWindowMargin

/-!
# Proofs: the source surplus of a later receiver after a caller's margin, on rsts runs

A caller confirms a block with a margin over its own window of committees.

A later receiver then has its own surplus over the same source of balances.

Otherwise its justified block descends from the block, or two honest stores collide.

Each store that a delivered vote must reach is read right after a tick of its own.
-/

@[expose] public section

namespace EthLib.Consensus.Models.Network.Direct

open Base Uint64 Models Serialization.Ssz

variable {preset : Preset} {fork : Fork}

variable {config : Config} {checks : SignatureChecks} {sources : BlockSources preset fork}
  {anchorState : BeaconState preset fork} {anchorBlock : BeaconBlock preset fork}
  {assignment : Assignment preset} {genesisTimeMs : UInt64} {anchor : Store preset fork}

/-! ## A delivered honest signature at a later receiver -/

open Framework.RealStsMulticastMultisetLog in
/-- A delivered honest signature reaches a receiver's latest votes, with at least its rank.

The receiver is read right after a tick from the vote's next slot on, up at its two prompts.

The signer is not corrupted at the step of the wire read, nor at the receiver's tick.

Else the receiver's justified block descends from the root, or bounded honest stores collide. -/
private theorem latest_rank_of_signed_direct
    {x : Exec (honestNode config checks sources anchorState anchorBlock assignment genesisTimeMs
      anchor)} {Δ ΔW ΔR : ℕ} (pos : 0 < Δ) (delivery : Delivery x 0 Δ ΔW)
    (hclock : ClockAtTime x.toObservedRun) (hacts : ActsWithinSkew 0 x.toObservedRun)
    (relays : RelaysWithin IsBlockOrEnvelope ΔR x) (unforgeable : UnforgeableOnRun x)
    (noCut : NoCrashDuring x.toObservedRun) (slots : 0 < config.SLOT_DURATION_MS)
    {time : ℕ} (admitted : BlocksAdmitted x 0 (ΔR + Δ) time)
    (votes : ValidatedDutyVotes x time)
    (fits : DelayFits fork config genesisTimeMs (ΔR + Δ)) (prompt : Prompt x time)
    (anchored : getForkchoiceStore config anchorState anchorBlock = .ok anchor)
    (anchorSlot : anchorBlock.slot = anchorState.slot)
    (anchorBoundary : isStartSlotAtEpoch preset anchorBlock.slot = .ok true)
    (chain : ∀ w i k li lk tk, i ≤ k → (x.cfg i).nodes w = some li →
      (x.cfg k).nodes w = some lk → (x.cfg k).clock w = some tk → tk ≤ time →
      lk.st.state.getCheckpointBlock lk.st.state.justifiedCheckpoint.root
        li.st.state.finalizedCheckpoint.epoch = .ok li.st.state.finalizedCheckpoint.root)
    (nonzero : HeldBlockStateRootsNonzero x time)
    {v w a : ValidatorIndex} {j : ℕ} (honestSent : v ∉ (x.cfg j).adv)
    {message : Message preset fork} {attestation : Attestation preset fork}
    (sent : message ∈ sentOf (x.cfg j))
    (signed : (v, attestation.data) ∈ statements config checks anchorState anchorBlock message)
    {next : Slot} {nextTime : UInt64}
    (nextOk : addChecked attestation.data.slot 1 = .ok next)
    (nextTimeOk : computeTimeAtSlotMs config genesisTimeMs next = .ok nextTime)
    -- The receiver came online by the vote's deadline, and is up at the next slot start and before.
    {m t₀ : ℕ} (online : ComesOnlineAt x w m t₀)
    (started : ∀ d, IsAttestationDeadline fork config genesisTimeMs attestation.data.slot d →
      t₀ ≤ d)
    (upBefore : ∃ i t, (x.cfg i).clock w = some t ∧ t + 1 = nextTime.toNat ∧
      (x.cfg i).nodes w ≠ none ∧ w ∉ (x.cfg i).crashed)
    (upAt : ∃ i, (x.cfg i).clock w = some nextTime.toNat ∧ (x.cfg i).nodes w ≠ none ∧
      w ∉ (x.cfg i).crashed)
    -- The receiver is read right after a tick at or after the next slot start.
    {k : ℕ} (acts : x.lbl k = .tick w) (restarts : RestartsBefore x 0 ΔW k w)
    {lk : Local _ _ _} (receiverKnown : (x.cfg (k + 1)).nodes w = some lk)
    (receiverClock : (x.cfg (k + 1)).clock w = some time)
    (boundaryLe : nextTime.toNat ≤ time)
    -- It is restarted long enough before its ticks at slot starts, and just before them.
    (restartsAt : RestartsFromSlots x 0 ΔW w time)
    (restartsBefore : ∀ slot (start : UInt64),
      computeTimeAtSlotMs config genesisTimeMs slot = .ok start → start.toNat ≤ time →
      ∀ t, t + 1 = start.toNat → ∀ j, x.lbl j = .tick w → (x.cfg (j + 1)).clock w = some t →
      RestartsBefore x 0 ΔW j w)
    (upToDate : UpToDate config checks sources time lk.st.view lk.st.state)
    (honest : v ∉ (x.cfg k).adv)
    {root : Root} {rootBlock : BeaconBlock preset fork}
    (known : lk.st.state.blocks[root]? = some rootBlock)
    -- A store with its clock at most the time holds the root, below the voted block.
    {i : ℕ} {la : Local _ _ _} (holderKnown : (x.cfg i).nodes a = some la) {ta : ℕ}
    (holderClock : (x.cfg i).clock a = some ta) (heldTime : ta ≤ time)
    (heldRoot : la.st.state.blocks[root]? = some rootBlock)
    (heldDescends : la.st.state.isAncestor ⟨attestation.data.beaconBlockRoot, .pending⟩
      ⟨root, .pending⟩ = .ok true)
    -- The root must fit each finalized checkpoint that the receiver held by its tick.
    (rootFinal : ∀ k' lk' tk', k' ≤ k + 1 → (x.cfg k').nodes w = some lk' →
      (x.cfg k').clock w = some tk' →
      UpToDate config checks sources tk' lk'.st.view lk'.st.state →
      ((∃ boundary,
        computeStartSlotAtEpoch preset lk'.st.state.finalizedCheckpoint.epoch = .ok boundary ∧
          boundary ≤ rootBlock.slot ∧
        lk.st.state.getCheckpointBlock root lk'.st.state.finalizedCheckpoint.epoch =
          .ok lk'.st.state.finalizedCheckpoint.root) ∨
        -- Otherwise the voted block must fit it in every bounded honest store that holds it.
        ∀ b j' lb tb, (x.cfg j').nodes b = some lb → (x.cfg j').clock b = some tb → tb ≤ time →
          ∀ blk, lb.st.state.blocks[attestation.data.beaconBlockRoot]? = some blk →
          lb.st.state.getCheckpointBlock attestation.data.beaconBlockRoot
            lk'.st.state.finalizedCheckpoint.epoch = .ok lk'.st.state.finalizedCheckpoint.root) ∨
      lk.st.state.isAncestor ⟨lk'.st.state.finalizedCheckpoint.root, .pending⟩
        ⟨root, .pending⟩ = .ok true) :
    ((∃ latest, lk.st.state.latestMessages[v]? = some latest ∧
      (LatestMessage.ofAttestation (fork := fork) attestation).rank ≤ latest.rank) ∨
      -- Otherwise the receiver's justified block descends from the root.
      --
      -- A finalized checkpoint then fits neither the root nor the voted block.
      lk.st.state.isAncestor ⟨lk.st.state.justifiedCheckpoint.root, .pending⟩
        ⟨root, .pending⟩ = .ok true ∧
      ∃ k' lk' tk', k' ≤ k + 1 ∧ (x.cfg k').nodes w = some lk' ∧
        (x.cfg k').clock w = some tk' ∧
        UpToDate config checks sources tk' lk'.st.view lk'.st.state ∧
        ¬ ((∃ boundary,
          computeStartSlotAtEpoch preset lk'.st.state.finalizedCheckpoint.epoch =
            .ok boundary ∧ boundary ≤ rootBlock.slot ∧
          lk.st.state.getCheckpointBlock root lk'.st.state.finalizedCheckpoint.epoch =
            .ok lk'.st.state.finalizedCheckpoint.root) ∨
          ∀ b j' lb tb, (x.cfg j').nodes b = some lb → (x.cfg j').clock b = some tb →
            tb ≤ time → ∀ blk, lb.st.state.blocks[attestation.data.beaconBlockRoot]? = some blk →
            lb.st.state.getCheckpointBlock attestation.data.beaconBlockRoot
              lk'.st.state.finalizedCheckpoint.epoch =
                .ok lk'.st.state.finalizedCheckpoint.root)) ∨
    HonestCollision x time := by
  rcases blocksAgree_or_collision_direct x time with agree | collision
  swap
  · exact .inr collision
  -- The signer made the signature at the deadline of its duty.
  --
  -- So its validated duty vote carries its data.
  obtain ⟨slotTime, deadline, slotTimeOk, deadlineOk, -, signedEpoch, n, l, committee, duty,
    indexed, vote, committees⟩ := exists_dutyVote_of_signed_direct x unforgeable votes fits
      honestSent sent signed nextOk nextTimeOk boundaryLe
  obtain ⟨due, dueOk⟩ := fits.1
  have dueLt := fits.due_lt_slot nextOk slotTimeOk nextTimeOk dueOk
  have beforeBoundary := fits.before_boundary nextOk slotTimeOk nextTimeOk deadlineOk
  obtain ⟨dataSlot, dataEpoch, head, headBlock, headOk, headKnown, dataRoot, -⟩ :=
    vote.data_head_direct anchored (UInt64.le_of_eq anchorSlot) deadlineOk dueOk dueLt
  -- The vote's tick is before the receiver's, as their real times are their readings.
  have voteReal := (tick_at_real_time x hclock hacts vote.atTime vote.tick).1
  have receiverClock₀ : (x.cfg k).clock w = some time :=
    ((x.step_at k).clock_eq (by rw [acts]; intro _; simp) (by rw [acts]; simp)).symm.trans
      receiverClock
  have receiverReal := (tick_at_real_time x hclock hacts receiverClock₀ acts).1
  have voteBefore : n + 1 ≤ k := by
    by_contra! after
    have back := x.stamp_mono (show k + 1 ≤ n + 1 by omega)
    rw [voteReal, receiverReal] at back
    have : time ≤ deadline := by exact_mod_cast back
    omega
  have honestVote : v ∉ (x.cfg (n + 1)).adv := fun bad =>
    honest (Framework.RealStsMulticastMultisetLog.Execution.adv_mono x voteBefore bad)
  -- The duty vote and the signature share the target epoch, so they carry one data.
  obtain ⟨dutySent, dutySigned⟩ := vote.signed_sent_direct anchored
  have sameData := data_eq_of_signed_of_target_epoch_direct x unforgeable noCut slots dutySent
    sent dutySigned signed honestVote honestSent (by rw [dataEpoch, signedEpoch])
  -- The signer's head at the duty is the voted block, which descends from the root.
  have headEq : head.root = attestation.data.beaconBlockRoot := by
    rw [← dataRoot, sameData]
  have dutyTime : deadline ≤ time := by omega
  have reached := (reachable_direct x (fun _ => Store.Reachable.anchor anchored) n v l
    vote.known).1
  have heldReached := (reachable_direct x (fun _ => Store.Reachable.anchor anchored) i a la
    holderKnown).1
  have supports : ∀ h, l.st.state.getHead config = .ok h →
      l.st.state.isAncestor h ⟨root, .pending⟩ = .ok true := by
    intro h hOk
    rw [Store.isAncestor_getHead_root hOk]
    rw [headOk, Except.ok.injEq] at hOk
    subst hOk
    rw [headEq]
    exact Store.isAncestor_of_same_blocks reached
      (agree a v i n la l ta deadline holderKnown holderClock heldTime vote.known vote.atTime
        dutyTime) heldRoot (heldReached.anchorSlot_le (UInt64.le_of_eq anchorSlot) heldRoot)
      ⟨headBlock, by rw [← sameData, dataRoot]; exact headKnown⟩ heldDescends
  -- A fit of the voted block in every bounded honest store is a fit of the signer's head.
  have headFits : ∀ {epoch : Epoch} {checkpoint : Root},
      (∀ b j' (lb : Local _ _ _) tb, (x.cfg j').nodes b = some lb → (x.cfg j').clock b = some tb →
        tb ≤ time → ∀ blk, lb.st.state.blocks[attestation.data.beaconBlockRoot]? = some blk →
        lb.st.state.getCheckpointBlock attestation.data.beaconBlockRoot epoch = .ok checkpoint) →
      ∀ h, l.st.state.getHead config = .ok h →
        l.st.state.getCheckpointBlock h.root epoch = .ok checkpoint := by
    intro epoch checkpoint fit h hOk
    rw [headOk, Except.ok.injEq] at hOk
    subst hOk
    rw [headEq]
    exact fit v n l deadline vote.known vote.atTime dutyTime headBlock
      (by rw [← sameData, dataRoot]; exact headKnown)
  have sameMessage : LatestMessage.ofAttestation (fork := fork) duty =
      LatestMessage.ofAttestation attestation := by
    simp only [LatestMessage.ofAttestation, sameData]
  rcases latest_rank_of_voteAt_direct pos delivery hclock hacts relays unforgeable noCut slots
      admitted fits prompt anchored anchorSlot anchorBoundary chain nonzero vote committees nextOk
      slotTimeOk nextTimeOk deadlineOk online (started deadline deadlineOk) upBefore upAt acts
      restarts receiverKnown receiverClock boundaryLe restartsAt restartsBefore upToDate honest
      known supports
      (fun k' lk' tk' le known' clock' _ current =>
        (rootFinal k' lk' tk' le known' clock' current).imp_left (Or.imp_right headFits)) with
    (⟨latest, found, rank⟩ | ⟨covered, k', lk', tk', le, known', clock', -, current, unfit⟩) |
      collision
  · exact .inl (.inl ⟨latest, found, sameMessage ▸ rank⟩)
  · exact .inl (.inr ⟨covered, k', lk', tk', le, known', clock', current,
      fun fit => unfit (fit.imp_right headFits)⟩)
  · exact .inr collision

/-! ## Later honest votes after a caller's latest vote -/

open Framework.RealStsMulticastMultisetLog in
/-- A receiver's later honest vote has only origins from the caller's slot on, or stores collide.

The caller is read right after a tick at its slot start, up at the slot starts of its epoch.

Its slot-start ticks and the ticks just before them follow its restarts by the catch-up bound.

The voter is not corrupted at the caller's tick, nor at the receiver's. -/
private theorem receiver_origins_fresh_direct
    {x : Exec (honestNode config checks sources anchorState anchorBlock assignment genesisTimeMs
      anchor)} {Δ ΔW ΔR : ℕ} (pos : 0 < Δ) (delivery : Delivery x 0 Δ ΔW)
    (hclock : ClockAtTime x.toObservedRun) (hacts : ActsWithinSkew 0 x.toObservedRun)
    (relays : RelaysWithin IsBlockOrEnvelope ΔR x) (unforgeable : UnforgeableOnRun x)
    (noCut : NoCrashDuring x.toObservedRun) (slots : 0 < config.SLOT_DURATION_MS)
    {time : ℕ} (admitted : BlocksAdmitted x 0 (ΔR + Δ) time)
    (votes : ValidatedDutyVotes x time)
    (fits : DelayFits fork config genesisTimeMs (ΔR + Δ)) (prompt : Prompt x time)
    (anchored : getForkchoiceStore config anchorState anchorBlock = .ok anchor)
    (sound : Invariant anchorState)
    (anchorSlot : anchorBlock.slot = anchorState.slot)
    (anchorBoundary : isStartSlotAtEpoch preset anchorBlock.slot = .ok true)
    (chain : ∀ w i k li lk tk, i ≤ k → (x.cfg i).nodes w = some li →
      (x.cfg k).nodes w = some lk → (x.cfg k).clock w = some tk → tk ≤ time →
      lk.st.state.getCheckpointBlock lk.st.state.justifiedCheckpoint.root
        li.st.state.finalizedCheckpoint.epoch = .ok li.st.state.finalizedCheckpoint.root)
    (nonzero : HeldBlockStateRootsNonzero x time)
    (absent : AnchorParentAbsent x time)
    {u w v : ValidatorIndex}
    -- The caller is read right after a tick of its own, after its restarts by the catch-up bound.
    {n : ℕ} (callerTick : x.lbl n = .tick u) (callerRestarts : RestartsBefore x 0 ΔW n u)
    {lu : Local _ _ _} (callerKnown : (x.cfg (n + 1)).nodes u = some lu) {tu : ℕ}
    (callerClock : (x.cfg (n + 1)).clock u = some tu) (callerTime : tu ≤ time)
    (callerUpToDate : UpToDate config checks sources tu lu.st.view lu.st.state)
    {slot : Slot} {begin : UInt64}
    (beginOk : computeTimeAtSlotMs config genesisTimeMs slot = .ok begin)
    (timeEq : tu = begin.toNat)
    {head : ForkChoiceNode} (headOk : lu.st.state.getHead config = .ok head)
    {historical : Root} {historicalBlock : BeaconBlock preset fork}
    (historicalFound : lu.st.state.blocks[historical]? = some historicalBlock)
    (headHistorical : lu.st.state.isAncestor head ⟨historical, .pending⟩ = .ok true)
    {callerEpoch : Epoch}
    (callerEpochOk : lu.st.state.getCurrentStoreEpoch config = .ok callerEpoch)
    (near : callerEpoch.toNat ≤ (computeEpochAtSlot preset historicalBlock.slot).toNat + 1)
    {epochStart : Slot} {epochStartTime : UInt64}
    (epochStartOk : computeStartSlotAtEpoch preset callerEpoch = .ok epochStart)
    (epochStartTimeOk : computeTimeAtSlotMs config genesisTimeMs epochStart = .ok epochStartTime)
    -- From the caller's epoch on, honest heads descend from the historical block.
    (historyCovers : HonestHeadsCover x 0 ΔW historical epochStartTime.toNat tu)
    -- The caller came online by its epoch's start, and is up at each later slot start and before.
    {o t₀ : ℕ} (callerOnline : ComesOnlineAt x u o t₀) (callerStarted : t₀ ≤ epochStartTime.toNat)
    (callerUp : ∀ s (start : UInt64), computeTimeAtSlotMs config genesisTimeMs s = .ok start →
      epochStartTime.toNat < start.toNat → start.toNat ≤ tu →
      (∃ i, (x.cfg i).clock u = some start.toNat ∧ (x.cfg i).nodes u ≠ none ∧
        u ∉ (x.cfg i).crashed) ∧
      ∃ i t, (x.cfg i).clock u = some t ∧ t + 1 = start.toNat ∧ (x.cfg i).nodes u ≠ none ∧
        u ∉ (x.cfg i).crashed)
    -- It is restarted long enough before its ticks at slot starts, and just before them.
    (callerRestartsAt : RestartsFromSlots x 0 ΔW u tu)
    (callerRestartsBefore : ∀ slot (start : UInt64),
      computeTimeAtSlotMs config genesisTimeMs slot = .ok start → start.toNat ≤ tu →
      ∀ t, t + 1 = start.toNat → ∀ j, x.lbl j = .tick u → (x.cfg (j + 1)).clock u = some t →
      RestartsBefore x 0 ΔW j u)
    -- The voter is not corrupted at the caller's tick.
    (honest : v ∉ (x.cfg n).adv)
    -- The voter's restarts are long enough before its signings from the caller's epoch on.
    (signerRestarts : ∀ n (l : Local _ _ _) t data,
        (x.cfg n).nodes v = some l → (x.cfg n).clock v = some t →
        MaySign config checks sources anchorState anchorBlock assignment genesisTimeMs v t
          l.st.view l.st.state data →
        epochStartTime.toNat ≤ t → t < tu →
        ∀ m < n, x.lbl m = .tick v → (∀ j, m < j → j < n → x.lbl j ≠ .tick v) →
          ∀ lm : Local _ _ _,
            (x.cfg (m + 1)).nodes v = some lm → (x.cfg (m + 1)).clock v = some t →
            lm.st.state = l.st.state → lm.st.view ⊆ l.st.view → RestartsBefore x 0 ΔW m v)
    {attestation : Attestation preset fork}
    (latest : lu.st.state.latestMessages[v]? = some (LatestMessage.ofAttestation attestation))
    (targetEpoch : attestation.data.target.epoch = computeEpochAtSlot preset attestation.data.slot)
    -- The caller's latest vote is from a slot at or after a historical block below its head.
    (voteAbove : (computeEpochAtSlot preset historicalBlock.slot).toNat ≤
      (computeEpochAtSlot preset attestation.data.slot).toNat)
    {received : LatestMessage fork}
    -- The receiver's vote outranks the caller's latest vote.
    (greater : (LatestMessage.ofAttestation (fork := fork) attestation).rank < received.rank)
    -- The receiver is read right after a tick, and the voter is not corrupted there.
    {k : ℕ} (receiverTick : x.lbl k = .tick w) (honestLater : v ∉ (x.cfg k).adv)
    {lw : Local _ _ _} (receiverKnown : (x.cfg (k + 1)).nodes w = some lw) :
    (∀ (later : Attestation preset fork) (laterIn : Message preset fork)
      (laterTime : UInt64), received = LatestMessage.ofAttestation later →
      laterIn ∈ lw.st.view →
      (v, later.data) ∈ statements config checks anchorState anchorBlock laterIn →
      computeTimeAtSlotMs config genesisTimeMs later.data.slot = .ok laterTime →
      tu ≤ laterTime.toNat) ∨
    HonestCollision x time := by
  rcases blocksAgree_or_collision_direct x time with agree | collision
  swap
  · exact .inr collision
  by_cases allFresh : ∀ (later : Attestation preset fork) (laterIn : Message preset fork)
      (laterTime : UInt64), received = LatestMessage.ofAttestation later →
      laterIn ∈ lw.st.view →
      (v, later.data) ∈ statements config checks anchorState anchorBlock laterIn →
      computeTimeAtSlotMs config genesisTimeMs later.data.slot = .ok laterTime →
      tu ≤ laterTime.toNat
  · exact .inl allFresh
  -- Otherwise some origin is older than the call; it then reached the caller first.
  push Not at allFresh
  obtain ⟨later, laterIn, laterTime, receivedEq, laterSeen, laterSigned, laterTimeOk, stale⟩ :=
    allFresh
  subst receivedEq
  -- The ticks corrupt no one, so the voter is honest right after both.
  have honestN : v ∉ (x.cfg (n + 1)).adv := by
    have kept : (x.cfg (n + 1)).adv = (x.cfg n).adv :=
      (x.step_at n).adv_eq (by rw [callerTick]; intro _; simp)
    rwa [kept]
  have honestK : v ∉ (x.cfg (k + 1)).adv := by
    have kept : (x.cfg (k + 1)).adv = (x.cfg k).adv :=
      (x.step_at k).adv_eq (by rw [receiverTick]; intro _; simp)
    rwa [kept]
  have laterSent := view_subset_sentOf x receiverKnown laterSeen
  have laterBefore : later.data.slot < slot := by
    refine UInt64.not_le.mp fun atLeast => ?_
    obtain ⟨begin', beginOk', -, beginLe⟩ := exists_timeAtSlotMs_of_le atLeast laterTimeOk
    rw [beginOk, Except.ok.injEq] at beginOk'
    subst begin'
    have := UInt64.le_iff_toNat_le.mp beginLe
    omega
  -- The signer voted at the deadline of the later slot, from a head above the historical block.
  obtain ⟨signer, -, ls, ts, signerKnown, signerClock, signerDuty⟩ :=
    exists_maySign_of_signed_direct x unforgeable laterSent laterSigned honestK
  have signerAt := signerRestarts signer ls ts _ signerKnown signerClock signerDuty
  obtain ⟨committee, -, deadlineOk, -, signerUpToDate, honestData, -⟩ := signerDuty
  obtain ⟨signerHead, _, _, _, signerHeadOk, _, _, _, made⟩ := honestData
  have laterRoot := (getAttestationData_eq_ok_iff.mp made).2.2.2.1
  have laterEpoch := target_epoch_eq_of_getAttestationData made
  -- The later vote's epoch is past the earlier vote's.
  have epochGreater : computeEpochAtSlot preset attestation.data.slot <
      computeEpochAtSlot preset later.data.slot := by
    by_cases gloas : .glamsterdam ≤ fork
    · -- From Gloas the rank is the slot; one epoch would give one target and one signed data.
      have slotLt : attestation.data.slot < later.data.slot := by
        simpa [LatestMessage.rank, LatestMessage.ofAttestation, gloas] using greater
      have epochLe : computeEpochAtSlot preset attestation.data.slot ≤
          computeEpochAtSlot preset later.data.slot := by
        rw [UInt64.le_iff_toNat_le]
        exact epoch_le_of_slot_le _ _ (UInt64.le_iff_toNat_le.mp (UInt64.le_of_lt slotLt))
      refine UInt64.lt_of_le_of_ne epochLe fun sameEpoch => ?_
      obtain ⟨original, m, seen, sameMessage, signedOriginal, origin⟩ :=
        exists_signed_origin_of_latestMessages_direct x anchored callerKnown latest
      have slotEq : original.data.slot = attestation.data.slot := by
        simpa [LatestMessage.ofAttestation] using congrArg (·.slot gloas) sameMessage.symm
      have targetEq : original.data.target.epoch = later.data.target.epoch := by
        rw [origin.targetEpoch, slotEq, sameEpoch, laterEpoch]
      have dataEq := data_eq_of_signed_of_target_epoch_direct x unforgeable noCut slots
        (view_subset_sentOf x callerKnown seen) laterSent signedOriginal laterSigned honestN
        honestK targetEq
      rw [← dataEq, slotEq] at slotLt
      exact UInt64.lt_irrefl _ slotLt
    · simpa [LatestMessage.rank, LatestMessage.ofAttestation, gloas, targetEpoch, laterEpoch]
        using greater
  -- The later slot is in the caller's epoch, since the earlier vote is after the historical block.
  have laterEpochGe := UInt64.lt_iff_toNat_lt.mp epochGreater
  have startLe : epochStart ≤ later.data.slot := by
    have startNat := (computeStartSlotAtEpoch_ok_iff.mp epochStartOk).2
    rw [UInt64.le_iff_toNat_le, startNat]
    have floor := Nat.div_mul_le_self later.data.slot.toNat preset.SLOTS_PER_EPOCH.toNat
    have scaled := Nat.mul_le_mul_right preset.SLOTS_PER_EPOCH.toNat
      (show callerEpoch.toNat ≤ (computeEpochAtSlot preset later.data.slot).toNat by omega)
    simp only [computeEpochAtSlot, UInt64.toNat_div] at scaled
    exact scaled.trans floor
  -- The deadline is inside the historical cover, and before the call.
  obtain ⟨startTime, due', startOk, dueOk', signerTime⟩ := deadlineOk
  obtain ⟨epochStartTime', epochStartOk', -, epochStartLe⟩ :=
    exists_timeAtSlotMs_of_le startLe startOk
  rw [epochStartTimeOk, Except.ok.injEq] at epochStartOk'
  subst epochStartTime'
  have laterNextFits : later.data.slot.toNat + (1 : UInt64).toNat < 2 ^ 64 := by
    have := slot.toNat_lt
    have := UInt64.lt_iff_toNat_lt.mp laterBefore
    simp only [UInt64.toNat_one]
    omega
  have laterNextOk := addChecked_of_lt laterNextFits
  have laterNextNat := (addChecked_ok_iff.mp laterNextOk).2
  simp only [UInt64.toNat_one] at laterNextNat
  obtain ⟨laterNextTime, laterNextTimeOk, -, laterNextLe⟩ := exists_timeAtSlotMs_of_le
    (slot := later.data.slot + 1)
    (UInt64.le_iff_toNat_le.mpr (by have := UInt64.lt_iff_toNat_lt.mp laterBefore; omega))
    beginOk
  have deadlineBefore := fits.before_boundary laterNextOk startOk laterNextTimeOk
    ⟨startTime, due', startOk, dueOk', signerTime⟩
  have laterNextLeNat := UInt64.le_iff_toNat_le.mp laterNextLe
  have epochStartLeNat := UInt64.le_iff_toNat_le.mp epochStartLe
  have signerBefore : ts < tu := by omega
  have signerAfter : epochStartTime.toNat ≤ ts := by omega
  have signerDescends := historyCovers ts signerAfter signerBefore v signer ls ts signerHead
    signerKnown signerClock rfl (signerAt signerAfter signerBefore) signerUpToDate signerHeadOk
  rw [Store.isAncestor_getHead_root signerHeadOk, ← laterRoot] at signerDescends
  -- The signer holds the historical block, the same block as the caller.
  have signerHistorical : ls.st.state.blocks[historical]? = some historicalBlock := by
    have test := signerDescends
    unfold Store.isAncestor at test
    simp only [bind_ok_iff] at test
    obtain ⟨held, heldOk, _⟩ := test
    have heldFound := Store.block_ok_iff.mp heldOk
    have same := agree v u signer (n + 1) ls lu ts tu signerKnown signerClock (by omega)
      callerKnown callerClock callerTime historical held historicalBlock heldFound historicalFound
    exact same ▸ heldFound
  -- The caller then records the later vote, against its latest vote.
  have fitsHistorical := caller_fits_below_head_direct x anchored sound slots anchorSlot chain
    absent callerKnown callerClock callerTime headOk historicalFound headHistorical callerEpochOk
    near
  -- The caller came online by the later slot's deadline, and is up around the next slot start.
  have nextAfter : epochStartTime.toNat < laterNextTime.toNat := by omega
  have nextLeCaller : laterNextTime.toNat ≤ tu := by omega
  obtain ⟨upAt, upBefore⟩ := callerUp _ laterNextTime laterNextTimeOk nextAfter nextLeCaller
  rcases latest_rank_of_signed_direct (time := tu) pos delivery hclock hacts relays unforgeable
      noCut slots
      (fun a b i j la lb tb known known' clock bounded =>
        admitted a b i j la lb tb known known' clock (bounded.trans callerTime))
      (fun a s c d assigned deadline o' t₀' online' started' bounded =>
        votes a s c d assigned deadline o' t₀' online' started' (bounded.trans callerTime))
      fits (prompt.of_le_direct callerTime) anchored anchorSlot anchorBoundary
      (fun a i j li lj tj le known known' clock bounded =>
        chain a i j li lj tj le known known' clock (bounded.trans callerTime))
      (fun a i l t known clock bounded => nonzero a i l t known clock (bounded.trans callerTime))
      honestK laterSent laterSigned laterNextOk laterNextTimeOk callerOnline
      (fun d dOk => by
        obtain ⟨start', due'', startOk'', _, dEq⟩ := dOk
        rw [startOk, Except.ok.injEq] at startOk''
        subst start'
        omega)
      upBefore upAt callerTick callerRestarts callerKnown callerClock nextLeCaller
      callerRestartsAt callerRestartsBefore callerUpToDate honest historicalFound signerKnown
      signerClock signerBefore.le signerHistorical signerDescends
      (fun k' lk' tk' le known' _ _ => .inl (.inl (fitsHistorical k' le lk' known'))) with
    (⟨again, againOk, againRank⟩ | ⟨-, k', lk', tk', le, known', -, -, unfit⟩) |
      ⟨a, b, i, j, la, lb, ta, tb, knownA, clockA, boundA, knownB, clockB, boundB, rest⟩
  · rw [latest, Option.some.injEq] at againOk
    subst againOk
    exact absurd againRank (UInt64.not_le.mpr greater)
  · exact (unfit (.inl (fitsHistorical k' le lk' known'))).elim
  · exact .inr ⟨a, b, i, j, la, lb, ta, tb, knownA, clockA, boundA.trans callerTime, knownB,
      clockB, boundB.trans callerTime, rest⟩

/-! ## The caller's honest supporters at a later receiver -/

open Framework.RealStsMulticastMultisetLog in
/-- An honest supporter of the caller supports the root at the receiver.

Both are read right after ticks, up at the slot starts that the supporter's votes are owed by.

The supporter is not corrupted at either tick.

Else the receiver's justified block descends from the root, or bounded honest stores collide. -/
private theorem caller_supporter_reaches_direct
    {x : Exec (honestNode config checks sources anchorState anchorBlock assignment genesisTimeMs
      anchor)} {Δ ΔW ΔR : ℕ} (pos : 0 < Δ) (delivery : Delivery x 0 Δ ΔW)
    (hclock : ClockAtTime x.toObservedRun) (hacts : ActsWithinSkew 0 x.toObservedRun)
    (relays : RelaysWithin IsBlockOrEnvelope ΔR x) (unforgeable : UnforgeableOnRun x)
    (noCut : NoCrashDuring x.toObservedRun) (slots : 0 < config.SLOT_DURATION_MS)
    {time : ℕ} (admitted : BlocksAdmitted x 0 (ΔR + Δ) time)
    (votes : ValidatedDutyVotes x time)
    (fits : DelayFits fork config genesisTimeMs (ΔR + Δ)) (prompt : Prompt x time)
    (anchored : getForkchoiceStore config anchorState anchorBlock = .ok anchor)
    (sound : Invariant anchorState)
    (anchorSlot : anchorBlock.slot = anchorState.slot)
    (anchorBoundary : isStartSlotAtEpoch preset anchorBlock.slot = .ok true)
    (chain : ∀ w i k li lk tk, i ≤ k → (x.cfg i).nodes w = some li →
      (x.cfg k).nodes w = some lk → (x.cfg k).clock w = some tk → tk ≤ time →
      lk.st.state.getCheckpointBlock lk.st.state.justifiedCheckpoint.root
        li.st.state.finalizedCheckpoint.epoch = .ok li.st.state.finalizedCheckpoint.root)
    (nonzero : HeldBlockStateRootsNonzero x time)
    (absent : AnchorParentAbsent x time)
    {u w v : ValidatorIndex}
    -- The caller is read right after a tick of its own, after its restarts by the catch-up bound.
    {n : ℕ} (callerTick : x.lbl n = .tick u) (callerRestarts : RestartsBefore x 0 ΔW n u)
    {lu : Local _ _ _} (callerKnown : (x.cfg (n + 1)).nodes u = some lu) {tu : ℕ}
    (callerClock : (x.cfg (n + 1)).clock u = some tu) (callerTime : tu ≤ time)
    (callerUpToDate : UpToDate config checks sources tu lu.st.view lu.st.state)
    {slot : Slot} {begin : UInt64}
    (slotOk : lu.st.state.getCurrentSlot config = .ok slot)
    (beginOk : computeTimeAtSlotMs config genesisTimeMs slot = .ok begin)
    -- The caller reads at the start of its slot.
    (timeEq : tu = begin.toNat)
    {head : ForkChoiceNode} (headOk : lu.st.state.getHead config = .ok head)
    {root : Root} {block parent : BeaconBlock preset fork}
    (found : lu.st.state.blocks[root]? = some block)
    (parentFound : lu.st.state.blocks[block.parentRoot]? = some parent)
    (headDescends : lu.st.state.isAncestor head ⟨root, .pending⟩ = .ok true)
    {historical : Root} {historicalBlock : BeaconBlock preset fork}
    (historicalFound : lu.st.state.blocks[historical]? = some historicalBlock)
    (historicalBelow : lu.st.state.isAncestor ⟨block.parentRoot, .pending⟩
      ⟨historical, .pending⟩ = .ok true)
    {callerEpoch : Epoch}
    (callerEpochOk : lu.st.state.getCurrentStoreEpoch config = .ok callerEpoch)
    (near : callerEpoch.toNat ≤ (computeEpochAtSlot preset historicalBlock.slot).toNat + 1)
    {epochStart : Slot} {epochStartTime : UInt64}
    (epochStartOk : computeStartSlotAtEpoch preset callerEpoch = .ok epochStart)
    (epochStartTimeOk : computeTimeAtSlotMs config genesisTimeMs epochStart = .ok epochStartTime)
    -- From the caller's epoch on, honest heads descend from a block below the parent.
    (historyCovers : HonestHeadsCover x 0 ΔW historical epochStartTime.toNat tu)
    (rootCovers : HonestHeadsCover x 0 ΔW root tu time)
    -- The caller came online by its epoch's start, and is up at each later slot start and before.
    {o t₀ : ℕ} (callerOnline : ComesOnlineAt x u o t₀) (callerStarted : t₀ ≤ epochStartTime.toNat)
    (callerUp : ∀ s (start : UInt64), computeTimeAtSlotMs config genesisTimeMs s = .ok start →
      epochStartTime.toNat < start.toNat → start.toNat ≤ tu →
      (∃ i, (x.cfg i).clock u = some start.toNat ∧ (x.cfg i).nodes u ≠ none ∧
        u ∉ (x.cfg i).crashed) ∧
      ∃ i t, (x.cfg i).clock u = some t ∧ t + 1 = start.toNat ∧ (x.cfg i).nodes u ≠ none ∧
        u ∉ (x.cfg i).crashed)
    -- It is restarted long enough before its ticks at slot starts, and just before them.
    (callerRestartsAt : RestartsFromSlots x 0 ΔW u tu)
    (callerRestartsBefore : ∀ slot (start : UInt64),
      computeTimeAtSlotMs config genesisTimeMs slot = .ok start → start.toNat ≤ tu →
      ∀ t, t + 1 = start.toNat → ∀ j, x.lbl j = .tick u → (x.cfg (j + 1)).clock u = some t →
      RestartsBefore x 0 ΔW j u)
    -- The receiver is read right after a tick of its own, after its restarts by the catch-up bound.
    {k : ℕ} (receiverTick : x.lbl k = .tick w) (receiverRestarts : RestartsBefore x 0 ΔW k w)
    {lw : Local _ _ _} (receiverKnown : (x.cfg (k + 1)).nodes w = some lw)
    (receiverClock : (x.cfg (k + 1)).clock w = some time)
    (upToDate : UpToDate config checks sources time lw.st.view lw.st.state)
    (known : lw.st.state.blocks[root]? = some block)
    (finality : ReceiverFinalityCovers x w (k + 1) root block)
    -- The receiver came online by each deadline from the block's slot on.
    --
    -- It is up at each slot start after a slot from the block's to the caller's, and just before.
    {o' t₁ : ℕ} (receiverOnline : ComesOnlineAt x w o' t₁)
    (receiverStarted : ∀ s d, block.slot ≤ s →
      IsAttestationDeadline fork config genesisTimeMs s d → t₁ ≤ d)
    (receiverUp : ∀ s next (start : UInt64), block.slot ≤ s → s < slot →
      addChecked s 1 = .ok next → computeTimeAtSlotMs config genesisTimeMs next = .ok start →
      (∃ i, (x.cfg i).clock w = some start.toNat ∧ (x.cfg i).nodes w ≠ none ∧
        w ∉ (x.cfg i).crashed) ∧
      ∃ i t, (x.cfg i).clock w = some t ∧ t + 1 = start.toNat ∧ (x.cfg i).nodes w ≠ none ∧
        w ∉ (x.cfg i).crashed)
    -- It is restarted long enough before its ticks at slot starts, and just before them.
    (receiverRestartsAt : RestartsFromSlots x 0 ΔW w time)
    (receiverRestartsBefore : ∀ slot (start : UInt64),
      computeTimeAtSlotMs config genesisTimeMs slot = .ok start → start.toNat ≤ time →
      ∀ t, t + 1 = start.toNat → ∀ j, x.lbl j = .tick w → (x.cfg (j + 1)).clock w = some t →
      RestartsBefore x 0 ΔW j w)
    -- The supporter is not corrupted at the receiver's tick, nor at the caller's.
    (honest : v ∉ (x.cfg n).adv) (honestLater : v ∉ (x.cfg k).adv)
    -- The voter's restarts are long enough before its signings from the caller's epoch on.
    (originRestarts : ∀ n (l : Local _ _ _) t data,
        (x.cfg n).nodes v = some l → (x.cfg n).clock v = some t →
        MaySign config checks sources anchorState anchorBlock assignment genesisTimeMs v t
          l.st.view l.st.state data →
        epochStartTime.toNat ≤ t → t < tu →
        ∀ m < n, x.lbl m = .tick v → (∀ j, m < j → j < n → x.lbl j ≠ .tick v) →
          ∀ lm : Local _ _ _,
            (x.cfg (m + 1)).nodes v = some lm → (x.cfg (m + 1)).clock v = some t →
            lm.st.state = l.st.state → lm.st.view ⊆ l.st.view → RestartsBefore x 0 ΔW m v)
    (signerRestarts : ∀ n (l : Local _ _ _) t data,
        (x.cfg n).nodes v = some l → (x.cfg n).clock v = some t →
        MaySign config checks sources anchorState anchorBlock assignment genesisTimeMs v t
          l.st.view l.st.state data →
        tu ≤ t → t < time →
        ∀ m < n, x.lbl m = .tick v → (∀ j, m < j → j < n → x.lbl j ≠ .tick v) →
          ∀ lm : Local _ _ _,
            (x.cfg (m + 1)).nodes v = some lm → (x.cfg (m + 1)).clock v = some t →
            lm.st.state = l.st.state → lm.st.view ⊆ l.st.view → RestartsBefore x 0 ΔW m v)
    {source : BeaconState preset fork}
    (supporter : v ∈ lu.st.state.supportersOf source ⟨root, .pending⟩) :
    (v ∈ lw.st.state.supportersOf source ⟨root, .pending⟩ ∨
      lw.st.state.isAncestor ⟨lw.st.state.justifiedCheckpoint.root, .pending⟩
        ⟨root, .pending⟩ = .ok true) ∨
    HonestCollision x time := by
  rcases historical_stores_or_collision_direct x anchored time with ⟨reached, agree⟩ | collision
  swap
  · exact .inr collision
  have honestN : v ∉ (x.cfg (n + 1)).adv := by
    have kept : (x.cfg (n + 1)).adv = (x.cfg n).adv :=
      (x.step_at n).adv_eq (by rw [callerTick]; intro _; simp)
    rwa [kept]
  have honestK : v ∉ (x.cfg (k + 1)).adv := by
    have kept : (x.cfg (k + 1)).adv = (x.cfg k).adv :=
      (x.step_at k).adv_eq (by rw [receiverTick]; intro _; simp)
    rwa [kept]
  -- The supporter's latest vote at the caller is an honest signature for a block above the root.
  obtain ⟨message, supported, latest, clean, supportedOk, voteDescends⟩ :=
    lu.st.state.exists_of_voteCountsFor (Store.voteCountsFor_of_mem_supportersOf supporter)
  rw [Store.isAncestor_getSupportedNode supportedOk] at voteDescends
  obtain ⟨attestation, signedIn, seen, messageEq, signed, origin, past⟩ :=
    signed_origin_before_slot_direct x anchored callerKnown latest slotOk
  subst messageEq
  have rootOfMessage : (LatestMessage.ofAttestation (fork := fork) attestation).root =
      attestation.data.beaconBlockRoot := rfl
  rw [rootOfMessage] at voteDescends
  -- The vote is before the caller's slot, and at or after the root's slot.
  obtain ⟨voted, votedFound, votedLe⟩ := origin.voted
  obtain ⟨votedBlock, votedFound', votedAbove⟩ := Store.slot_le_of_isAncestor found voteDescends
  rw [votedFound, Option.some.injEq] at votedFound'
  subst votedFound'
  have pastNat := UInt64.lt_iff_toNat_lt.mp past
  obtain ⟨nextOk, nextTime, nextTimeOk, nextLeNat⟩ := successor_time_of_past past beginOk
  have nextNat := (addChecked_ok_iff.mp nextOk).2
  simp only [UInt64.toNat_one] at nextNat
  have voteFromBlock : block.slot ≤ attestation.data.slot := UInt64.le_trans votedAbove votedLe
  obtain ⟨upAt, upBefore⟩ := receiverUp _ _ nextTime voteFromBlock past nextOk nextTimeOk
  -- The receiver records the vote, or its justified block descends from the root.
  rcases latest_rank_of_signed_direct pos delivery hclock hacts relays unforgeable noCut slots
      admitted votes fits prompt anchored anchorSlot anchorBoundary chain nonzero honestN
      (view_subset_sentOf x callerKnown seen) signed nextOk nextTimeOk receiverOnline
      (fun d dOk => receiverStarted _ d voteFromBlock dOk) upBefore upAt receiverTick
      receiverRestarts receiverKnown receiverClock (by omega) receiverRestartsAt
      receiverRestartsBefore upToDate honestLater known callerKnown callerClock callerTime found
      voteDescends
      (fun k' lk' tk' le known' clock' current =>
        (finality lw receiverKnown k' le lk' tk' known' clock' current).imp_left .inl) with
    (⟨received, receivedOk, rank⟩ | ⟨covered, -⟩) | collision
  -- The receiver records the supporter's vote, and its later votes after the call support the root.
  --
  -- A later vote before the call would have reached the caller.
  rotate_left
  · exact .inl (.inr covered)
  · exact .inr collision
  have counted := equivocatingIndices_honest_direct x unforgeable noCut slots
    (fun b hb => by simp [Store.getForkchoiceStore_equivocatingIndices anchored] at hb)
    (k + 1) receiverKnown
  have notCounted : v ∉ lw.st.state.equivocatingIndices :=
    fun member => honestK (counted v member)
  have active := active_of_mem_supportersOf supporter
  rcases UInt64.lt_or_eq_of_le rank with greater | same
  swap
  · -- The same rank gives the same vote, which supports the root at the receiver too.
    have sameVote := latest_eq_of_rank_eq_direct x unforgeable noCut slots anchored callerKnown
      receiverKnown honestN honestK latest receivedOk same
    subst sameVote
    obtain ⟨other, otherIn, otherSeen, otherEq, -, otherOrigin⟩ :=
      exists_signed_origin_of_latestMessages_direct x anchored receiverKnown receivedOk
    obtain ⟨tip, tipFound, -⟩ := otherOrigin.voted
    have tipRoot : other.data.beaconBlockRoot = attestation.data.beaconBlockRoot := by
      have := congrArg LatestMessage.root otherEq
      simpa [LatestMessage.ofAttestation] using this.symm
    rw [tipRoot] at tipFound
    have receiverDescends := Store.isAncestor_of_same_blocks (reached w (k + 1) lw receiverKnown)
      (agree u w (n + 1) (k + 1) lu lw tu time callerKnown callerClock callerTime receiverKnown
        receiverClock le_rfl) found
      ((reached u (n + 1) lu callerKnown).anchorSlot_le (UInt64.le_of_eq anchorSlot) found)
      ⟨tip, tipFound⟩ voteDescends
    left
    left
    have check : lw.st.state.voteCountsFor ⟨root, .pending⟩ v = true := by
      apply Store.voteCountsFor_of_check _ receivedOk (by simpa using notCounted)
      obtain ⟨node, nodeOk⟩ := Store.getSupportedNode_exists (store := lw.st.state)
        (message := LatestMessage.ofAttestation attestation) tipFound
      simp only [nodeOk, bind, Except.bind, Store.isAncestor_getSupportedNode nodeOk]
      exact receiverDescends
    simp only [List.mem_toFinset, List.mem_map] at active
    obtain ⟨entry, member, eq⟩ := active
    simp only [Store.supportersOf, List.mem_toFinset, List.mem_map, List.mem_filter]
    exact ⟨entry, ⟨member, eq ▸ check⟩, eq⟩
  -- A higher rank: every signed origin of the receiver's vote is from the caller's slot on.
  obtain ⟨due, dueOk⟩ := fits.1
  obtain ⟨voteTime, voteTimeOk, -, -⟩ := exists_timeAtSlotMs_of_le
    (slot := attestation.data.slot) (UInt64.le_iff_toNat_le.mpr (by omega)) nextTimeOk
  have dueLt := fits.due_lt_slot nextOk voteTimeOk nextTimeOk dueOk
  have rootAbove := (reached w (k + 1) lw receiverKnown).anchorSlot_le
    (UInt64.le_of_eq anchorSlot) known
  -- The vote is after the historical block, which is below the caller's head.
  have lower := (reached u (n + 1) lu callerKnown).parentsBelow (UInt64.le_of_eq anchorSlot)
    (absent u (n + 1) lu tu callerKnown callerClock callerTime)
  have parentBelow := lower root block parent found parentFound
  obtain ⟨parent', parentFound', historicalLe⟩ :=
    Store.slot_le_of_isAncestor historicalFound historicalBelow
  rw [parentFound, Option.some.injEq] at parentFound'
  subst parentFound'
  have voteAbove : (computeEpochAtSlot preset historicalBlock.slot).toNat ≤
      (computeEpochAtSlot preset attestation.data.slot).toNat := by
    apply epoch_le_of_slot_le
    have := UInt64.le_iff_toNat_le.mp historicalLe
    have := UInt64.lt_iff_toNat_lt.mp parentBelow
    have := UInt64.le_iff_toNat_le.mp votedAbove
    have := UInt64.le_iff_toNat_le.mp votedLe
    omega
  have headHistorical : lu.st.state.isAncestor head ⟨historical, .pending⟩ = .ok true :=
    Store.isAncestor_trans parentFound historicalFound
      (Store.isAncestor_trans found parentFound headDescends
        (Store.isAncestor_pending_parent_of_slot_lt (node := ⟨root, .pending⟩) found parentFound
          parentBelow))
      historicalBelow
  rcases receiver_origins_fresh_direct pos delivery hclock hacts relays unforgeable noCut slots
      admitted votes fits prompt anchored sound anchorSlot anchorBoundary chain nonzero absent
      callerTick callerRestarts callerKnown callerClock callerTime callerUpToDate beginOk timeEq
      headOk historicalFound headHistorical callerEpochOk near epochStartOk epochStartTimeOk
      historyCovers callerOnline callerStarted callerUp callerRestartsAt callerRestartsBefore
      honest originRestarts latest origin.targetEpoch voteAbove greater receiverTick honestLater
      receiverKnown
    with allFresh | collision
  swap
  · exact .inr collision
  rcases mem_supportersOf_of_latest_signed_direct x unforgeable anchored receiverKnown
      receiverClock honestLater receivedOk notCounted upToDate le_rfl dueOk dueLt allFresh
      rootCovers known rootAbove active receiverTick hclock hacts signerRestarts
    with member | collision
  · exact .inl (.inl member)
  · exact .inr collision

/-! ## The caller's honest parent voters at a later receiver -/

open Framework.RealStsMulticastMultisetLog in
/-- An honest parent voter of the caller supports the root or the parent at the receiver.

Both are read right after ticks, up at the slot starts that the voter's votes are owed by.

The voter is not corrupted at either tick.

Else the receiver's justified block descends from the root, or bounded honest stores collide. -/
private theorem caller_parent_voter_reaches_direct
    {x : Exec (honestNode config checks sources anchorState anchorBlock assignment genesisTimeMs
      anchor)} {Δ ΔW ΔR : ℕ} (pos : 0 < Δ) (delivery : Delivery x 0 Δ ΔW)
    (hclock : ClockAtTime x.toObservedRun) (hacts : ActsWithinSkew 0 x.toObservedRun)
    (relays : RelaysWithin IsBlockOrEnvelope ΔR x) (unforgeable : UnforgeableOnRun x)
    (noCut : NoCrashDuring x.toObservedRun) (slots : 0 < config.SLOT_DURATION_MS)
    (ring : preset.MIN_SEED_LOOKAHEAD.toNat + 3 < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    {time : ℕ} (admitted : BlocksAdmitted x 0 (ΔR + Δ) time)
    (votes : ValidatedDutyVotes x time)
    (fits : DelayFits fork config genesisTimeMs (ΔR + Δ)) (prompt : Prompt x time)
    (windows : AssignmentWindowAgreement x time)
    (anchored : getForkchoiceStore config anchorState anchorBlock = .ok anchor)
    (sound : Invariant anchorState)
    (anchorSlot : anchorBlock.slot = anchorState.slot)
    (anchorBoundary : isStartSlotAtEpoch preset anchorBlock.slot = .ok true)
    (chain : ∀ w i k li lk tk, i ≤ k → (x.cfg i).nodes w = some li →
      (x.cfg k).nodes w = some lk → (x.cfg k).clock w = some tk → tk ≤ time →
      lk.st.state.getCheckpointBlock lk.st.state.justifiedCheckpoint.root
        li.st.state.finalizedCheckpoint.epoch = .ok li.st.state.finalizedCheckpoint.root)
    (nonzero : HeldBlockStateRootsNonzero x time)
    (absent : AnchorParentAbsent x time)
    {u w v : ValidatorIndex}
    -- The caller is read right after a tick of its own, after its restarts by the catch-up bound.
    {n : ℕ} (callerTick : x.lbl n = .tick u) (callerRestarts : RestartsBefore x 0 ΔW n u)
    {lu : Local _ _ _} (callerKnown : (x.cfg (n + 1)).nodes u = some lu) {tu : ℕ}
    (callerClock : (x.cfg (n + 1)).clock u = some tu) (callerTime : tu ≤ time)
    (callerUpToDate : UpToDate config checks sources tu lu.st.view lu.st.state)
    {slot : Slot} {begin : UInt64}
    (slotOk : lu.st.state.getCurrentSlot config = .ok slot)
    (beginOk : computeTimeAtSlotMs config genesisTimeMs slot = .ok begin)
    -- The caller reads at the start of its slot.
    (timeEq : tu = begin.toNat)
    {head : ForkChoiceNode} (headOk : lu.st.state.getHead config = .ok head)
    {last : Slot} (lastOk : subChecked slot 1 = .ok last)
    {root : Root} {block parent : BeaconBlock preset fork}
    (found : lu.st.state.blocks[root]? = some block)
    (parentFound : lu.st.state.blocks[block.parentRoot]? = some parent)
    (headDescends : lu.st.state.isAncestor head ⟨root, .pending⟩ = .ok true)
    {historical : Root} {historicalBlock : BeaconBlock preset fork}
    (historicalFound : lu.st.state.blocks[historical]? = some historicalBlock)
    (historicalBelow : lu.st.state.isAncestor ⟨block.parentRoot, .pending⟩
      ⟨historical, .pending⟩ = .ok true)
    {callerEpoch : Epoch}
    (callerEpochOk : lu.st.state.getCurrentStoreEpoch config = .ok callerEpoch)
    (near : callerEpoch.toNat ≤ (computeEpochAtSlot preset historicalBlock.slot).toNat + 1)
    {epochStart : Slot} {epochStartTime : UInt64}
    (epochStartOk : computeStartSlotAtEpoch preset callerEpoch = .ok epochStart)
    (epochStartTimeOk : computeTimeAtSlotMs config genesisTimeMs epochStart = .ok epochStartTime)
    (historyCovers : HonestHeadsCover x 0 ΔW historical epochStartTime.toNat tu)
    (rootCovers : HonestHeadsCover x 0 ΔW root tu time)
    -- The caller came online by its epoch's start, and is up at each later slot start and before.
    {o t₀ : ℕ} (callerOnline : ComesOnlineAt x u o t₀) (callerStarted : t₀ ≤ epochStartTime.toNat)
    (callerUp : ∀ s (start : UInt64), computeTimeAtSlotMs config genesisTimeMs s = .ok start →
      epochStartTime.toNat < start.toNat → start.toNat ≤ tu →
      (∃ i, (x.cfg i).clock u = some start.toNat ∧ (x.cfg i).nodes u ≠ none ∧
        u ∉ (x.cfg i).crashed) ∧
      ∃ i t, (x.cfg i).clock u = some t ∧ t + 1 = start.toNat ∧ (x.cfg i).nodes u ≠ none ∧
        u ∉ (x.cfg i).crashed)
    -- It is restarted long enough before its ticks at slot starts, and just before them.
    (callerRestartsAt : RestartsFromSlots x 0 ΔW u tu)
    (callerRestartsBefore : ∀ slot (start : UInt64),
      computeTimeAtSlotMs config genesisTimeMs slot = .ok start → start.toNat ≤ tu →
      ∀ t, t + 1 = start.toNat → ∀ j, x.lbl j = .tick u → (x.cfg (j + 1)).clock u = some t →
      RestartsBefore x 0 ΔW j u)
    -- The receiver is read right after a tick of its own, after its restarts by the catch-up bound.
    {k : ℕ} (receiverTick : x.lbl k = .tick w) (receiverRestarts : RestartsBefore x 0 ΔW k w)
    {lw : Local _ _ _} (receiverKnown : (x.cfg (k + 1)).nodes w = some lw)
    (receiverClock : (x.cfg (k + 1)).clock w = some time)
    (upToDate : UpToDate config checks sources time lw.st.view lw.st.state)
    (known : lw.st.state.blocks[root]? = some block)
    (finality : ReceiverFinalityCovers x w (k + 1) root block)
    {receiverHead : ForkChoiceNode}
    (receiverHeadOk : lw.st.state.getHead config = .ok receiverHead)
    (receiverParent : lw.st.state.isAncestor receiverHead ⟨block.parentRoot, .pending⟩ = .ok true)
    {current receiverLast : Slot} {receiverEpoch : Epoch}
    (currentOk : lw.st.state.getCurrentSlot config = .ok current)
    (receiverEpochOk : lw.st.state.getCurrentStoreEpoch config = .ok receiverEpoch)
    (receiverNear : receiverEpoch.toNat ≤ (computeEpochAtSlot preset parent.slot).toNat + 2)
    (receiverLastOk : subChecked current 1 = .ok receiverLast)
    -- The receiver came online by each deadline from the parent's slot on.
    --
    -- It is up at each slot start after a slot from the parent's to the caller's, and just before.
    {o' t₁ : ℕ} (receiverOnline : ComesOnlineAt x w o' t₁)
    (receiverStarted : ∀ s d, parent.slot ≤ s →
      IsAttestationDeadline fork config genesisTimeMs s d → t₁ ≤ d)
    (receiverUp : ∀ s next (start : UInt64), parent.slot ≤ s → s < slot →
      addChecked s 1 = .ok next → computeTimeAtSlotMs config genesisTimeMs next = .ok start →
      (∃ i, (x.cfg i).clock w = some start.toNat ∧ (x.cfg i).nodes w ≠ none ∧
        w ∉ (x.cfg i).crashed) ∧
      ∃ i t, (x.cfg i).clock w = some t ∧ t + 1 = start.toNat ∧ (x.cfg i).nodes w ≠ none ∧
        w ∉ (x.cfg i).crashed)
    -- It is restarted long enough before its ticks at slot starts, and just before them.
    (receiverRestartsAt : RestartsFromSlots x 0 ΔW w time)
    (receiverRestartsBefore : ∀ slot (start : UInt64),
      computeTimeAtSlotMs config genesisTimeMs slot = .ok start → start.toNat ≤ time →
      ∀ t, t + 1 = start.toNat → ∀ j, x.lbl j = .tick w → (x.cfg (j + 1)).clock w = some t →
      RestartsBefore x 0 ΔW j w)
    {first beforeBlock : Slot} (firstOk : addChecked parent.slot 1 = .ok first)
    (beforeOk : subChecked block.slot 1 = .ok beforeBlock)
    {parentParticipants participants : Std.TreeSet ValidatorIndex}
    (callerParticipantsOk : lu.st.state.getCommitteesBetweenSlots head.root first beforeBlock =
      .ok parentParticipants)
    (participantsOk : lw.st.state.getCommitteesBetweenSlots receiverHead.root first beforeBlock =
      .ok participants)
    -- The voter is not corrupted at the receiver's tick, nor at the caller's.
    (honest : v ∉ (x.cfg n).adv) (honestLater : v ∉ (x.cfg k).adv)
    -- The voter's restarts are long enough before its signings from the caller's epoch on.
    (originRestarts : ∀ n (l : Local _ _ _) t data,
        (x.cfg n).nodes v = some l → (x.cfg n).clock v = some t →
        MaySign config checks sources anchorState anchorBlock assignment genesisTimeMs v t
          l.st.view l.st.state data →
        epochStartTime.toNat ≤ t → t < tu →
        ∀ m < n, x.lbl m = .tick v → (∀ j, m < j → j < n → x.lbl j ≠ .tick v) →
          ∀ lm : Local _ _ _,
            (x.cfg (m + 1)).nodes v = some lm → (x.cfg (m + 1)).clock v = some t →
            lm.st.state = l.st.state → lm.st.view ⊆ l.st.view → RestartsBefore x 0 ΔW m v)
    (signerRestarts : ∀ n (l : Local _ _ _) t data,
        (x.cfg n).nodes v = some l → (x.cfg n).clock v = some t →
        MaySign config checks sources anchorState anchorBlock assignment genesisTimeMs v t
          l.st.view l.st.state data →
        tu ≤ t → t < time →
        ∀ m < n, x.lbl m = .tick v → (∀ j, m < j → j < n → x.lbl j ≠ .tick v) →
          ∀ lm : Local _ _ _,
            (x.cfg (m + 1)).nodes v = some lm → (x.cfg (m + 1)).clock v = some t →
            lm.st.state = l.st.state → lm.st.view ⊆ l.st.view → RestartsBefore x 0 ΔW m v)
    {source : BeaconState preset fork}
    (voter : v ∈ lu.st.state.parentVotersOf source parentParticipants block parent) :
    (v ∈ lw.st.state.supportersOf source ⟨root, .pending⟩ ∨
      v ∈ lw.st.state.parentVotersOf source participants block parent ∨
      lw.st.state.isAncestor ⟨lw.st.state.justifiedCheckpoint.root, .pending⟩
        ⟨root, .pending⟩ = .ok true) ∨
    HonestCollision x time := by
  rcases historical_stores_or_collision_direct x anchored time with ⟨reached, agree⟩ | collision
  swap
  · exact .inr collision
  have forward := fun a i (l : Local _ _ _) (isKnown : (x.cfg i).nodes a = some l) =>
    (forwardReachableWith_direct x (fun _ => Store.ForwardReachableWith.anchor anchored) i a l
      isKnown).1
  have honestN : v ∉ (x.cfg (n + 1)).adv := by
    have kept : (x.cfg (n + 1)).adv = (x.cfg n).adv :=
      (x.step_at n).adv_eq (by rw [callerTick]; intro _; simp)
    rwa [kept]
  have honestK : v ∉ (x.cfg (k + 1)).adv := by
    have kept : (x.cfg (k + 1)).adv = (x.cfg k).adv :=
      (x.step_at k).adv_eq (by rw [receiverTick]; intro _; simp)
    rwa [kept]
  have sameStores := agree u w (n + 1) (k + 1) lu lw tu time callerKnown callerClock callerTime
    receiverKnown receiverClock le_rfl
  -- The voter's latest vote at the caller is an honest signature for the parent.
  obtain ⟨inside, ⟨validator, validatorFound, unslashed, isActive⟩, notKnown, message, supported,
    latest, supportedOk, isParent⟩ := Store.mem_parentVotersOf.mp voter
  -- Either parent node has the parent's root, which is the vote's root.
  have supportedRoot : supported.root = block.parentRoot := by
    rcases isParent with rfl | rfl <;> rfl
  obtain ⟨attestation, signedIn, seen, messageEq, signed, origin, past⟩ :=
    signed_origin_before_slot_direct x anchored callerKnown latest slotOk
  subst messageEq
  have votedRoot : attestation.data.beaconBlockRoot = block.parentRoot := by
    rw [← supportedRoot, Store.getSupportedNode_root supportedOk]
    rfl
  -- The vote is before the caller's slot, and at or after the parent's slot.
  obtain ⟨voted, votedFound, votedLe⟩ := origin.voted
  rw [votedRoot, parentFound, Option.some.injEq] at votedFound
  subst votedFound
  have pastNat := UInt64.lt_iff_toNat_lt.mp past
  obtain ⟨nextOk, nextTime, nextTimeOk, nextLeNat⟩ := successor_time_of_past past beginOk
  have nextNat := (addChecked_ok_iff.mp nextOk).2
  simp only [UInt64.toNat_one] at nextNat
  -- The receiver holds the parent, below the root.
  have parentKnown : lw.st.state.blocks[block.parentRoot]? = some parent := by
    have test := receiverParent
    unfold Store.isAncestor at test
    simp only [bind_ok_iff] at test
    obtain ⟨held, heldOk, _⟩ := test
    have heldFound := Store.block_ok_iff.mp heldOk
    have eq := sameStores block.parentRoot parent held parentFound heldFound
    exact eq ▸ heldFound
  have lower := (reached u (n + 1) lu callerKnown).parentsBelow (UInt64.le_of_eq anchorSlot)
    (absent u (n + 1) lu tu callerKnown callerClock callerTime)
  have parentBelow := lower root block parent found parentFound
  have rootParent := Store.isAncestor_pending_parent_of_slot_lt (node := ⟨root, .pending⟩)
    known parentKnown parentBelow
  -- At each finalized checkpoint, the parent fits it, or the checkpoint descends from the root.
  --
  -- A boundary at or below the parent passes the root's fit to the parent.
  --
  -- A boundary past the parent makes the checkpoint the parent itself, or the root.
  have parentCases : ∀ k' (lk' : Local _ _ _) tk', k' ≤ k + 1 → (x.cfg k').nodes w = some lk' →
      (x.cfg k').clock w = some tk' →
      UpToDate config checks sources tk' lk'.st.view lk'.st.state →
      ((∃ boundary,
        computeStartSlotAtEpoch preset lk'.st.state.finalizedCheckpoint.epoch = .ok boundary ∧
          boundary ≤ parent.slot ∧
        lw.st.state.getCheckpointBlock block.parentRoot lk'.st.state.finalizedCheckpoint.epoch =
          .ok lk'.st.state.finalizedCheckpoint.root) ∨
        ∀ b j' (lb : Local _ _ _) tb, (x.cfg j').nodes b = some lb →
          (x.cfg j').clock b = some tb → tb ≤ time →
          ∀ blk, lb.st.state.blocks[attestation.data.beaconBlockRoot]? = some blk →
          lb.st.state.getCheckpointBlock attestation.data.beaconBlockRoot
            lk'.st.state.finalizedCheckpoint.epoch = .ok lk'.st.state.finalizedCheckpoint.root) ∨
      lw.st.state.isAncestor ⟨lk'.st.state.finalizedCheckpoint.root, .pending⟩
        ⟨root, .pending⟩ = .ok true := by
    intro k' lk' tk' le known' clock' current
    rcases finality lw receiverKnown k' le lk' tk' known' clock' current with
      ⟨boundary, boundaryOk, boundaryLe, checkpoint⟩ | covers
    swap
    · exact .inr covers
    by_cases below : boundary ≤ parent.slot
    · exact .inl (.inl ⟨boundary, boundaryOk, below,
        Store.getCheckpointBlock_of_descendant parentKnown rootParent boundaryOk below checkpoint⟩)
    obtain ⟨boundary', ancestor, boundaryOk', walk, rooted⟩ :=
      Store.getCheckpointBlock_walk_root checkpoint
    rw [boundaryOk, Except.ok.injEq] at boundaryOk'
    subst boundaryOk'
    by_cases atBlock : block.slot ≤ boundary
    · -- The checkpoint is the root itself.
      rw [Store.getAncestor_of_le known atBlock, Except.ok.injEq] at walk
      subst walk
      rw [← rooted]
      exact .inr (Store.isAncestor_self known)
    · -- The checkpoint is the parent, which every honest store reads as its own checkpoint.
      have aboveParent : parent.slot ≤ boundary := UInt64.le_of_lt (UInt64.not_le.mp below)
      rw [Store.getAncestor_step known atBlock parentKnown parentBelow,
        Store.getAncestor_of_le parentKnown aboveParent, Except.ok.injEq] at walk
      subst walk
      refine .inl (.inr fun b j' lb tb knownB clockB boundB blk held => ?_)
      rw [votedRoot] at held ⊢
      have same := agree u b (n + 1) j' lu lb tu tb callerKnown callerClock callerTime knownB
        clockB boundB block.parentRoot parent blk parentFound held
      subst same
      have stays := Store.getAncestor_of_le (node := ⟨block.parentRoot, .pending⟩) held
        aboveParent
      rw [← rooted]
      simp [Store.getCheckpointBlock, boundaryOk, stays, Except.mapError, bind, Except.bind,
        pure, Except.pure]
  -- The receiver records the vote, or its justified block descends from the root.
  obtain ⟨upAt, upBefore⟩ := receiverUp _ _ nextTime votedLe past nextOk nextTimeOk
  rcases latest_rank_of_signed_direct pos delivery hclock hacts relays unforgeable noCut slots
      admitted votes fits prompt anchored anchorSlot anchorBoundary chain nonzero honestN
      (view_subset_sentOf x callerKnown seen) signed nextOk nextTimeOk receiverOnline
      (fun d dOk => receiverStarted _ d votedLe dOk) upBefore upAt receiverTick
      receiverRestarts receiverKnown receiverClock (by omega) receiverRestartsAt
      receiverRestartsBefore upToDate honestLater parentKnown callerKnown callerClock callerTime
      parentFound (by rw [votedRoot]; exact Store.isAncestor_self parentFound)
      (fun k' lk' tk' le known' clock' current =>
        (parentCases k' lk' tk' le known' clock' current).imp_right fun covers =>
          Store.isAncestor_trans known parentKnown covers rootParent) with
    (⟨received, receivedOk, rank⟩ | ⟨-, k', lk', tk', le, known', clock', current, unfit⟩) |
      collision
  rotate_left
  · -- The checkpoint descends from the root, and the justified block from the checkpoint.
    have covers := (parentCases k' lk' tk' le known' clock' current).resolve_left unfit
    have checkpoint := chain w k' (k + 1) lk' lw time le known' receiverKnown receiverClock le_rfl
    obtain ⟨_, finalized, _, held, _, descends⟩ :=
      Store.isAncestor_of_getCheckpointBlock checkpoint
    exact .inl (.inr (.inr (Store.isAncestor_trans held known descends covers)))
  · exact .inr collision
  have counted := equivocatingIndices_honest_direct x unforgeable noCut slots
    (fun b hb => by simp [Store.getForkchoiceStore_equivocatingIndices anchored] at hb)
    (k + 1) receiverKnown
  have notCounted : v ∉ lw.st.state.equivocatingIndices :=
    fun member => honestK (counted v member)
  -- A vote of the same rank is the caller's vote for the parent, in both windows.
  --
  -- The parent's epoch bounds the epochs of both heads, so both windows read one assignment.
  have firstNat := (addChecked_ok_iff.mp firstOk).2
  simp only [UInt64.toNat_one] at firstNat
  have parentFirst := epoch_le_of_slot_le (preset := preset) parent.slot first (by omega)
  rcases UInt64.lt_or_eq_of_le rank with greater | same
  swap
  · -- The same rank gives the same vote, for the parent at the receiver too.
    have sameVote := latest_eq_of_rank_eq_direct x unforgeable noCut slots anchored callerKnown
      receiverKnown honestN honestK latest receivedOk same
    subst sameVote
    obtain ⟨historicalParent, historicalParentFound, historicalLe⟩ :=
      Store.slot_le_of_isAncestor historicalFound historicalBelow
    rw [parentFound, Option.some.injEq] at historicalParentFound
    subst historicalParentFound
    have callerEpochEq : computeEpochAtSlot preset slot = callerEpoch := by
      simpa [Store.getCurrentStoreEpoch, slotOk, bind, Except.bind, pure, Except.pure]
        using callerEpochOk
    have receiverEpochEq : computeEpochAtSlot preset current = receiverEpoch := by
      simpa [Store.getCurrentStoreEpoch, currentOk, bind, Except.bind, pure, Except.pure]
        using receiverEpochOk
    have historicalParent := epoch_le_of_slot_le (preset := preset) historicalBlock.slot parent.slot
      (UInt64.le_iff_toNat_le.mp historicalLe)
    have callerBefore := (forward u (n + 1) lu callerKnown).previousBlockSlot_le_previousCurrentSlot
      (UInt64.le_of_eq anchorSlot) found slotOk beforeOk lastOk
    have receiverBefore :=
      (forward w (k + 1) lw receiverKnown).previousBlockSlot_le_previousCurrentSlot
        (UInt64.le_of_eq anchorSlot) known currentOk beforeOk receiverLastOk
    have lastNat := (subChecked_ok_iff.mp lastOk).2
    have receiverLastNat := (subChecked_ok_iff.mp receiverLastOk).2
    have lastLe := (subChecked_ok_iff.mp lastOk).1
    have receiverLastLe := (subChecked_ok_iff.mp receiverLastOk).1
    simp only [UInt64.toNat_one] at lastNat receiverLastNat lastLe receiverLastLe
    have callerBeforeNat := UInt64.le_iff_toNat_le.mp callerBefore
    have receiverBeforeNat := UInt64.le_iff_toNat_le.mp receiverBefore
    have inWindow := (windows w (k + 1) lw time receiverKnown receiverClock le_rfl receiverHead
        current first beforeBlock participants receiverHeadOk currentOk
        (UInt64.lt_iff_toNat_lt.mpr (by omega))
        (fun headState headRead => by
          have := (forward w (k + 1) lw receiverKnown).forwardReachable.headState_epoch_le
            currentOk headRead
          rw [receiverEpochEq] at this
          omega)
        participantsOk v honestK).mpr
      ((windows u (n + 1) lu tu callerKnown callerClock callerTime head slot first beforeBlock
        parentParticipants headOk slotOk (UInt64.lt_iff_toNat_lt.mpr (by omega))
        (fun headState headRead => by
          have := (forward u (n + 1) lu callerKnown).forwardReachable.headState_epoch_le slotOk
            headRead
          rw [callerEpochEq] at this
          omega)
        callerParticipantsOk v honestN).mp inside)
    -- The receiver holds the parent alike, so it supports the same node.
    have receiverSupported : lw.st.state.getSupportedNode
        (LatestMessage.ofAttestation attestation) = .ok supported := by
      rw [← supportedOk]
      simp only [Store.getSupportedNode, Store.block, LatestMessage.ofAttestation, votedRoot,
        parentFound, parentKnown]
    refine .inl (.inr (.inl (Store.mem_parentVotersOf.mpr ⟨inWindow,
      ⟨validator, validatorFound, unslashed, isActive⟩, notCounted, _, _, receivedOk,
      receiverSupported, isParent⟩)))
  -- A later vote supports the root, as for the caller's supporters.
  --
  -- A higher rank: every signed origin of the receiver's vote is from the caller's slot on.
  obtain ⟨due, dueOk⟩ := fits.1
  obtain ⟨voteTime, voteTimeOk, -, -⟩ := exists_timeAtSlotMs_of_le
    (slot := attestation.data.slot) (UInt64.le_iff_toNat_le.mpr (by omega)) nextTimeOk
  have dueLt := fits.due_lt_slot nextOk voteTimeOk nextTimeOk dueOk
  have rootAbove := (reached w (k + 1) lw receiverKnown).anchorSlot_le
    (UInt64.le_of_eq anchorSlot) known
  obtain ⟨parent', parentFound', historicalLe⟩ :=
    Store.slot_le_of_isAncestor historicalFound historicalBelow
  rw [parentFound, Option.some.injEq] at parentFound'
  subst parentFound'
  have voteAbove : (computeEpochAtSlot preset historicalBlock.slot).toNat ≤
      (computeEpochAtSlot preset attestation.data.slot).toNat :=
    epoch_le_of_slot_le (preset := preset) _ _ (by
      have := UInt64.le_iff_toNat_le.mp historicalLe
      have := UInt64.le_iff_toNat_le.mp votedLe
      omega)
  have headHistorical : lu.st.state.isAncestor head ⟨historical, .pending⟩ = .ok true :=
    Store.isAncestor_trans parentFound historicalFound
      (Store.isAncestor_trans found parentFound headDescends
        (Store.isAncestor_pending_parent_of_slot_lt (node := ⟨root, .pending⟩) found parentFound
          parentBelow))
      historicalBelow
  rcases receiver_origins_fresh_direct pos delivery hclock hacts relays unforgeable noCut slots
      admitted votes fits prompt anchored sound anchorSlot anchorBoundary chain nonzero absent
      callerTick callerRestarts callerKnown callerClock callerTime callerUpToDate beginOk timeEq
      headOk historicalFound headHistorical callerEpochOk near epochStartOk epochStartTimeOk
      historyCovers callerOnline callerStarted callerUp callerRestartsAt callerRestartsBefore
      honest originRestarts latest origin.targetEpoch voteAbove greater receiverTick honestLater
      receiverKnown
    with allFresh | collision
  swap
  · exact .inr collision
  rcases mem_supportersOf_of_latest_signed_direct x unforgeable anchored receiverKnown
      receiverClock honestLater receivedOk notCounted upToDate le_rfl dueOk dueLt allFresh
      rootCovers known rootAbove
      (List.mem_toFinset.mpr
        (mem_unslashedActiveBalances_of_found validatorFound isActive unslashed))
      receiverTick hclock hacts signerRestarts with member | collision
  · exact .inl (.inl member)
  · exact .inr collision

/-! ## Honest members of the receiver's window -/

open Framework.RealStsMulticastMultisetLog in
/-- An honest member of the receiver's window from the caller's slot supports the root there.

The receiver is read right after a tick, up at the slot starts of its window and just before.

The member came online by the caller's slot start, and is up where its clock reads its deadline.

Else the receiver's justified block descends from the root, or bounded honest stores collide. -/
private theorem receiver_window_member_reaches_direct
    {x : Exec (honestNode config checks sources anchorState anchorBlock assignment genesisTimeMs
      anchor)} {Δ ΔW ΔR : ℕ} (pos : 0 < Δ) (delivery : Delivery x 0 Δ ΔW)
    (hclock : ClockAtTime x.toObservedRun) (hacts : ActsWithinSkew 0 x.toObservedRun)
    (relays : RelaysWithin IsBlockOrEnvelope ΔR x) (unforgeable : UnforgeableOnRun x)
    (noCut : NoCrashDuring x.toObservedRun) (slots : 0 < config.SLOT_DURATION_MS)
    {time : ℕ} (admitted : BlocksAdmitted x 0 (ΔR + Δ) time)
    (votes : ValidatedDutyVotes x time)
    (fits : DelayFits fork config genesisTimeMs (ΔR + Δ)) (prompt : Prompt x time)
    (windows : AssignmentWindowAgreement x time)
    (anchored : getForkchoiceStore config anchorState anchorBlock = .ok anchor)
    (anchorSlot : anchorBlock.slot = anchorState.slot)
    (anchorBoundary : isStartSlotAtEpoch preset anchorBlock.slot = .ok true)
    (chain : ∀ w i k li lk tk, i ≤ k → (x.cfg i).nodes w = some li →
      (x.cfg k).nodes w = some lk → (x.cfg k).clock w = some tk → tk ≤ time →
      lk.st.state.getCheckpointBlock lk.st.state.justifiedCheckpoint.root
        li.st.state.finalizedCheckpoint.epoch = .ok li.st.state.finalizedCheckpoint.root)
    (nonzero : HeldBlockStateRootsNonzero x time)
    {w v : ValidatorIndex} {slot : Slot} {begin : UInt64}
    (beginOk : computeTimeAtSlotMs config genesisTimeMs slot = .ok begin)
    {root : Root} {block : BeaconBlock preset fork}
    -- From the caller's slot start on, honest heads descend from the root.
    (rootCovers : HonestHeadsCover x 0 ΔW root begin.toNat time)
    -- The receiver is read right after a tick of its own, after its restarts by the catch-up bound.
    {k : ℕ} (receiverTick : x.lbl k = .tick w) (receiverRestarts : RestartsBefore x 0 ΔW k w)
    {lw : Local _ _ _} (receiverKnown : (x.cfg (k + 1)).nodes w = some lw)
    (receiverClock : (x.cfg (k + 1)).clock w = some time)
    (upToDate : UpToDate config checks sources time lw.st.view lw.st.state)
    (genesisEq : lw.st.state.genesisTimeMs = genesisTimeMs)
    (known : lw.st.state.blocks[root]? = some block)
    (finality : ReceiverFinalityCovers x w (k + 1) root block)
    {receiverHead : ForkChoiceNode}
    (receiverHeadOk : lw.st.state.getHead config = .ok receiverHead)
    {current finish : Slot}
    (currentOk : lw.st.state.getCurrentSlot config = .ok current)
    (finishLt : finish < current)
    (receiverNear : ∀ headState,
      lw.st.state.blockState receiverHead.root = .ok headState →
      (getCurrentEpoch headState).toNat + preset.MIN_SEED_LOOKAHEAD.toNat + 1 <
        (computeEpochAtSlot preset slot).toNat + preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    {window : Std.TreeSet ValidatorIndex}
    (windowOk : lw.st.state.getCommitteesBetweenSlots receiverHead.root slot finish = .ok window)
    -- The receiver came online by the caller's slot start.
    --
    -- It is up at the start of each slot after one from the caller's slot on, and just before.
    {o t₀ : ℕ} (receiverOnline : ComesOnlineAt x w o t₀) (receiverStarted : t₀ ≤ begin.toNat)
    (receiverUp : ∀ s next (start : UInt64), slot ≤ s → s < current →
      addChecked s 1 = .ok next → computeTimeAtSlotMs config genesisTimeMs next = .ok start →
      (∃ i, (x.cfg i).clock w = some start.toNat ∧ (x.cfg i).nodes w ≠ none ∧
        w ∉ (x.cfg i).crashed) ∧
      ∃ i t, (x.cfg i).clock w = some t ∧ t + 1 = start.toNat ∧ (x.cfg i).nodes w ≠ none ∧
        w ∉ (x.cfg i).crashed)
    -- It is restarted long enough before its ticks at slot starts, and just before them.
    (receiverRestartsAt : RestartsFromSlots x 0 ΔW w time)
    (receiverRestartsBefore : ∀ slot (start : UInt64),
      computeTimeAtSlotMs config genesisTimeMs slot = .ok start → start.toNat ≤ time →
      ∀ t, t + 1 = start.toNat → ∀ j, x.lbl j = .tick w → (x.cfg (j + 1)).clock w = some t →
      RestartsBefore x 0 ΔW j w)
    {source : BeaconState preset fork}
    -- The member is not corrupted at the receiver's tick, so at no earlier step.
    (honest : v ∉ (x.cfg k).adv)
    -- The member's restarts are long enough before its votes and signings from the slot start.
    (voterRestarts : ∀ n slot committeeIndex t l attestation indexed,
      VoteAt x v slot committeeIndex t n l attestation indexed → begin.toNat ≤ t → t < time →
      ∀ m < n, x.lbl m = .tick v → (∀ j, m < j → j < n → x.lbl j ≠ .tick v) →
        ∀ lm : Local _ _ _,
          (x.cfg (m + 1)).nodes v = some lm → (x.cfg (m + 1)).clock v = some t →
          lm.st.state = l.st.state → lm.st.view ⊆ l.st.view → RestartsBefore x 0 ΔW m v)
    (signerRestarts : ∀ n (l : Local _ _ _) t data,
        (x.cfg n).nodes v = some l → (x.cfg n).clock v = some t →
        MaySign config checks sources anchorState anchorBlock assignment genesisTimeMs v t
          l.st.view l.st.state data →
        begin.toNat ≤ t → t < time →
        ∀ m < n, x.lbl m = .tick v → (∀ j, m < j → j < n → x.lbl j ≠ .tick v) →
          ∀ lm : Local _ _ _,
            (x.cfg (m + 1)).nodes v = some lm → (x.cfg (m + 1)).clock v = some t →
            lm.st.state = l.st.state → lm.st.view ⊆ l.st.view → RestartsBefore x 0 ΔW m v)
    (active : v ∈ ((unslashedActiveBalances source).map (·.1)).toFinset)
    (member : v ∈ window)
    -- The member came online by the caller's slot start.
    --
    -- It is up where its clock reads the deadline of each of its duties in the window.
    {o' t₁ : ℕ} (memberOnline : ComesOnlineAt x v o' t₁) (memberStarted : t₁ ≤ begin.toNat)
    (memberUp : ∀ s committeeIndex, slot ≤ s → s ≤ finish →
      assignment.committee v s = some committeeIndex →
      ∀ deadline, IsAttestationDeadline fork config genesisTimeMs s deadline →
        ∃ i, (x.cfg i).clock v = some deadline ∧ (x.cfg i).nodes v ≠ none ∧
          v ∉ (x.cfg i).crashed) :
    (v ∈ lw.st.state.supportersOf source ⟨root, .pending⟩ ∨
      lw.st.state.isAncestor ⟨lw.st.state.justifiedCheckpoint.root, .pending⟩
        ⟨root, .pending⟩ = .ok true) ∨
    HonestCollision x time := by
  -- The member has a duty in the window.
  obtain ⟨dutySlot, committee, low, high, assigned⟩ :=
    (windows w (k + 1) lw time receiverKnown receiverClock le_rfl receiverHead current slot finish
      window receiverHeadOk currentOk finishLt receiverNear windowOk v
      (by
        have kept : (x.cfg (k + 1)).adv = (x.cfg k).adv :=
          (x.step_at k).adv_eq (by rw [receiverTick]; intro _; simp)
        rwa [kept])).mp member
  -- The slot after the window starts by the receiver's time.
  have finishNat := UInt64.lt_iff_toNat_lt.mp finishLt
  have nextFits : finish.toNat + (1 : UInt64).toNat < 2 ^ 64 := by
    have := current.toNat_lt
    simp only [UInt64.toNat_one]
    omega
  have nextOk := addChecked_of_lt nextFits
  have nextNat := (addChecked_ok_iff.mp nextOk).2
  simp only [UInt64.toNat_one] at nextNat
  obtain ⟨endTime, endTimeOk, endLe⟩ := slotStart_le_clock genesisEq currentOk
    (target := finish + 1) (UInt64.le_iff_toNat_le.mpr (by omega))
  have endLeTime : endTime.toNat ≤ time := by rw [upToDate.1] at endLe; exact endLe
  have windowVotes := votes.votesInSlots_direct fits (begin := slot) endTimeOk endLeTime
  have below : ∀ s, s < finish + 1 → s < current := fun s lt =>
    UInt64.lt_iff_toNat_lt.mpr (by have := UInt64.lt_iff_toNat_lt.mp lt; omega)
  exact mem_supportersOf_of_duty_interval_core_direct pos delivery hclock hacts relays unforgeable
    noCut slots admitted fits prompt anchored anchorSlot anchorBoundary chain nonzero windowVotes
    beginOk endTimeOk le_rfl endLeTime rootCovers receiverOnline receiverStarted
    (fun s following start low' high' ok startOk =>
      (receiverUp s following start low' (below s high') ok startOk).2)
    (fun s following start low' high' ok startOk =>
      (receiverUp s following start low' (below s high') ok startOk).1)
    receiverTick receiverRestarts receiverKnown receiverClock receiverRestartsAt
    receiverRestartsBefore upToDate known
    (fun k' lk' tk' le known' clock' _ current' => finality lw receiverKnown k' le lk' tk' known'
      clock' current')
    honest voterRestarts signerRestarts active memberOnline memberStarted
    ⟨dutySlot, committee, low, UInt64.lt_iff_toNat_lt.mpr (by
      have := UInt64.le_iff_toNat_le.mp high
      omega), assigned, memberUp dutySlot committee low high assigned⟩

/-! ## The reserves and the weight of the two windows -/

/-- The reserves and the weight bound of the source surplus, from the reads of both heads.

The honest set is any set, and the caller's store is any store. -/
private theorem window_reserves_and_weight_direct {J : Set ValidatorIndex}
    [DecidablePred (· ∈ J)] {callerStore : Store preset fork}
    {source : BeaconState preset fork} {callerHead : Root}
    {receiverStore : Store preset fork} {receiverHead : Root}
    {first last slot startSlot finish receiverLast current : Slot} {exitAllowance : ℕ}
    (reserve : SourceWindowReserveWith (J := J) (config := config) callerStore
      callerHead source first receiverLast exitAllowance)
    {maximum sourceMaximum : Gwei}
    {advParticipants wcParticipants xParticipants members : Std.TreeSet ValidatorIndex}
    (slotNext : addChecked last 1 = .ok slot)
    (currentNext : addChecked receiverLast 1 = .ok current)
    (nonempty : first ≤ last) (firstStart : first ≤ startSlot) (lastLe : last ≤ receiverLast)
    (startCases : startSlot ≤ last ∨ Store.activeMembers source advParticipants = ∅)
    (finishLe : finish ≤ receiverLast)
    (advOk : callerStore.getCommitteesBetweenSlots callerHead startSlot last =
      .ok advParticipants)
    (wcCaller : callerStore.getCommitteesBetweenSlots callerHead first last =
      .ok wcParticipants)
    (xCaller : callerStore.getCommitteesBetweenSlots callerHead slot finish =
      .ok xParticipants)
    (wcReceiver : receiverStore.getCommitteesBetweenSlots receiverHead first last =
      .ok wcParticipants)
    (xReceiver : receiverStore.getCommitteesBetweenSlots receiverHead slot finish =
      .ok xParticipants)
    (membersOk : receiverStore.getCommitteesBetweenSlots receiverHead first finish = .ok members)
    (vRead : startSlot ≤ last → last < finish → ∃ vParticipants,
      callerStore.getCommitteesBetweenSlots callerHead startSlot finish =
        .ok vParticipants)
    (maximumOk : callerStore.computeCommitteeWeightBetweenSlots callerHead source first
      last = .ok maximum)
    (sourceMaximumOk : receiverStore.computeCommitteeWeightBetweenSlots receiverHead source first
      receiverLast = .ok sourceMaximum)
    (weightCases : sourceMaximum.toNat ≤ max preset.EFFECTIVE_BALANCE_INCREMENT.toNat
        (stake (fun v => balanceAt source v.toNat) (Store.activeMembers source members)) ∨
      isFullValidatorSetCovered preset first finish = .ok true ∧
      sourceMaximum.toNat ≤ max preset.EFFECTIVE_BALANCE_INCREMENT.toNat
        (stake (fun v => balanceAt source v.toNat) (Store.activeMembers source members)) +
      exitAllowance) :
    ∃ X,
      (stake (fun v => balanceAt source v.toNat) (Store.activeMembers source advParticipants) = 0 ∨
        100 * stake (fun v => balanceAt source v.toNat)
            {v ∈ Store.activeMembers source advParticipants | v ∉ J} + 50 * X ≤
          config.CONFIRMATION_BYZANTINE_THRESHOLD.toNat *
            stake (fun v => balanceAt source v.toNat)
              (Store.activeMembers source advParticipants)) ∧
      100 * stake (fun v => balanceAt source v.toNat)
          {v ∈ Store.activeMembers source advParticipants ∪
            Store.activeMembers source xParticipants | v ∉ J} + 50 * X ≤
        config.CONFIRMATION_BYZANTINE_THRESHOLD.toNat * stake (fun v => balanceAt source v.toNat)
          (Store.activeMembers source advParticipants ∪
            Store.activeMembers source xParticipants) ∧
      sourceMaximum.toNat +
            stake (fun v => balanceAt source v.toNat) (Store.activeMembers source wcParticipants) ≤
          maximum.toNat + stake (fun v => balanceAt source v.toNat)
            (Store.activeMembers source wcParticipants ∪
              Store.activeMembers source xParticipants) + X := by
  have slotNat := (addChecked_ok_iff.mp slotNext).2
  simp only [UInt64.toNat_one] at slotNat
  have firstSlot : first ≤ slot := UInt64.le_iff_toNat_le.mpr (by
    have := UInt64.le_iff_toNat_le.mp nonempty
    omega)
  -- The caller's window weighs at least its members and one increment.
  have wcLe := Store.stake_le_computeCommitteeWeightBetweenSlots wcCaller maximumOk
    (W := Store.activeMembers source wcParticipants)
    fun v member => Store.mem_activeMembers.mp member
  have incrementLe := increment_le_weight nonempty maximumOk
  have wcUnion := stake_mono (w := fun v => balanceAt source v.toNat)
    (Finset.subset_union_left (s₁ := Store.activeMembers source wcParticipants)
      (s₂ := Store.activeMembers source xParticipants))
  -- The exit reserve enters only when the receiver's first epochs run past the caller's window.
  --
  -- Then the reserve set is the adversary range with the new members, one window of the caller.
  by_cases longer : last < finish
  · -- The reserve set runs from the adversary range through the new members.
    have reserveV : 100 * stake (fun v => balanceAt source v.toNat)
          {v ∈ Store.activeMembers source advParticipants ∪
            Store.activeMembers source xParticipants | v ∉ J} + 50 * exitAllowance ≤
        config.CONFIRMATION_BYZANTINE_THRESHOLD.toNat *
          stake (fun v => balanceAt source v.toNat)
            (Store.activeMembers source advParticipants ∪
              Store.activeMembers source xParticipants) := by
      rcases startCases with ordered | empty
      · obtain ⟨vParticipants, vCaller⟩ := vRead ordered longer
        have vEq : Store.activeMembers source vParticipants =
            Store.activeMembers source advParticipants ∪
              Store.activeMembers source xParticipants := by
          ext v
          simp only [Finset.mem_union, Store.mem_activeMembers,
            mem_window_split vCaller advOk xCaller slotNext (UInt64.le_of_lt longer)
              (UInt64.le_trans ordered (UInt64.le_iff_toNat_le.mpr (by omega)))]
          exact or_and_right
        rw [← vEq]
        exact reserve startSlot finish vParticipants firstStart
          (UInt64.le_trans ordered (UInt64.le_of_lt longer)) finishLe vCaller
      · rw [empty, Finset.empty_union]
        exact reserve slot finish xParticipants firstSlot
          (UInt64.le_iff_toNat_le.mpr (by
            have := UInt64.lt_iff_toNat_lt.mp longer
            omega)) finishLe xCaller
    -- The receiver's first epochs are the caller's window and the new members.
    have membersIn : Store.activeMembers source members ⊆
        Store.activeMembers source wcParticipants ∪ Store.activeMembers source xParticipants := by
      intro v member
      obtain ⟨inMembers, active⟩ := Store.mem_activeMembers.mp member
      rcases (mem_window_split membersOk wcReceiver xReceiver slotNext (UInt64.le_of_lt longer)
        firstSlot v).mp inMembers with left | right
      · exact Finset.mem_union_left _ (Store.mem_activeMembers.mpr ⟨left, active⟩)
      · exact Finset.mem_union_right _ (Store.mem_activeMembers.mpr ⟨right, active⟩)
    have membersLe := stake_mono (w := fun v => balanceAt source v.toNat) membersIn
    have weightLe : sourceMaximum.toNat ≤ max preset.EFFECTIVE_BALANCE_INCREMENT.toNat
        (stake (fun v => balanceAt source v.toNat) (Store.activeMembers source members)) +
        exitAllowance := by
      rcases weightCases with bound | ⟨-, bound⟩ <;> omega
    refine ⟨exitAllowance, ?_, reserveV, ?_⟩
    · rcases startCases with ordered | empty
      · exact .inr (reserve startSlot last advParticipants firstStart ordered lastLe advOk)
      · left
        simp [empty]
    · rcases Nat.le_total preset.EFFECTIVE_BALANCE_INCREMENT.toNat
          (stake (fun v => balanceAt source v.toNat) (Store.activeMembers source members)) with
        large | small
      · rw [Nat.max_eq_right large] at weightLe
        omega
      · rw [Nat.max_eq_left small] at weightLe
        omega
  -- Otherwise the receiver's first epochs lie in the caller's window.
  --
  -- Then the receiver's weight is at most the caller's.
  --
  · -- No new members: the receiver's first epochs lie in the caller's window.
    have finishLast : finish ≤ last := UInt64.not_lt.mp longer
    have xEmpty : Store.activeMembers source xParticipants = ∅ := by
      refine Finset.eq_empty_of_forall_notMem fun v member => ?_
      obtain ⟨s, low, high, -⟩ :=
        (Store.mem_getCommitteesBetweenSlots_iff xCaller v).mp
          (Store.mem_activeMembers.mp member).1
      have := UInt64.le_iff_toNat_le.mp low
      have := UInt64.le_iff_toNat_le.mp high
      have := UInt64.le_iff_toNat_le.mp finishLast
      omega
    have advByzantine : 100 * stake (fun v => balanceAt source v.toNat)
          {v ∈ Store.activeMembers source advParticipants | v ∉ J} ≤
        config.CONFIRMATION_BYZANTINE_THRESHOLD.toNat *
          stake (fun v => balanceAt source v.toNat)
            (Store.activeMembers source advParticipants) := by
      rcases startCases with ordered | empty
      · have := reserve startSlot last advParticipants firstStart ordered lastLe advOk
        omega
      · simp [empty]
    refine ⟨0, .inr (by omega), by rw [xEmpty, Finset.union_empty]; omega, ?_⟩
    rcases weightCases with bound | ⟨covered, -⟩
    · have membersIn := activeMembers_mono_of_window (source := source) membersOk wcReceiver
        (UInt64.le_refl first) finishLast
      have membersLe := stake_mono (w := fun v => balanceAt source v.toNat) membersIn
      rcases Nat.le_total preset.EFFECTIVE_BALANCE_INCREMENT.toNat
          (stake (fun v => balanceAt source v.toNat) (Store.activeMembers source members)) with
        large | small
      · rw [Nat.max_eq_right large] at bound
        omega
      · rw [Nat.max_eq_left small] at bound
        omega
    · -- Both windows cover a whole epoch, so both weigh the source's total active balance.
      rw [Store.computeCommitteeWeightBetweenSlots_of_covered
        (covered_of_le covered finishLast slotNext)] at maximumOk
      rw [Store.computeCommitteeWeightBetweenSlots_of_covered
        (covered_of_le covered finishLe currentNext)] at sourceMaximumOk
      have same : sourceMaximum = maximum := Except.ok.inj (sourceMaximumOk.symm.trans maximumOk)
      subst same
      omega

/-! ## The receiver's source surplus -/

open Framework.RealStsMulticastMultisetLog Classical in
/-- A caller's margin gives a receiver its own source surplus, at any one reserve value.

Its counts and the caller's reserve read the validators up and honest from the window to the time.

The caller and the receiver are read right after ticks, up where the counted votes are owed.

Else the receiver's justified block descends from the block, stores collide, or evidence holds. -/
theorem source_surplus_or_historical_evidence_with_direct
    {x : Exec (honestNode config checks sources anchorState anchorBlock assignment genesisTimeMs
      anchor)} {Δ ΔW ΔR : ℕ} (pos : 0 < Δ) (delivery : Delivery x 0 Δ ΔW)
    (hclock : ClockAtTime x.toObservedRun) (hacts : ActsWithinSkew 0 x.toObservedRun)
    (relays : RelaysWithin IsBlockOrEnvelope ΔR x) (unforgeable : UnforgeableOnRun x)
    (noCut : NoCrashDuring x.toObservedRun) (slots : 0 < config.SLOT_DURATION_MS)
    (positive : 0 < preset.SLOTS_PER_EPOCH.toNat)
    (minLookahead : 1 ≤ preset.MIN_SEED_LOOKAHEAD.toNat)
    (maxLookahead : 1 ≤ preset.MAX_SEED_LOOKAHEAD.toNat)
    (ring : preset.MIN_SEED_LOOKAHEAD.toNat + 3 < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    {time : ℕ} (admitted : BlocksAdmitted x 0 (ΔR + Δ) time)
    (half : 2 * config.CONFIRMATION_BYZANTINE_THRESHOLD.toNat ≤ 100)
    (votes : ValidatedDutyVotes x time) (fits : DelayFits fork config genesisTimeMs (ΔR + Δ))
    (prompt : Prompt x time) (windows : AssignmentWindowAgreement x time)
    (anchored : getForkchoiceStore config anchorState anchorBlock = .ok anchor)
    (sound : Invariant anchorState) (anchorSlot : anchorBlock.slot = anchorState.slot)
    (anchorBoundary : isStartSlotAtEpoch preset anchorBlock.slot = .ok true)
    {u : ValidatorIndex}
    -- The caller is read right after a tick of its own, after its restarts by the catch-up bound.
    {n : ℕ} (callerTick : x.lbl n = .tick u) (callerRestarts : RestartsBefore x 0 ΔW n u)
    {lu : Local _ _ _} (callerKnown : (x.cfg (n + 1)).nodes u = some lu) {tu : ℕ}
    (callerClock : (x.cfg (n + 1)).clock u = some tu)
    (callerUpToDate : UpToDate config checks sources tu lu.st.view lu.st.state)
    {head root : Root} {source : BeaconState preset fork}
    {slot first last beforeBlock : Slot} {block parent : BeaconBlock preset fork}
    {parentParticipants : Std.TreeSet ValidatorIndex} {boost maximum : Gwei}
    (headNode : ∃ node, lu.st.state.getHead config = .ok node ∧ node.root = head)
    (slotOk : lu.st.state.getCurrentSlot config = .ok slot) {begin : UInt64}
    (beginOk : computeTimeAtSlotMs config genesisTimeMs slot = .ok begin)
    (timeEq : tu = begin.toNat)
    (blockOk : lu.st.state.block root = .ok block)
    (parentOk : lu.st.state.block block.parentRoot = .ok parent)
    {checkpoint : Checkpoint}
    (sourceOk : lu.st.state.checkpointState checkpoint = .ok source)
    (boostOk : computeProposerScore config source = .ok boost)
    (firstOk : addChecked parent.slot 1 = .ok first) (lastOk : subChecked slot 1 = .ok last)
    (beforeOk : subChecked block.slot 1 = .ok beforeBlock)
    (maximumOk : lu.st.state.computeCommitteeWeightBetweenSlots head source first last =
      .ok maximum)
    (parentParticipantsOk : lu.st.state.getCommitteesBetweenSlots head first beforeBlock =
      .ok parentParticipants)
    {shift : ℕ} {support discount adversary : Gwei} (registry : source.RegistryWithinLimit)
    (aligned : EffectiveBalancesAligned source)
    (increment : preset.EFFECTIVE_BALANCE_INCREMENT.toNat % 100 = 0)
    (supportOk : lu.st.state.scoreFromTally (lu.st.state.tallyVotes source)
      ⟨root, .pending⟩ = .ok support)
    (discountOk : lu.st.state.computeEmptySlotSupportDiscount config head source root =
      .ok discount)
    (adversaryOk : lu.st.state.getAdversarialWeight config head source root = .ok adversary)
    (margin : maximum.toNat + boost.toNat + 2 * adversary.toNat + shift <
      discount.toNat + 2 * support.toNat)
    (callerTime : tu ≤ time)
    (sourceReads : SourceWindowReadsAbove x block.parentRoot parent u (n + 1) time source)
    -- The windows start at the start of the slot after the parent's.
    {firstTime : UInt64}
    (firstTimeOk : computeTimeAtSlotMs config genesisTimeMs first = .ok firstTime)
    -- The honest set starts `ΔW` before a time `lo` at or before the windows' start.
    {lo : ℕ} (loFirst : lo ≤ firstTime.toNat) (room : ΔW ≤ lo)
    {receiverLast : Slot} {exitAllowance : ℕ}
    -- The caller's window reserve and the receiver's exit bound read one reserve value.
    --
    -- The reserve reads the validators up and honest from the windows' start to the time.
    (reserve : SourceWindowReserveWith (J := UpHonest x (lo - ΔW) time) (config := config)
      lu.st.state head source first receiverLast exitAllowance) {horizon : Epoch}
    (bounded : HonestStoreEpochsBounded x horizon time)
    (roots : HeldBlockStateRootsNonzero x time)
    (unslashed : HonestCountedStatesUnslashed x time)
    (ceiling : CheckpointStakeCeiling x (2 * 10 ^ 17) time)
    (parameters : DirectSafety.Parameters preset) {g : ForkedBeaconState preset}
    (genesis : Genesis config checks g) (pre : Run config checks g ⟨fork, anchorState⟩)
    (heldEarly : HeldStatesBeforeUpgrade x time)
    (enough : HeldRunStakeFloor x pre horizon time)
    (terminal : HeldTerminalStakeFloor x horizon time)
    (rootCovers : HonestHeadsCover x 0 ΔW root tu time)
    (headDescends : lu.st.state.isAncestor ⟨head, .pending⟩ ⟨root, .pending⟩ = .ok true)
    {historical : Root} {callerEpoch historicalEpoch : Epoch} {epochStart : Slot}
    {epochStartTime : UInt64}
    (historicalBelow : lu.st.state.isAncestor ⟨block.parentRoot, .pending⟩
      ⟨historical, .pending⟩ = .ok true)
    (callerEpochOk : lu.st.state.getCurrentStoreEpoch config = .ok callerEpoch)
    (historicalEpochOk : lu.st.state.getBlockEpoch historical = .ok historicalEpoch)
    (near : callerEpoch.toNat ≤ historicalEpoch.toNat + 1)
    (epochStartOk : computeStartSlotAtEpoch preset callerEpoch = .ok epochStart)
    (epochStartTimeOk : computeTimeAtSlotMs config genesisTimeMs epochStart = .ok epochStartTime)
    (loEpoch : lo ≤ epochStartTime.toNat)
    (historyCovers : HonestHeadsCover x 0 ΔW historical epochStartTime.toNat tu)
    -- The caller came online by its epoch's start, and is up at each later slot start and before.
    {o t₀ : ℕ} (callerOnline : ComesOnlineAt x u o t₀) (callerStarted : t₀ ≤ epochStartTime.toNat)
    (callerUp : ∀ s (start : UInt64), computeTimeAtSlotMs config genesisTimeMs s = .ok start →
      epochStartTime.toNat < start.toNat → start.toNat ≤ tu →
      (∃ i, (x.cfg i).clock u = some start.toNat ∧ (x.cfg i).nodes u ≠ none ∧
        u ∉ (x.cfg i).crashed) ∧
      ∃ i t, (x.cfg i).clock u = some t ∧ t + 1 = start.toNat ∧ (x.cfg i).nodes u ≠ none ∧
        u ∉ (x.cfg i).crashed)
    -- It is restarted long enough before its ticks at slot starts, and just before them.
    (callerRestartsAt : RestartsFromSlots x 0 ΔW u tu)
    (callerRestartsBefore : ∀ slot (start : UInt64),
      computeTimeAtSlotMs config genesisTimeMs slot = .ok start → start.toNat ≤ tu →
      ∀ t, t + 1 = start.toNat → ∀ j, x.lbl j = .tick u → (x.cfg (j + 1)).clock u = some t →
      RestartsBefore x 0 ΔW j u)
    -- The receiver is read right after a tick of its own, after its restarts by the catch-up bound.
    {w : ValidatorIndex} {k : ℕ} (receiverTick : x.lbl k = .tick w)
    (receiverRestarts : RestartsBefore x 0 ΔW k w)
    {lw : Local _ _ _} (receiverKnown : (x.cfg (k + 1)).nodes w = some lw)
    (receiverClock : (x.cfg (k + 1)).clock w = some time)
    (upToDate : UpToDate config checks sources time lw.st.view lw.st.state)
    (known : lw.st.state.blocks[root]? = some block)
    (finality : ReceiverFinalityCovers x w (k + 1) root block)
    {receiverHead : ForkChoiceNode} {state : BeaconState preset fork}
    {current : Slot} {receiverEpoch : Epoch}
    {window participants : Std.TreeSet ValidatorIndex}
    (receiverHeadOk : lw.st.state.getHead config = .ok receiverHead)
    (receiverParent : lw.st.state.isAncestor receiverHead ⟨block.parentRoot, .pending⟩ = .ok true)
    (stateOk : lw.st.state.checkpointState lw.st.state.justifiedCheckpoint = .ok state)
    (currentOk : lw.st.state.getCurrentSlot config = .ok current)
    (receiverEpochOk : lw.st.state.getCurrentStoreEpoch config = .ok receiverEpoch)
    (receiverNear : receiverEpoch.toNat ≤ (computeEpochAtSlot preset parent.slot).toNat + 2)
    (receiverLastOk : subChecked current 1 = .ok receiverLast)
    (windowOk : lw.st.state.getCommitteesBetweenSlots receiverHead.root first receiverLast =
      .ok window)
    (participantsOk : lw.st.state.getCommitteesBetweenSlots receiverHead.root first beforeBlock =
      .ok participants)
    (exit : WindowExitBoundWith lw.st.state source receiverHead.root first receiverLast
      exitAllowance)
    -- The receiver came online by each deadline from the parent's slot on.
    --
    -- It is up at the start of each slot after one from the parent's slot on, and just before.
    {o' t₁ : ℕ} (receiverOnline : ComesOnlineAt x w o' t₁)
    (receiverStarted : ∀ s d, parent.slot ≤ s →
      IsAttestationDeadline fork config genesisTimeMs s d → t₁ ≤ d)
    (receiverUp : ∀ s next (start : UInt64), parent.slot ≤ s → s < current →
      addChecked s 1 = .ok next → computeTimeAtSlotMs config genesisTimeMs next = .ok start →
      (∃ i, (x.cfg i).clock w = some start.toNat ∧ (x.cfg i).nodes w ≠ none ∧
        w ∉ (x.cfg i).crashed) ∧
      ∃ i t, (x.cfg i).clock w = some t ∧ t + 1 = start.toNat ∧ (x.cfg i).nodes w ≠ none ∧
        w ∉ (x.cfg i).crashed)
    -- It is restarted long enough before its ticks at slot starts, and just before them.
    (receiverRestartsAt : RestartsFromSlots x 0 ΔW w time)
    (receiverRestartsBefore : ∀ slot (start : UInt64),
      computeTimeAtSlotMs config genesisTimeMs slot = .ok start → start.toNat ≤ time →
      ∀ t, t + 1 = start.toNat → ∀ j, x.lbl j = .tick w → (x.cfg (j + 1)).clock w = some t →
      RestartsBefore x 0 ΔW j w)
    -- Each validator up and honest in the window came online by the caller's slot start.
    --
    -- It is up where its clock reads the deadline of each of its duties in the receiver's window.
    (membersOnline : ∀ v ∈ UpHonest x (lo - ΔW) time, ∃ o t, ComesOnlineAt x v o t ∧
      t ≤ begin.toNat)
    (dutiesUp : ∀ v ∈ UpHonest x (lo - ΔW) time, ∀ s committeeIndex, slot ≤ s →
      s ≤ receiverLast → assignment.committee v s = some committeeIndex →
      ∀ deadline, IsAttestationDeadline fork config genesisTimeMs s deadline →
        ∃ i, (x.cfg i).clock v = some deadline ∧ (x.cfg i).nodes v ≠ none ∧
          v ∉ (x.cfg i).crashed)
    (absent : AnchorParentAbsent x time)
    -- From Gloas, honest registries must stay within the limit through `time`.
    (registries : .glamsterdam ≤ fork → HonestRegistriesWithinLimit x time) :
    lw.st.state.isAncestor ⟨lw.st.state.justifiedCheckpoint.root, .pending⟩ ⟨root, .pending⟩ =
        .ok true ∨
      (∃ receiverMaximum sourceMaximum sourceScore,
        lw.st.state.computeCommitteeWeightBetweenSlots receiverHead.root state
          first receiverLast = .ok receiverMaximum ∧
        lw.st.state.computeCommitteeWeightBetweenSlots receiverHead.root source
          first receiverLast = .ok sourceMaximum ∧
        computeProposerScore config source = .ok sourceScore ∧
        sourceMaximum.toNat + sourceScore.toNat + shift <
          2 * Models.stake (fun v =>
            if v ∈ ((unslashedActiveBalances source).map (·.1)).toFinset
            then balanceAt source v.toNat else 0)
            {v ∈ lw.st.state.supportersOf source ⟨root, .pending⟩ |
              v ∈ UpHonest x (lo - ΔW) time} +
          Models.stake (fun v =>
            if v ∈ ((unslashedActiveBalances source).map (·.1)).toFinset
            then balanceAt source v.toNat else 0)
            {v ∈ lw.st.state.parentVotersOf source participants block parent |
              v ∈ UpHonest x (lo - ΔW) time}) ∨
      HonestCollision x time ∨ HistoricalDirectSafetyEvidence x pre time := by
  set H := UpHonest x (lo - ΔW) time
  set callerStore := lu.st.state
  set receiverStore := lw.st.state
  -- The finalized prefixes form one family, or the runs from the anchor give evidence.
  rcases finalizedFamily_or_historical_evidence_direct x anchored sound anchorSlot anchorBoundary
      slots bounded roots absent parameters genesis pre heldEarly enough terminal callerKnown
      callerClock callerTime with family | evidence
  swap
  · exact .inr (.inr (.inr evidence))
  -- Bounded honest stores agree on blocks, or two of them collide.
  rcases blocksAgree_or_collision_direct x time with agree | collision
  swap
  · exact .inr (.inr (.inl collision))
  have callerReceiver := agree u w (n + 1) (k + 1) lu lw tu time callerKnown callerClock
    callerTime receiverKnown receiverClock le_rfl
  have reached := fun a i (l : Local _ _ _) (isKnown : (x.cfg i).nodes a = some l) =>
    (reachable_direct x (fun _ => Store.Reachable.anchor anchored) i a l isKnown).1
  have forward := fun a i (l : Local _ _ _) (isKnown : (x.cfg i).nodes a = some l) =>
    (forwardReachableWith_direct x (fun _ => Store.ForwardReachableWith.anchor anchored) i a l
      isKnown).1
  -- Both ticks are at the real times of their readings.
  have callerClock₀ : (x.cfg n).clock u = some tu :=
    ((x.step_at n).clock_eq (by rw [callerTick]; intro _; simp)
      (by rw [callerTick]; simp)).symm.trans callerClock
  have receiverClock₀ : (x.cfg k).clock w = some time :=
    ((x.step_at k).clock_eq (by rw [receiverTick]; intro _; simp)
      (by rw [receiverTick]; simp)).symm.trans receiverClock
  have callerReal := tick_at_real_time x hclock hacts callerClock₀ callerTick
  have receiverReal := tick_at_real_time x hclock hacts receiverClock₀ receiverTick
  obtain ⟨callerHead, headOk, rfl⟩ := headNode
  have found := Store.block_ok_iff.mp blockOk
  have parentFound := Store.block_ok_iff.mp parentOk
  have callerAbsent := absent u (n + 1) lu tu callerKnown callerClock callerTime
  have parentBelow := (reached u (n + 1) lu callerKnown).parentsBelow
    (UInt64.le_of_eq anchorSlot) callerAbsent root block parent found parentFound
  -- The caller's window is nonempty.
  have nonempty := first_le_last_of_margin (UInt64.le_of_eq anchorSlot)
    (forward u (n + 1) lu callerKnown) callerAbsent slotOk blockOk parentOk firstOk lastOk
    supportOk discountOk margin
  -- The receiver reads its full maximum, then the source maximum; the call gives the score.
  rcases receiver_fullMaximum_of_head_window_direct x anchored sound anchorSlot anchorBoundary
      positive ceiling registries absent callerKnown receiverKnown callerClock receiverClock
      callerTime le_rfl
      (family w (k + 1) (k + 1) lw lw time le_rfl receiverKnown receiverKnown receiverClock le_rfl)
      parentOk receiverParent firstOk receiverHeadOk stateOk receiverLastOk windowOk nonempty
      maximumOk with
    ⟨receiverMaximum, receiverMaximumOk⟩ | collision
  swap
  · exact .inr (.inr (.inl collision))
  obtain ⟨receiverLastLe, receiverLastNat⟩ := subChecked_ok_iff.mp receiverLastOk
  obtain ⟨lastLe, lastNat⟩ := subChecked_ok_iff.mp lastOk
  obtain ⟨-, firstNat⟩ := addChecked_ok_iff.mp firstOk
  simp only [UInt64.toNat_one] at receiverLastLe receiverLastNat lastLe lastNat firstNat
  have finishLt : receiverLast < current := UInt64.lt_iff_toNat_lt.mpr (by omega)
  obtain ⟨sourceMaximum, sourceMaximumOk⟩ :=
    sourceReads tu callerClock w (k + 1) lw time receiverHead state current first receiverLast
      receiverMaximum receiverKnown receiverClock callerTime le_rfl receiverHeadOk receiverParent
      currentOk firstOk receiverLastOk stateOk receiverMaximumOk
  -- Each remaining alternative is a disjunct of the conclusion.
  by_cases alternative : receiverStore.isAncestor
      ⟨receiverStore.justifiedCheckpoint.root, .pending⟩ ⟨root, .pending⟩ = .ok true ∨
    HonestCollision x time
  · rcases alternative with justified | collision
    · exact .inl justified
    · exact .inr (.inr (.inl collision))
  obtain ⟨notJustified, notCollision⟩ := not_or.mp alternative
  refine .inr (.inl ⟨receiverMaximum, sourceMaximum, boost, receiverMaximumOk,
    sourceMaximumOk, boostOk, ?_⟩)
  -- Results with an alternative reduce to their main part.
  have main : ∀ {X : Prop}, (X ∨ receiverStore.isAncestor
      ⟨receiverStore.justifiedCheckpoint.root, .pending⟩ ⟨root, .pending⟩ = .ok true) ∨
      HonestCollision x time → X :=
    fun result => (result.resolve_right notCollision).resolve_right notJustified
  -- Epochs: the caller is at most one epoch after the parent, the receiver at most two.
  obtain ⟨historicalBlock, historicalBlockOk, historicalEq⟩ :
      ∃ b, callerStore.block historical = .ok b ∧
        computeEpochAtSlot preset b.slot = historicalEpoch := by
    simp only [Store.getBlockEpoch, bind_ok_iff, pure, Except.pure, Except.ok.injEq]
      at historicalEpochOk
    exact historicalEpochOk
  have historicalFound := Store.block_ok_iff.mp historicalBlockOk
  obtain ⟨parent', parentFound', historicalLe⟩ :=
    Store.slot_le_of_isAncestor historicalFound historicalBelow
  rw [parentFound, Option.some.injEq] at parentFound'
  subst parentFound'
  have callerEpochEq : computeEpochAtSlot preset slot = callerEpoch := by
    simpa [Store.getCurrentStoreEpoch, slotOk, bind, Except.bind, pure, Except.pure]
      using callerEpochOk
  have receiverEpochEq : computeEpochAtSlot preset current = receiverEpoch := by
    simpa [Store.getCurrentStoreEpoch, currentOk, bind, Except.bind, pure, Except.pure]
      using receiverEpochOk
  have historicalParent := epoch_le_of_slot_le (preset := preset) _ _
    (UInt64.le_iff_toNat_le.mp historicalLe)
  have callerNear : (computeEpochAtSlot preset slot).toNat ≤
      (computeEpochAtSlot preset parent.slot).toNat + 1 := by
    rw [callerEpochEq]
    rw [← historicalEq] at near
    omega
  have historicalNear : callerEpoch.toNat ≤
      (computeEpochAtSlot preset historicalBlock.slot).toNat + 1 := historicalEq ▸ near
  -- Slot order: the caller's last slot is no later than the receiver's.
  have lastBefore := previousSlot_le_of_time_le_direct x callerKnown receiverKnown callerClock
    receiverClock callerTime upToDate slotOk currentOk lastOk receiverLastOk
  have lastBeforeNat := UInt64.le_iff_toNat_le.mp lastBefore
  have beforeLast := (forward u (n + 1) lu callerKnown).previousBlockSlot_le_previousCurrentSlot
    (UInt64.le_of_eq anchorSlot) found slotOk beforeOk lastOk
  have parentBelowNat := UInt64.lt_iff_toNat_lt.mp parentBelow
  -- The receiver holds the parent, below both heads.
  have receiverParentFound : receiverStore.blocks[block.parentRoot]? = some parent := by
    have test := receiverParent
    unfold Store.isAncestor at test
    simp only [bind_ok_iff] at test
    obtain ⟨held, heldOk, _⟩ := test
    have heldFound := Store.block_ok_iff.mp heldOk
    exact (callerReceiver block.parentRoot parent held parentFound heldFound) ▸ heldFound
  have rootParent := Store.isAncestor_pending_parent_of_slot_lt (node := ⟨root, .pending⟩)
    found parentFound parentBelow
  -- Both heads' ancestry at a pending node reads only their roots.
  have callerHeadDescends : callerStore.isAncestor callerHead ⟨root, .pending⟩ = .ok true := by
    rw [Store.isAncestor_getHead_root headOk]
    exact headDescends
  have receiverPending : receiverStore.isAncestor ⟨receiverHead.root, .pending⟩
      ⟨block.parentRoot, .pending⟩ = .ok true := by
    rw [← Store.isAncestor_getHead_root receiverHeadOk]
    exact receiverParent
  have callerDescends := Store.isAncestor_trans found parentFound headDescends rootParent
  have agreeReads := fun {a b : Slot} (above : parent.slot ≤ a)
      (endNear : (computeEpochAtSlot preset b).toNat ≤
        (computeEpochAtSlot preset parent.slot).toNat + 1) =>
    committee_reads_agree_direct x minLookahead maxLookahead ring anchored anchorSlot callerKnown
      receiverKnown callerReceiver parentFound receiverParentFound callerDescends receiverPending
      slotOk currentOk (by omega) (by rw [receiverEpochEq]; exact receiverNear) above endNear
  -- The receiver's window reads every window inside it, as the caller does near the parent.
  have firstAbove : parent.slot ≤ first := UInt64.le_iff_toNat_le.mpr (by omega)
  have inside := fun {a b : Slot} (low : first ≤ a) (high : b ≤ receiverLast) =>
    window_ok_of_inside windowOk low high
  have slotNext : addChecked last 1 = .ok slot :=
    (addChecked_ok_iff.mpr ⟨by have := slot.toNat_lt; simp only [UInt64.toNat_one]; omega,
      by simp only [UInt64.toNat_one]; omega⟩)
  -- The caller's window, read by both heads.
  obtain ⟨wcParticipants, wcReceiver, -⟩ :=
    inside (UInt64.le_refl first) lastBefore
  have wcCaller : callerStore.getCommitteesBetweenSlots callerHead.root first last =
      .ok wcParticipants := by
    rw [← agreeReads firstAbove (by
      have := epoch_le_of_slot_le (preset := preset) last slot (by omega)
      omega)]
    exact wcReceiver
  -- The caller's reads, in sets.
  obtain ⟨startSlot, advParticipants, I, firstStart, startCases, advOk, supportEq, supIn,
    equivocatorsIn, equivocators, apart, cover⟩ :=
    caller_margin_sets (UInt64.le_of_eq anchorSlot) (forward u (n + 1) lu callerKnown)
      callerAbsent minLookahead maxLookahead ring slotOk blockOk parentOk firstOk lastOk
      headDescends callerNear registry aligned increment supportOk adversaryOk
  -- The window runs from the slot after the parent's to the time, and the caller's tick is in it.
  have nonemptyNat := UInt64.le_iff_toNat_le.mp nonempty
  obtain ⟨firstTime', firstTimeOk', -, firstTimeLe⟩ := exists_timeAtSlotMs_of_le
    (slot := first) (UInt64.le_iff_toNat_le.mpr (by omega)) beginOk
  rw [firstTimeOk, Except.ok.injEq] at firstTimeOk'
  subst firstTime'
  have firstTimeLeNat := UInt64.le_iff_toNat_le.mp firstTimeLe
  have ordered : firstTime.toNat ≤ time := by omega
  have callerStampLe : x.stamp (n + 1) ≤ time := by
    rw [callerReal.1]
    exact_mod_cast callerTime
  have receiverStampLe : x.stamp k ≤ time := receiverReal.2
  have orderedH : lo - ΔW ≤ time := by omega
  have honestCaller : ∀ v ∈ H, v ∉ (x.cfg (n + 1)).adv := fun v member =>
    UpHonest.not_adv member orderedH callerStampLe
  have honestCallerTick : ∀ v ∈ H, v ∉ (x.cfg n).adv := fun v member =>
    UpHonest.not_adv member orderedH (callerReal.2.trans (by exact_mod_cast callerTime))
  have honestReceiver : ∀ v ∈ H, v ∉ (x.cfg k).adv := fun v member =>
    UpHonest.not_adv member orderedH receiverStampLe
  -- The set's start `lo` is at or before the caller's reading, the windows' start.
  have loCaller : lo ≤ tu := by omega
  -- So a member restarted long before its votes and signings in each window read below.
  have signsFrom : ∀ v ∈ H, ∀ s, lo ≤ s → ∀ n (l : Local _ _ _) t data,
      (x.cfg n).nodes v = some l → (x.cfg n).clock v = some t →
      MaySign config checks sources anchorState anchorBlock assignment genesisTimeMs v t
        l.st.view l.st.state data →
      s ≤ t → t < time →
      ∀ m < n, x.lbl m = .tick v → (∀ j, m < j → j < n → x.lbl j ≠ .tick v) →
        ∀ lm : Local _ _ _,
          (x.cfg (m + 1)).nodes v = some lm → (x.cfg (m + 1)).clock v = some t →
          lm.st.state = l.st.state → lm.st.view ⊆ l.st.view → RestartsBefore x 0 ΔW m v :=
    fun v member s loS n l t data known clock may low high =>
      signerRestarts_of_upHonest x hclock hacts room member n l t data known clock may
        (loS.trans low) high
  have equivocatorsOut : ∀ v ∈ callerStore.equivocatingIndices, v ∉ H := fun v member honest =>
    honestCaller v honest (equivocatingIndices_honest_direct x unforgeable noCut slots
      (fun b hb => by simp [Store.getForkchoiceStore_equivocatingIndices anchored] at hb)
      (n + 1) callerKnown v member)
  have equivocatorsDishonest : ∀ v ∈ I, v ∉ H := fun v member =>
    equivocatorsOut v (equivocators v member)
  -- The Byzantine stake of a caller window is within its share.
  have byzantineOf : ∀ {low high : Slot} {A : Std.TreeSet ValidatorIndex},
      first ≤ low → high ≤ receiverLast →
      callerStore.getCommitteesBetweenSlots callerHead.root low high = .ok A →
      (low ≤ high ∨ Store.activeMembers source A = ∅) →
      100 * stake (fun v => balanceAt source v.toNat) {v ∈ Store.activeMembers source A | v ∉ H} ≤
        config.CONFIRMATION_BYZANTINE_THRESHOLD.toNat *
          stake (fun v => balanceAt source v.toNat) (Store.activeMembers source A) := by
    intro low high A lowLe highLe read cases
    rcases cases with ordered | empty
    · have := reserve low high A lowLe ordered highLe read
      omega
    · simp [empty]
  -- The caller's discount is at most its honest parent voters.
  have discountHonest := Store.le_honest_parentVotersOf_of_computeEmptySlotSupportDiscount
    (J := H) blockOk parentOk firstOk beforeOk parentParticipantsOk discountOk aligned increment
    equivocatorsOut
    ⟨by norm_num, byzantineOf (UInt64.le_refl first) (UInt64.le_trans beforeLast lastBefore)
      parentParticipantsOk (by
      by_cases ordered : first ≤ beforeBlock
      · exact .inl ordered
      · right
        rw [Store.getCommitteesBetweenSlots_of_gt (UInt64.not_le.mp ordered),
          Except.ok.injEq] at parentParticipantsOk
        subst parentParticipantsOk
        rfl)⟩
  -- The receiver's window weighs at most its first epochs, with the exit reserve if covered.
  obtain ⟨finish, members, finishLe, finishNear, membersOk, weightCases⟩ :=
    window_weight_le positive firstOk windowOk sourceMaximumOk exit
  have slotAbove : first ≤ slot := UInt64.le_iff_toNat_le.mpr (by omega)
  have parentSlotLe : parent.slot ≤ slot := UInt64.le_trans firstAbove slotAbove
  -- The new members of the receiver's window, read by both heads.
  obtain ⟨xParticipants, xReceiver, -⟩ := inside slotAbove finishLe
  have xCaller : callerStore.getCommitteesBetweenSlots callerHead.root slot finish =
      .ok xParticipants := by
    rw [← agreeReads parentSlotLe finishNear]
    exact xReceiver
  -- The receiver's facts about the slots of the counted votes.
  have slotLeCurrent : slot ≤ current := UInt64.le_iff_toNat_le.mpr (by omega)
  have blockAbove : parent.slot < block.slot := parentBelow
  -- Honest caller supporters support the root at the receiver.
  have supportersReach : {v ∈ callerStore.supportersOf source ⟨root, .pending⟩ | v ∈ H} ⊆
      {v ∈ receiverStore.supportersOf source ⟨root, .pending⟩ | v ∈ H} := by
    intro v member
    obtain ⟨supporter, honest⟩ := Finset.mem_filter.mp member
    exact Finset.mem_filter.mpr ⟨main (caller_supporter_reaches_direct pos delivery hclock hacts
      relays unforgeable noCut slots admitted votes fits prompt anchored sound anchorSlot
      anchorBoundary family roots absent callerTick callerRestarts callerKnown callerClock
      callerTime callerUpToDate slotOk beginOk timeEq headOk found parentFound
      callerHeadDescends historicalFound historicalBelow callerEpochOk historicalNear
      epochStartOk epochStartTimeOk historyCovers rootCovers callerOnline callerStarted callerUp
      callerRestartsAt callerRestartsBefore receiverTick receiverRestarts receiverKnown
      receiverClock upToDate known finality receiverOnline
      (fun s d low dOk => receiverStarted s d (UInt64.le_trans (UInt64.le_of_lt blockAbove) low)
        dOk)
      (fun s next start low high ok startOk => receiverUp s next start
        (UInt64.le_trans (UInt64.le_of_lt blockAbove) low)
        (UInt64.lt_of_lt_of_le high slotLeCurrent) ok startOk)
      receiverRestartsAt receiverRestartsBefore (honestCallerTick v honest)
      (honestReceiver v honest)
      (fun n l t data known clock may low high => signsFrom v honest _ loEpoch n l t data known
        clock may low (Nat.lt_of_lt_of_le high callerTime))
      (signsFrom v honest _ loCaller) supporter), honest⟩
  -- Honest caller parent voters support the root or vote for the parent at the receiver.
  have parentReach :
      {v ∈ callerStore.parentVotersOf source parentParticipants block parent | v ∈ H} ⊆
        {v ∈ receiverStore.supportersOf source ⟨root, .pending⟩ | v ∈ H} ∪
          {v ∈ receiverStore.parentVotersOf source participants block parent | v ∈ H} := by
    intro v member
    obtain ⟨voter, honest⟩ := Finset.mem_filter.mp member
    rcases caller_parent_voter_reaches_direct pos delivery hclock hacts relays unforgeable noCut
        slots ring admitted votes fits prompt windows anchored sound anchorSlot anchorBoundary
        family roots absent callerTick callerRestarts callerKnown callerClock callerTime
        callerUpToDate slotOk beginOk timeEq headOk lastOk found parentFound callerHeadDescends
        historicalFound historicalBelow callerEpochOk historicalNear epochStartOk
        epochStartTimeOk historyCovers rootCovers callerOnline callerStarted callerUp
        callerRestartsAt callerRestartsBefore receiverTick receiverRestarts receiverKnown
        receiverClock upToDate known finality receiverHeadOk receiverParent currentOk
        receiverEpochOk receiverNear receiverLastOk receiverOnline receiverStarted
        (fun s next start low high ok startOk => receiverUp s next start low
          (UInt64.lt_of_lt_of_le high slotLeCurrent) ok startOk)
        receiverRestartsAt receiverRestartsBefore firstOk beforeOk parentParticipantsOk
        participantsOk (honestCallerTick v honest) (honestReceiver v honest)
        (fun n l t data known clock may low high => signsFrom v honest _ loEpoch n l t data known
          clock may low (Nat.lt_of_lt_of_le high callerTime))
        (signsFrom v honest _ loCaller) voter with
      (supporter | parentVoter | justified) | collision
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨supporter, honest⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨parentVoter, honest⟩)
    · exact absurd justified notJustified
    · exact absurd collision notCollision
  -- A caller supporter is no parent voter.
  have callerApart : Disjoint {v ∈ callerStore.supportersOf source ⟨root, .pending⟩ | v ∈ H}
      {v ∈ callerStore.parentVotersOf source parentParticipants block parent | v ∈ H} :=
    Finset.disjoint_left.mpr fun v supporter voter =>
      not_parentVoter_of_supporter found parentFound parentBelow
        (Finset.mem_filter.mp supporter).1 (Finset.mem_filter.mp voter).1
  have advIn := activeMembers_mono_of_window (source := source) advOk wcCaller firstStart
    (UInt64.le_refl last)
  have parentIn :
      {v ∈ callerStore.parentVotersOf source parentParticipants block parent | v ∈ H} ⊆
        Store.activeMembers source wcParticipants := by
    intro v member
    obtain ⟨inside, ⟨validator, validatorFound, -, active⟩, -⟩ :=
      Store.mem_parentVotersOf.mp (Finset.mem_filter.mp member).1
    exact activeMembers_mono_of_window parentParticipantsOk wcCaller (UInt64.le_refl first)
      beforeLast (Store.mem_activeMembers.mpr ⟨inside, validator, validatorFound, active⟩)
  -- The reserves and the weight, with the exit reserve only when the receiver's window is longer.
  have currentNext : addChecked receiverLast 1 = .ok current :=
    addChecked_ok_iff.mpr ⟨by have := current.toNat_lt; simp only [UInt64.toNat_one]; omega,
      by simp only [UInt64.toNat_one]; omega⟩
  obtain ⟨X, reserveAdv, reserveV, weight⟩ := window_reserves_and_weight_direct reserve
    slotNext currentNext nonempty firstStart lastBefore startCases finishLe advOk wcCaller xCaller
    wcReceiver xReceiver membersOk
    (fun ordered _ => by
      obtain ⟨vParticipants, vReceiver, -⟩ := inside firstStart finishLe
      exact ⟨vParticipants, (agreeReads (UInt64.le_trans firstAbove firstStart) finishNear) ▸
        vReceiver⟩)
    maximumOk sourceMaximumOk weightCases
  -- An honest vote at the caller fixes the model's time of genesis for honest stores.
  have genesisEq : receiverStore.genesisTimeMs = genesisTimeMs := by
    rcases honest_vote_of_margin (J := H) (w := fun v => balanceAt source v.toNat)
        (by rw [← supportEq]; exact margin) supIn equivocatorsIn apart equivocatorsDishonest cover
        discountHonest (by
          rcases startCases with ordered | empty
          · exact .inr (byzantineOf firstStart lastBefore advOk (.inl ordered))
          · left
            simp [empty]) with ⟨v, supporter, honest⟩ | ⟨v, voter⟩
    · obtain ⟨message, -, latest, -⟩ :=
        callerStore.exists_of_voteCountsFor (Store.voteCountsFor_of_mem_supportersOf supporter)
      exact genesis_of_honest_latest_direct x unforgeable votes fits anchored callerKnown
        callerClock (honestCaller v honest) callerTime slotOk beginOk timeEq latest w (k + 1) lw
        receiverKnown
    · obtain ⟨voterIn, honest⟩ := Finset.mem_filter.mp voter
      obtain ⟨-, -, -, message, -, latest, -⟩ := Store.mem_parentVotersOf.mp voterIn
      exact genesis_of_honest_latest_direct x unforgeable votes fits anchored callerKnown
        callerClock (honestCaller v honest) callerTime slotOk beginOk timeEq latest w (k + 1) lw
        receiverKnown
  -- The receiver came online by the caller's slot start, as by the parent slot's deadline.
  have receiverStartedBegin : t₁ ≤ begin.toNat := by
    obtain ⟨due, dueOk⟩ := fits.1
    obtain ⟨parentTime, parentTimeOk, -, parentTimeLe⟩ := exists_timeAtSlotMs_of_le
      parentSlotLe beginOk
    have dueLt := fits.due_lt_slot firstOk parentTimeOk firstTimeOk dueOk
    have deadlineOk : IsAttestationDeadline fork config genesisTimeMs parent.slot
        (parentTime.toNat + due.toNat) := ⟨parentTime, due, parentTimeOk, dueOk, rfl⟩
    have before := fits.before_boundary firstOk parentTimeOk firstTimeOk deadlineOk
    have := receiverStarted parent.slot _ (UInt64.le_refl _) deadlineOk
    omega
  -- Honest new members of the receiver's window support the root there.
  have newReach : {v ∈ Store.activeMembers source xParticipants \
      Store.activeMembers source advParticipants | v ∈ H} ⊆
        {v ∈ receiverStore.supportersOf source ⟨root, .pending⟩ | v ∈ H} := by
    intro v member
    obtain ⟨inX, honest⟩ := Finset.mem_filter.mp member
    have inXm := (Finset.mem_sdiff.mp inX).1
    have active := honest_unslashedActive_of_checkpointState_direct x unslashed anchored
      callerKnown callerClock callerTime sourceOk (honestCaller v honest) inXm
    have receiverRing : ∀ headState,
        receiverStore.blockState receiverHead.root = .ok headState →
        (getCurrentEpoch headState).toNat + preset.MIN_SEED_LOOKAHEAD.toNat + 1 <
          (computeEpochAtSlot preset slot).toNat + preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat := by
      intro headState headRead
      have := (forward w (k + 1) lw receiverKnown).forwardReachable.headState_epoch_le currentOk
        headRead
      rw [receiverEpochEq] at this
      have := epoch_le_of_slot_le (preset := preset) parent.slot slot
        (UInt64.le_iff_toNat_le.mp parentSlotLe)
      omega
    obtain ⟨o'', t₂, memberOnline, memberStarted⟩ := membersOnline v honest
    exact Finset.mem_filter.mpr ⟨main (receiver_window_member_reaches_direct pos delivery hclock
      hacts relays unforgeable noCut slots admitted votes fits prompt windows anchored anchorSlot
      anchorBoundary family roots beginOk (timeEq ▸ rootCovers) receiverTick receiverRestarts
      receiverKnown receiverClock upToDate genesisEq known finality receiverHeadOk currentOk
      (UInt64.lt_of_le_of_lt finishLe finishLt) receiverRing xReceiver receiverOnline
      receiverStartedBegin
      (fun s next start low high ok startOk => receiverUp s next start
        (UInt64.le_trans parentSlotLe low) high ok startOk)
      receiverRestartsAt receiverRestartsBefore (honestReceiver v honest)
      (fun n s c t l a ix vote low high => voterRestarts_of_upHonest x hclock hacts room honest n
        s c t l a ix vote ((loCaller.trans (le_of_eq timeEq)).trans low) high)
      (signsFrom v honest _ (loCaller.trans (le_of_eq timeEq))) active
      (Store.mem_activeMembers.mp inXm).1 memberOnline memberStarted
      (fun s c low high assigned => dutiesUp v honest s c low (UInt64.le_trans high finishLe)
        assigned)), honest⟩
  -- The caller's surplus moves to the receiver's sets.
  have surplus := source_surplus_of_sets (J := H) (w := fun v => balanceAt source v.toNat) half
    (by rw [← supportEq]; exact margin) supIn equivocatorsIn apart equivocatorsDishonest cover
    discountHonest reserveAdv reserveV advIn parentIn weight supportersReach parentReach newReach
    callerApart
  rw [stake_counted_eq fun v member => active_of_mem_supportersOf (Finset.mem_filter.mp member).1,
    stake_counted_eq fun v member => by
      obtain ⟨-, ⟨validator, validatorFound, unslashedV, activeV⟩, -⟩ :=
        Store.mem_parentVotersOf.mp (Finset.mem_filter.mp member).1
      exact List.mem_toFinset.mpr
        (mem_unslashedActiveBalances_of_found validatorFound activeV unslashedV)]
  exact surplus

end EthLib.Consensus.Models.Network.Direct
