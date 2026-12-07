module

public import EthLib.Consensus.Proofs.ForkChoice.RstsDirectHonestHeads
public import EthLib.Consensus.Proofs.ForkChoice.RstsDirectWindows
public import EthLib.Consensus.Proofs.ForkChoice.RstsDirectHistorical
import all EthLib.Consensus.Proofs.ForkChoice.RstsDirectWindows
import all EthLib.Consensus.Proofs.ForkChoice.RstsDirectMiddle

/-!
# Proofs: honest duty votes support a safe prefix, on rsts runs

The duty votes of an interval of slots reach a later receiver, which counts them for the root.

Otherwise the receiver's justified block descends from the root, or two honest stores collide.

The receiver is read right after a tick of its own, restarted long enough before it.

It is up at the slot starts after the duties and just before them, where the votes are owed to it.

Each voter came online by the interval's first time and is up where its clock reads its deadline.
-/

@[expose] public section

namespace EthLib.Consensus.Models.Network.Direct

open Base Uint64 Models Serialization.Ssz

variable {preset : Preset} {fork : Fork}

variable {config : Config} {checks : SignatureChecks} {sources : BlockSources preset fork}
  {anchorState : BeaconState preset fork} {anchorBlock : BeaconBlock preset fork}
  {assignment : Assignment preset} {genesisTimeMs : UInt64} {anchor : Store preset fork}

/-! ## The support of one honest duty voter -/

open Framework.RealStsMulticastMultisetLog in
/-- An honest duty vote of an interval supports the root at a later receiver, or covers it.

The receiver is read right after a tick at the interval's end or later, up where votes are owed.

The voter came online by the interval's first time, and is up where its clock reads its deadline.

Otherwise two honest stores up to the receiver's reading collide on a block. -/
theorem mem_supportersOf_of_duty_interval_core_direct
    {x : Exec (honestNode config checks sources anchorState anchorBlock assignment genesisTimeMs
      anchor)} {Δ ΔW ΔR : ℕ} (pos : 0 < Δ) (delivery : Delivery x 0 Δ ΔW)
    (hclock : ClockAtTime x.toObservedRun) (hacts : ActsWithinSkew 0 x.toObservedRun)
    (relays : RelaysWithin IsBlockOrEnvelope ΔR x) (unforgeable : UnforgeableOnRun x)
    (noCut : NoCrashDuring x.toObservedRun) (slots : 0 < config.SLOT_DURATION_MS)
    {first time : ℕ} (admitted : BlocksAdmitted x 0 (ΔR + Δ) time)
    (fits : DelayFits fork config genesisTimeMs (ΔR + Δ)) (prompt : Prompt x time)
    (anchored : getForkchoiceStore config anchorState anchorBlock = .ok anchor)
    (anchorSlot : anchorBlock.slot = anchorState.slot)
    (anchorBoundary : isStartSlotAtEpoch preset anchorBlock.slot = .ok true)
    -- Finalized-prefix compatibility is assumed.
    (chain : ∀ w i k li lk tk, i ≤ k → (x.cfg i).nodes w = some li →
      (x.cfg k).nodes w = some lk → (x.cfg k).clock w = some tk → tk ≤ time →
      lk.st.state.getCheckpointBlock lk.st.state.justifiedCheckpoint.root
        li.st.state.finalizedCheckpoint.epoch = .ok li.st.state.finalizedCheckpoint.root)
    -- Nonzero state roots of held blocks are assumed.
    (nonzero : HeldBlockStateRootsNonzero x time)
    {begin next : Slot} {beginTime endTime : UInt64}
    -- The interval runs over the slots from `begin`, included, to `next`, excluded.
    --
    -- Each honest vote it assumes also passes the committee check in its target state.
    (votes : VotesInSlots x begin next)
    (beginTimeOk : computeTimeAtSlotMs config genesisTimeMs begin = .ok beginTime)
    (endTimeOk : computeTimeAtSlotMs config genesisTimeMs next = .ok endTime)
    (fresh : first ≤ beginTime.toNat) (complete : endTime.toNat ≤ time) {root : Root}
    (safe : HonestHeadsCover x 0 ΔW root first time)
    -- The receiver came online by the first time.
    {w : ValidatorIndex} {m t₀ : ℕ} (online : ComesOnlineAt x w m t₀) (started : t₀ ≤ first)
    -- It is up just before each slot start that follows a slot of the interval.
    (upBefore : ∀ slot following (start : UInt64), begin ≤ slot → slot < next →
      addChecked slot 1 = .ok following →
      computeTimeAtSlotMs config genesisTimeMs following = .ok start →
      ∃ i t, (x.cfg i).clock w = some t ∧ t + 1 = start.toNat ∧ (x.cfg i).nodes w ≠ none ∧
        w ∉ (x.cfg i).crashed)
    -- It is up at each of those slot starts too.
    (upAt : ∀ slot following (start : UInt64), begin ≤ slot → slot < next →
      addChecked slot 1 = .ok following →
      computeTimeAtSlotMs config genesisTimeMs following = .ok start →
      ∃ i, (x.cfg i).clock w = some start.toNat ∧ (x.cfg i).nodes w ≠ none ∧
        w ∉ (x.cfg i).crashed)
    -- The receiver is read right after a tick, after its restarts by the catch-up bound.
    {k : ℕ} (acts : x.lbl k = .tick w) (restarts : RestartsBefore x 0 ΔW k w)
    {lk : Local _ _ _} (receiverKnown : (x.cfg (k + 1)).nodes w = some lk)
    (receiverClock : (x.cfg (k + 1)).clock w = some time)
    -- It is restarted long enough before its ticks at slot starts up to its reading.
    (restartsAt : RestartsFromSlots x 0 ΔW w time)
    -- It is also restarted long enough before its ticks just before those slot starts.
    (restartsBefore : ∀ slot (start : UInt64),
      computeTimeAtSlotMs config genesisTimeMs slot = .ok start → start.toNat ≤ time →
      ∀ t, t + 1 = start.toNat → ∀ j, x.lbl j = .tick w → (x.cfg (j + 1)).clock w = some t →
      RestartsBefore x 0 ΔW j w)
    (upToDate : UpToDate config checks sources time lk.st.view lk.st.state)
    {rootBlock : BeaconBlock preset fork} (known : lk.st.state.blocks[root]? = some rootBlock)
    -- The root is assumed to fit each finalized checkpoint seen since the safe interval starts.
    (rootFinal : ∀ k' lk' tk', k' ≤ k + 1 → (x.cfg k').nodes w = some lk' →
      (x.cfg k').clock w = some tk' → first ≤ tk' →
      UpToDate config checks sources tk' lk'.st.view lk'.st.state →
      (∃ boundary,
        computeStartSlotAtEpoch preset lk'.st.state.finalizedCheckpoint.epoch = .ok boundary ∧
          boundary ≤ rootBlock.slot ∧
        lk.st.state.getCheckpointBlock root lk'.st.state.finalizedCheckpoint.epoch =
          .ok lk'.st.state.finalizedCheckpoint.root) ∨
      lk.st.state.isAncestor ⟨lk'.st.state.finalizedCheckpoint.root, .pending⟩
        ⟨root, .pending⟩ = .ok true)
    {state : BeaconState preset fork} {v : ValidatorIndex}
    -- The voter is not corrupted at the receiver's tick, so at no earlier step.
    (honest : v ∉ (x.cfg k).adv)
    -- The voter's restarts are long enough before its votes and signings in the window.
    (voterRestarts : ∀ n slot committeeIndex t l attestation indexed,
      VoteAt x v slot committeeIndex t n l attestation indexed → first ≤ t → t < time →
      ∀ m < n, x.lbl m = .tick v → (∀ j, m < j → j < n → x.lbl j ≠ .tick v) →
        ∀ lm : Local _ _ _,
          (x.cfg (m + 1)).nodes v = some lm → (x.cfg (m + 1)).clock v = some t →
          lm.st.state = l.st.state → lm.st.view ⊆ l.st.view → RestartsBefore x 0 ΔW m v)
    (signerRestarts : ∀ n (l : Local _ _ _) t data,
      (x.cfg n).nodes v = some l → (x.cfg n).clock v = some t →
      MaySign config checks sources anchorState anchorBlock assignment genesisTimeMs v t
        l.st.view l.st.state data →
      first ≤ t → t < time →
      ∀ m < n, x.lbl m = .tick v → (∀ j, m < j → j < n → x.lbl j ≠ .tick v) →
        ∀ lm : Local _ _ _,
          (x.cfg (m + 1)).nodes v = some lm → (x.cfg (m + 1)).clock v = some t →
          lm.st.state = l.st.state → lm.st.view ⊆ l.st.view → RestartsBefore x 0 ΔW m v)
    (active : v ∈ ((unslashedActiveBalances state).map (·.1)).toFinset)
    -- The voter came online by the first time.
    {o t₁ : ℕ} (voterOnline : ComesOnlineAt x v o t₁) (voterStarted : t₁ ≤ first)
    -- It has a duty in the interval, and is up at a step where its clock reads the deadline.
    (duty : ∃ slot committeeIndex, begin ≤ slot ∧ slot < next ∧
      assignment.committee v slot = some committeeIndex ∧
      ∀ deadline, IsAttestationDeadline fork config genesisTimeMs slot deadline →
        ∃ i, (x.cfg i).clock v = some deadline ∧ (x.cfg i).nodes v ≠ none ∧
          v ∉ (x.cfg i).crashed) :
    (v ∈ lk.st.state.supportersOf state ⟨root, .pending⟩ ∨
      lk.st.state.isAncestor ⟨lk.st.state.justifiedCheckpoint.root, .pending⟩
        ⟨root, .pending⟩ = .ok true) ∨
    HonestCollision x time := by
  have rootAbove := (forwardReachable_direct x
    (fun _ => Store.ForwardReachable.anchor anchored) (k + 1) w lk
      receiverKnown).1.reachable.anchorSlot_le (UInt64.le_of_eq anchorSlot) known
  obtain ⟨slot, committee, beginLe, slotLt, assigned, voterUp⟩ := duty
  obtain ⟨followingSlot, slotTime, followingTime, deadline, n, l, attestation, indexed,
      nextSlotOk, slotTimeOk, followingTimeOk, deadlineOk, firstLe, beforeBoundary,
      boundaryLe, vote, committees⟩ := exists_voteAt_of_duty_interval_direct votes fits
    beginTimeOk endTimeOk fresh complete voterOnline voterStarted beginLe slotLt assigned voterUp
  obtain ⟨due, dueOk⟩ := fits.1
  have dueLt := fits.due_lt_slot nextSlotOk slotTimeOk followingTimeOk dueOk
  obtain ⟨dataSlot, dataEpoch, -⟩ :=
    vote.data_head_direct anchored (UInt64.le_of_eq anchorSlot) deadlineOk dueOk dueLt
  rcases latest_rank_of_voteAt_direct pos delivery hclock hacts relays unforgeable noCut slots
      admitted fits prompt anchored anchorSlot anchorBoundary chain nonzero vote committees
      nextSlotOk slotTimeOk followingTimeOk deadlineOk online (started.trans firstLe)
      (upBefore slot followingSlot followingTime beginLe slotLt nextSlotOk followingTimeOk)
      (upAt slot followingSlot followingTime beginLe slotLt nextSlotOk followingTimeOk)
      acts restarts receiverKnown receiverClock boundaryLe restartsAt restartsBefore upToDate
      honest known
      (fun head headOk => safe deadline firstLe (by omega) v n l deadline head vote.known
        vote.atTime rfl
        (voterRestarts n slot committee deadline l attestation indexed vote firstLe (by omega))
        vote.upToDate headOk)
      (fun k' lk' tk' le known' clock' after current =>
        (rootFinal k' lk' tk' le known' clock' (firstLe.trans after) current).imp_left
          .inl) with
    (⟨latest, latestOk, rank⟩ | ⟨covered, -⟩) | collision
  rotate_left
  · exact .inl (.inr covered)
  · exact .inr collision
  -- The tick corrupts no one, so the voter is honest right after it.
  have honestAfter : v ∉ (x.cfg (k + 1)).adv := by
    have kept : (x.cfg (k + 1)).adv = (x.cfg k).adv :=
      (x.step_at k).adv_eq (by rw [acts]; intro _; simp)
    rwa [kept]
  have anchorEmpty := Store.getForkchoiceStore_equivocatingIndices anchored
  have counted : v ∉ lk.st.state.equivocatingIndices := fun member =>
    honestAfter (equivocatingIndices_honest_direct x unforgeable noCut slots
      (fun u hu => by simp [anchorEmpty] at hu) (k + 1) receiverKnown v member)
  -- Each signed origin of the latest vote is at or after the duty slot, a lower bound on its start.
  refine (mem_supportersOf_of_latest_signed_direct x unforgeable anchored receiverKnown
    receiverClock honest latestOk counted upToDate (le_refl time) dueOk dueLt ?_
    (fun earlier hfirst htime => safe earlier hfirst htime) known rootAbove active acts hclock
    hacts signerRestarts).imp Or.inl id
  intro other signedIn otherTime latestEq seen signedOther otherTimeOk
  have floor : slot ≤ other.data.slot := vote.slot_le_of_latest_rank_direct unforgeable noCut
    slots anchored dataSlot dataEpoch receiverKnown honestAfter latestOk rank seen signedOther
    latestEq
  obtain ⟨beginTime', beginOk', _, timeLe⟩ :=
    exists_timeAtSlotMs_of_le (UInt64.le_trans beginLe floor) otherTimeOk
  have same := Except.ok.inj (beginOk'.symm.trans beginTimeOk)
  subst beginTime'
  have timeLe := UInt64.le_iff_toNat_le.mp timeLe
  omega

open Framework.RealStsMulticastMultisetLog in
/-- An honest duty vote of an epoch supports the root at a later receiver, or covers it.

The receiver is read right after a tick at the epoch's end or later, up where votes are owed.

The voter came online by the epoch's first time, and is up where its clock reads its deadline.

Otherwise two honest stores up to the receiver's reading collide on a block. -/
private theorem mem_supportersOf_of_duty_epoch_core_direct
    {x : Exec (honestNode config checks sources anchorState anchorBlock assignment genesisTimeMs
      anchor)} {Δ ΔW ΔR : ℕ} (pos : 0 < Δ) (delivery : Delivery x 0 Δ ΔW)
    (hclock : ClockAtTime x.toObservedRun) (hacts : ActsWithinSkew 0 x.toObservedRun)
    (relays : RelaysWithin IsBlockOrEnvelope ΔR x) (unforgeable : UnforgeableOnRun x)
    (noCut : NoCrashDuring x.toObservedRun) (slots : 0 < config.SLOT_DURATION_MS)
    {first time : ℕ} (admitted : BlocksAdmitted x 0 (ΔR + Δ) time)
    (fits : DelayFits fork config genesisTimeMs (ΔR + Δ)) (prompt : Prompt x time)
    (anchored : getForkchoiceStore config anchorState anchorBlock = .ok anchor)
    (anchorSlot : anchorBlock.slot = anchorState.slot)
    (anchorBoundary : isStartSlotAtEpoch preset anchorBlock.slot = .ok true)
    -- Finalized-prefix compatibility is assumed.
    (chain : ∀ w i k li lk tk, i ≤ k → (x.cfg i).nodes w = some li →
      (x.cfg k).nodes w = some lk → (x.cfg k).clock w = some tk → tk ≤ time →
      lk.st.state.getCheckpointBlock lk.st.state.justifiedCheckpoint.root
        li.st.state.finalizedCheckpoint.epoch = .ok li.st.state.finalizedCheckpoint.root)
    -- Nonzero state roots of held blocks are assumed.
    (nonzero : HeldBlockStateRootsNonzero x time)
    {epoch : Epoch} {begin next : Slot} {beginTime endTime : UInt64}
    -- The interval is the slots of one epoch.
    --
    -- Each honest vote it assumes also passes the committee check in its target state.
    (votes : VotesInSlots x begin next)
    (_beginOk : computeStartSlotAtEpoch preset epoch = .ok begin)
    (_nextOk : addChecked begin preset.SLOTS_PER_EPOCH = .ok next)
    (beginTimeOk : computeTimeAtSlotMs config genesisTimeMs begin = .ok beginTime)
    (endTimeOk : computeTimeAtSlotMs config genesisTimeMs next = .ok endTime)
    (fresh : first ≤ beginTime.toNat) (complete : endTime.toNat ≤ time) {root : Root}
    (safe : HonestHeadsCover x 0 ΔW root first time)
    -- The receiver came online by the first time.
    {w : ValidatorIndex} {m t₀ : ℕ} (online : ComesOnlineAt x w m t₀) (started : t₀ ≤ first)
    -- It is up just before each slot start that follows a slot of the interval.
    (upBefore : ∀ slot following (start : UInt64), begin ≤ slot → slot < next →
      addChecked slot 1 = .ok following →
      computeTimeAtSlotMs config genesisTimeMs following = .ok start →
      ∃ i t, (x.cfg i).clock w = some t ∧ t + 1 = start.toNat ∧ (x.cfg i).nodes w ≠ none ∧
        w ∉ (x.cfg i).crashed)
    -- It is up at each of those slot starts too.
    (upAt : ∀ slot following (start : UInt64), begin ≤ slot → slot < next →
      addChecked slot 1 = .ok following →
      computeTimeAtSlotMs config genesisTimeMs following = .ok start →
      ∃ i, (x.cfg i).clock w = some start.toNat ∧ (x.cfg i).nodes w ≠ none ∧
        w ∉ (x.cfg i).crashed)
    -- The receiver is read right after a tick, after its restarts by the catch-up bound.
    {k : ℕ} (acts : x.lbl k = .tick w) (restarts : RestartsBefore x 0 ΔW k w)
    {lk : Local _ _ _} (receiverKnown : (x.cfg (k + 1)).nodes w = some lk)
    (receiverClock : (x.cfg (k + 1)).clock w = some time)
    -- It is restarted long enough before its ticks at slot starts up to its reading.
    (restartsAt : RestartsFromSlots x 0 ΔW w time)
    -- It is also restarted long enough before its ticks just before those slot starts.
    (restartsBefore : ∀ slot (start : UInt64),
      computeTimeAtSlotMs config genesisTimeMs slot = .ok start → start.toNat ≤ time →
      ∀ t, t + 1 = start.toNat → ∀ j, x.lbl j = .tick w → (x.cfg (j + 1)).clock w = some t →
      RestartsBefore x 0 ΔW j w)
    (upToDate : UpToDate config checks sources time lk.st.view lk.st.state)
    {rootBlock : BeaconBlock preset fork} (known : lk.st.state.blocks[root]? = some rootBlock)
    -- The root is assumed to fit each finalized checkpoint seen since the safe interval starts.
    (rootFinal : ∀ k' lk' tk', k' ≤ k + 1 → (x.cfg k').nodes w = some lk' →
      (x.cfg k').clock w = some tk' → first ≤ tk' →
      UpToDate config checks sources tk' lk'.st.view lk'.st.state →
      (∃ boundary,
        computeStartSlotAtEpoch preset lk'.st.state.finalizedCheckpoint.epoch = .ok boundary ∧
          boundary ≤ rootBlock.slot ∧
        lk.st.state.getCheckpointBlock root lk'.st.state.finalizedCheckpoint.epoch =
          .ok lk'.st.state.finalizedCheckpoint.root) ∨
      lk.st.state.isAncestor ⟨lk'.st.state.finalizedCheckpoint.root, .pending⟩
        ⟨root, .pending⟩ = .ok true)
    {state : BeaconState preset fork} {v : ValidatorIndex}
    -- The voter is not corrupted at the receiver's tick, so at no earlier step.
    (honest : v ∉ (x.cfg k).adv)
    -- The voter's restarts are long enough before its votes and signings in the window.
    (voterRestarts : ∀ n slot committeeIndex t l attestation indexed,
      VoteAt x v slot committeeIndex t n l attestation indexed → first ≤ t → t < time →
      ∀ m < n, x.lbl m = .tick v → (∀ j, m < j → j < n → x.lbl j ≠ .tick v) →
        ∀ lm : Local _ _ _,
          (x.cfg (m + 1)).nodes v = some lm → (x.cfg (m + 1)).clock v = some t →
          lm.st.state = l.st.state → lm.st.view ⊆ l.st.view → RestartsBefore x 0 ΔW m v)
    (signerRestarts : ∀ n (l : Local _ _ _) t data,
      (x.cfg n).nodes v = some l → (x.cfg n).clock v = some t →
      MaySign config checks sources anchorState anchorBlock assignment genesisTimeMs v t
        l.st.view l.st.state data →
      first ≤ t → t < time →
      ∀ m < n, x.lbl m = .tick v → (∀ j, m < j → j < n → x.lbl j ≠ .tick v) →
        ∀ lm : Local _ _ _,
          (x.cfg (m + 1)).nodes v = some lm → (x.cfg (m + 1)).clock v = some t →
          lm.st.state = l.st.state → lm.st.view ⊆ l.st.view → RestartsBefore x 0 ΔW m v)
    (active : v ∈ ((unslashedActiveBalances state).map (·.1)).toFinset)
    -- The voter came online by the first time.
    {o t₁ : ℕ} (voterOnline : ComesOnlineAt x v o t₁) (voterStarted : t₁ ≤ first)
    -- It has a duty in the interval, and is up at a step where its clock reads the deadline.
    (duty : ∃ slot committeeIndex, begin ≤ slot ∧ slot < next ∧
      assignment.committee v slot = some committeeIndex ∧
      ∀ deadline, IsAttestationDeadline fork config genesisTimeMs slot deadline →
        ∃ i, (x.cfg i).clock v = some deadline ∧ (x.cfg i).nodes v ≠ none ∧
          v ∉ (x.cfg i).crashed) :
    (v ∈ lk.st.state.supportersOf state ⟨root, .pending⟩ ∨
      lk.st.state.isAncestor ⟨lk.st.state.justifiedCheckpoint.root, .pending⟩
        ⟨root, .pending⟩ = .ok true) ∨
    HonestCollision x time :=
  mem_supportersOf_of_duty_interval_core_direct pos delivery hclock hacts relays unforgeable noCut
    slots admitted fits prompt anchored anchorSlot anchorBoundary chain nonzero votes beginTimeOk
    endTimeOk fresh complete safe online started upBefore upAt acts restarts receiverKnown
    receiverClock restartsAt restartsBefore upToDate known rootFinal honest voterRestarts
    signerRestarts active voterOnline
    voterStarted duty

open Framework.RealStsMulticastMultisetLog in
/-- An honest duty vote of an epoch supports the root at a later receiver, or covers it.

Finalized-prefix compatibility is assumed only for checkpoints up to the horizon of honest epochs.

The receiver is read right after a tick at the epoch's end or later, up where votes are owed.

Otherwise two honest stores up to the receiver's reading collide on a block. -/
theorem mem_supportersOf_of_duty_epoch_direct
    {x : Exec (honestNode config checks sources anchorState anchorBlock assignment genesisTimeMs
      anchor)} {Δ ΔW ΔR : ℕ} (pos : 0 < Δ) (delivery : Delivery x 0 Δ ΔW)
    (hclock : ClockAtTime x.toObservedRun) (hacts : ActsWithinSkew 0 x.toObservedRun)
    (relays : RelaysWithin IsBlockOrEnvelope ΔR x) (unforgeable : UnforgeableOnRun x)
    (noCut : NoCrashDuring x.toObservedRun) (slots : 0 < config.SLOT_DURATION_MS)
    {first time : ℕ} (admitted : BlocksAdmitted x 0 (ΔR + Δ) time)
    (fits : DelayFits fork config genesisTimeMs (ΔR + Δ)) (prompt : Prompt x time)
    (anchored : getForkchoiceStore config anchorState anchorBlock = .ok anchor)
    (sound : Invariant anchorState)
    (anchorSlot : anchorBlock.slot = anchorState.slot)
    (anchorBoundary : isStartSlotAtEpoch preset anchorBlock.slot = .ok true)
    {horizon : Epoch}
    -- Finalized-prefix compatibility is assumed for checkpoints up to the horizon.
    (chain : ∀ u w n k lu lw tu tw, (x.cfg n).nodes u = some lu → (x.cfg n).clock u = some tu →
      tu ≤ time → (x.cfg k).nodes w = some lw → (x.cfg k).clock w = some tw → tw ≤ time →
      ∀ checkpoint : Checkpoint,
      (checkpoint = lw.st.state.justifiedCheckpoint ∨
        checkpoint = lw.st.state.unrealizedJustifiedCheckpoint) →
      lu.st.state.finalizedCheckpoint.epoch ≤ checkpoint.epoch →
      checkpoint.epoch ≤ horizon →
      lw.st.state.getCheckpointBlock checkpoint.root lu.st.state.finalizedCheckpoint.epoch =
        .ok lu.st.state.finalizedCheckpoint.root)
    -- The current epochs of honest stores up to the time are at most the horizon.
    (inHorizon : HonestStoreEpochsBounded x horizon time)
    -- Nonzero state roots of held blocks are assumed.
    (nonzero : HeldBlockStateRootsNonzero x time)
    {epoch : Epoch} {begin next : Slot} {beginTime endTime : UInt64}
    -- The interval is the slots of one epoch.
    --
    -- Each honest vote it assumes also passes the committee check in its target state.
    (votes : VotesInSlots x begin next)
    (beginOk : computeStartSlotAtEpoch preset epoch = .ok begin)
    (nextOk : addChecked begin preset.SLOTS_PER_EPOCH = .ok next)
    (beginTimeOk : computeTimeAtSlotMs config genesisTimeMs begin = .ok beginTime)
    (endTimeOk : computeTimeAtSlotMs config genesisTimeMs next = .ok endTime)
    (fresh : first ≤ beginTime.toNat) (complete : endTime.toNat ≤ time) {root : Root}
    (safe : HonestHeadsCover x 0 ΔW root first time)
    -- The receiver came online by the first time.
    {w : ValidatorIndex} {m t₀ : ℕ} (online : ComesOnlineAt x w m t₀) (started : t₀ ≤ first)
    -- It is up just before each slot start that follows a slot of the interval.
    (upBefore : ∀ slot following (start : UInt64), begin ≤ slot → slot < next →
      addChecked slot 1 = .ok following →
      computeTimeAtSlotMs config genesisTimeMs following = .ok start →
      ∃ i t, (x.cfg i).clock w = some t ∧ t + 1 = start.toNat ∧ (x.cfg i).nodes w ≠ none ∧
        w ∉ (x.cfg i).crashed)
    -- It is up at each of those slot starts too.
    (upAt : ∀ slot following (start : UInt64), begin ≤ slot → slot < next →
      addChecked slot 1 = .ok following →
      computeTimeAtSlotMs config genesisTimeMs following = .ok start →
      ∃ i, (x.cfg i).clock w = some start.toNat ∧ (x.cfg i).nodes w ≠ none ∧
        w ∉ (x.cfg i).crashed)
    -- The receiver is read right after a tick, after its restarts by the catch-up bound.
    {k : ℕ} (acts : x.lbl k = .tick w) (restarts : RestartsBefore x 0 ΔW k w)
    {lk : Local _ _ _} (receiverKnown : (x.cfg (k + 1)).nodes w = some lk)
    (receiverClock : (x.cfg (k + 1)).clock w = some time)
    -- It is restarted long enough before its ticks at slot starts up to its reading.
    (restartsAt : RestartsFromSlots x 0 ΔW w time)
    -- It is also restarted long enough before its ticks just before those slot starts.
    (restartsBefore : ∀ slot (start : UInt64),
      computeTimeAtSlotMs config genesisTimeMs slot = .ok start → start.toNat ≤ time →
      ∀ t, t + 1 = start.toNat → ∀ j, x.lbl j = .tick w → (x.cfg (j + 1)).clock w = some t →
      RestartsBefore x 0 ΔW j w)
    (upToDate : UpToDate config checks sources time lk.st.view lk.st.state)
    {rootBlock : BeaconBlock preset fork} (known : lk.st.state.blocks[root]? = some rootBlock)
    -- The root is assumed to fit each finalized checkpoint seen since the safe interval starts.
    (rootFinal : ∀ k' lk' tk', k' ≤ k + 1 → (x.cfg k').nodes w = some lk' →
      (x.cfg k').clock w = some tk' → first ≤ tk' →
      UpToDate config checks sources tk' lk'.st.view lk'.st.state →
      (∃ boundary,
        computeStartSlotAtEpoch preset lk'.st.state.finalizedCheckpoint.epoch = .ok boundary ∧
          boundary ≤ rootBlock.slot ∧
        lk.st.state.getCheckpointBlock root lk'.st.state.finalizedCheckpoint.epoch =
          .ok lk'.st.state.finalizedCheckpoint.root) ∨
      lk.st.state.isAncestor ⟨lk'.st.state.finalizedCheckpoint.root, .pending⟩
        ⟨root, .pending⟩ = .ok true)
    {state : BeaconState preset fork} {v : ValidatorIndex}
    -- The voter is not corrupted at the receiver's tick, so at no earlier step.
    (honest : v ∉ (x.cfg k).adv)
    -- The voter's restarts are long enough before its votes and signings in the window.
    (voterRestarts : ∀ n slot committeeIndex t l attestation indexed,
      VoteAt x v slot committeeIndex t n l attestation indexed → first ≤ t → t < time →
      ∀ m < n, x.lbl m = .tick v → (∀ j, m < j → j < n → x.lbl j ≠ .tick v) →
        ∀ lm : Local _ _ _,
          (x.cfg (m + 1)).nodes v = some lm → (x.cfg (m + 1)).clock v = some t →
          lm.st.state = l.st.state → lm.st.view ⊆ l.st.view → RestartsBefore x 0 ΔW m v)
    (signerRestarts : ∀ n (l : Local _ _ _) t data,
      (x.cfg n).nodes v = some l → (x.cfg n).clock v = some t →
      MaySign config checks sources anchorState anchorBlock assignment genesisTimeMs v t
        l.st.view l.st.state data →
      first ≤ t → t < time →
      ∀ m < n, x.lbl m = .tick v → (∀ j, m < j → j < n → x.lbl j ≠ .tick v) →
        ∀ lm : Local _ _ _,
          (x.cfg (m + 1)).nodes v = some lm → (x.cfg (m + 1)).clock v = some t →
          lm.st.state = l.st.state → lm.st.view ⊆ l.st.view → RestartsBefore x 0 ΔW m v)
    (active : v ∈ ((unslashedActiveBalances state).map (·.1)).toFinset)
    -- The voter came online by the first time.
    {o t₁ : ℕ} (voterOnline : ComesOnlineAt x v o t₁) (voterStarted : t₁ ≤ first)
    -- It has a duty in the interval, and is up at a step where its clock reads the deadline.
    (duty : ∃ slot committeeIndex, begin ≤ slot ∧ slot < next ∧
      assignment.committee v slot = some committeeIndex ∧
      ∀ deadline, IsAttestationDeadline fork config genesisTimeMs slot deadline →
        ∃ i, (x.cfg i).clock v = some deadline ∧ (x.cfg i).nodes v ≠ none ∧
          v ∉ (x.cfg i).crashed) :
    (v ∈ lk.st.state.supportersOf state ⟨root, .pending⟩ ∨
      lk.st.state.isAncestor ⟨lk.st.state.justifiedCheckpoint.root, .pending⟩
        ⟨root, .pending⟩ = .ok true) ∨
    HonestCollision x time :=
  mem_supportersOf_of_duty_epoch_core_direct pos delivery hclock hacts relays unforgeable noCut
    slots admitted fits prompt anchored anchorSlot anchorBoundary (finalized_prefix_of_chain_direct
    x anchored sound slots anchorSlot chain inHorizon) nonzero votes beginOk nextOk beginTimeOk
    endTimeOk fresh complete safe online started upBefore upAt acts restarts receiverKnown
    receiverClock restartsAt restartsBefore upToDate known rootFinal honest voterRestarts
    signerRestarts active voterOnline
    voterStarted duty

open Framework.RealStsMulticastMultisetLog in
/-- An honest duty vote of an epoch supports the root at a later receiver, or covers it.

Otherwise two honest stores up to the receiver's reading collide on a block.

Otherwise again an honest validator's justified and finalized roots disagree, with evidence.

The evidence is relative to the anchor. -/
theorem mem_supportersOf_of_duty_epoch_or_accountable_direct
    {x : Exec (honestNode config checks sources anchorState anchorBlock assignment genesisTimeMs
      anchor)} {Δ ΔW ΔR : ℕ} (pos : 0 < Δ) (delivery : Delivery x 0 Δ ΔW)
    (hclock : ClockAtTime x.toObservedRun) (hacts : ActsWithinSkew 0 x.toObservedRun)
    (relays : RelaysWithin IsBlockOrEnvelope ΔR x) (unforgeable : UnforgeableOnRun x)
    (noCut : NoCrashDuring x.toObservedRun) (slots : 0 < config.SLOT_DURATION_MS)
    {first time : ℕ} (admitted : BlocksAdmitted x 0 (ΔR + Δ) time)
    (fits : DelayFits fork config genesisTimeMs (ΔR + Δ)) (prompt : Prompt x time)
    (anchored : getForkchoiceStore config anchorState anchorBlock = .ok anchor)
    (sound : Invariant anchorState)
    (anchorSlot : anchorBlock.slot = anchorState.slot)
    (anchorBoundary : isStartSlotAtEpoch preset anchorBlock.slot = .ok true)
    {horizon : Epoch}
    (parameters : DirectSafety.Parameters preset)
    {g : ForkedBeaconState preset} (genesis : Genesis config checks g)
    (pre : Run config checks g ⟨fork, anchorState⟩)
    (early : HeldStatesBeforeUpgrade x time)
    (enough : HeldRunStakeFloor x pre horizon time)
    (heldEnough : HeldTerminalStakeFloor x horizon time)
    (anchorParent : AnchorParentAbsent x time)
    -- The current epochs of honest stores up to the time are at most the horizon.
    (inHorizon : HonestStoreEpochsBounded x horizon time)
    -- Nonzero state roots of held blocks are assumed.
    (nonzero : HeldBlockStateRootsNonzero x time)
    {epoch : Epoch} {begin next : Slot} {beginTime endTime : UInt64}
    -- The interval is the slots of one epoch.
    --
    -- Each honest vote it assumes also passes the committee check in its target state.
    (votes : VotesInSlots x begin next)
    (beginOk : computeStartSlotAtEpoch preset epoch = .ok begin)
    (nextOk : addChecked begin preset.SLOTS_PER_EPOCH = .ok next)
    (beginTimeOk : computeTimeAtSlotMs config genesisTimeMs begin = .ok beginTime)
    (endTimeOk : computeTimeAtSlotMs config genesisTimeMs next = .ok endTime)
    (fresh : first ≤ beginTime.toNat) (complete : endTime.toNat ≤ time) {root : Root}
    (safe : HonestHeadsCover x 0 ΔW root first time)
    -- The receiver came online by the first time.
    {w : ValidatorIndex} {m t₀ : ℕ} (online : ComesOnlineAt x w m t₀) (started : t₀ ≤ first)
    -- It is up just before each slot start that follows a slot of the interval.
    (upBefore : ∀ slot following (start : UInt64), begin ≤ slot → slot < next →
      addChecked slot 1 = .ok following →
      computeTimeAtSlotMs config genesisTimeMs following = .ok start →
      ∃ i t, (x.cfg i).clock w = some t ∧ t + 1 = start.toNat ∧ (x.cfg i).nodes w ≠ none ∧
        w ∉ (x.cfg i).crashed)
    -- It is up at each of those slot starts too.
    (upAt : ∀ slot following (start : UInt64), begin ≤ slot → slot < next →
      addChecked slot 1 = .ok following →
      computeTimeAtSlotMs config genesisTimeMs following = .ok start →
      ∃ i, (x.cfg i).clock w = some start.toNat ∧ (x.cfg i).nodes w ≠ none ∧
        w ∉ (x.cfg i).crashed)
    -- The receiver is read right after a tick, after its restarts by the catch-up bound.
    {k : ℕ} (acts : x.lbl k = .tick w) (restarts : RestartsBefore x 0 ΔW k w)
    {lk : Local _ _ _} (receiverKnown : (x.cfg (k + 1)).nodes w = some lk)
    (receiverClock : (x.cfg (k + 1)).clock w = some time)
    -- It is restarted long enough before its ticks at slot starts up to its reading.
    (restartsAt : RestartsFromSlots x 0 ΔW w time)
    -- It is also restarted long enough before its ticks just before those slot starts.
    (restartsBefore : ∀ slot (start : UInt64),
      computeTimeAtSlotMs config genesisTimeMs slot = .ok start → start.toNat ≤ time →
      ∀ t, t + 1 = start.toNat → ∀ j, x.lbl j = .tick w → (x.cfg (j + 1)).clock w = some t →
      RestartsBefore x 0 ΔW j w)
    (upToDate : UpToDate config checks sources time lk.st.view lk.st.state)
    {rootBlock : BeaconBlock preset fork} (known : lk.st.state.blocks[root]? = some rootBlock)
    -- The root is assumed to fit each finalized checkpoint seen since the safe interval starts.
    (rootFinal : ∀ k' lk' tk', k' ≤ k + 1 → (x.cfg k').nodes w = some lk' →
      (x.cfg k').clock w = some tk' → first ≤ tk' →
      UpToDate config checks sources tk' lk'.st.view lk'.st.state →
      (∃ boundary,
        computeStartSlotAtEpoch preset lk'.st.state.finalizedCheckpoint.epoch = .ok boundary ∧
          boundary ≤ rootBlock.slot ∧
        lk.st.state.getCheckpointBlock root lk'.st.state.finalizedCheckpoint.epoch =
          .ok lk'.st.state.finalizedCheckpoint.root) ∨
      lk.st.state.isAncestor ⟨lk'.st.state.finalizedCheckpoint.root, .pending⟩
        ⟨root, .pending⟩ = .ok true)
    {state : BeaconState preset fork} {v : ValidatorIndex}
    -- The voter is not corrupted at the receiver's tick, so at no earlier step.
    (honest : v ∉ (x.cfg k).adv)
    -- The voter's restarts are long enough before its votes and signings in the window.
    (voterRestarts : ∀ n slot committeeIndex t l attestation indexed,
      VoteAt x v slot committeeIndex t n l attestation indexed → first ≤ t → t < time →
      ∀ m < n, x.lbl m = .tick v → (∀ j, m < j → j < n → x.lbl j ≠ .tick v) →
        ∀ lm : Local _ _ _,
          (x.cfg (m + 1)).nodes v = some lm → (x.cfg (m + 1)).clock v = some t →
          lm.st.state = l.st.state → lm.st.view ⊆ l.st.view → RestartsBefore x 0 ΔW m v)
    (signerRestarts : ∀ n (l : Local _ _ _) t data,
      (x.cfg n).nodes v = some l → (x.cfg n).clock v = some t →
      MaySign config checks sources anchorState anchorBlock assignment genesisTimeMs v t
        l.st.view l.st.state data →
      first ≤ t → t < time →
      ∀ m < n, x.lbl m = .tick v → (∀ j, m < j → j < n → x.lbl j ≠ .tick v) →
        ∀ lm : Local _ _ _,
          (x.cfg (m + 1)).nodes v = some lm → (x.cfg (m + 1)).clock v = some t →
          lm.st.state = l.st.state → lm.st.view ⊆ l.st.view → RestartsBefore x 0 ΔW m v)
    (active : v ∈ ((unslashedActiveBalances state).map (·.1)).toFinset)
    -- The voter came online by the first time.
    {o t₁ : ℕ} (voterOnline : ComesOnlineAt x v o t₁) (voterStarted : t₁ ≤ first)
    -- It has a duty in the interval, and is up at a step where its clock reads the deadline.
    (duty : ∃ slot committeeIndex, begin ≤ slot ∧ slot < next ∧
      assignment.committee v slot = some committeeIndex ∧
      ∀ deadline, IsAttestationDeadline fork config genesisTimeMs slot deadline →
        ∃ i, (x.cfg i).clock v = some deadline ∧ (x.cfg i).nodes v ≠ none ∧
          v ∉ (x.cfg i).crashed) :
    ((v ∈ lk.st.state.supportersOf state ⟨root, .pending⟩ ∨
      lk.st.state.isAncestor ⟨lk.st.state.justifiedCheckpoint.root, .pending⟩
        ⟨root, .pending⟩ = .ok true) ∨
    HonestCollision x time) ∨
    -- Otherwise one honest validator's justified root misses its earlier finalized root.
    --
    -- The two stores then give accountable safety evidence relative to the anchor.
    HistoricalDirectSafetyEvidence x pre time := by
  obtain ⟨anchorNonzero, bounded⟩ := duty_prefix_bounds_direct x anchored sound slots anchorSlot
    inHorizon nonzero receiverKnown receiverClock rfl
  rcases finalized_prefix_or_accountable_direct x anchored (fun _ => rfl) parameters genesis pre
      anchorSlot anchorBoundary anchorNonzero anchorParent bounded early enough heldEnough with
    chain | evidence
  · exact .inl (mem_supportersOf_of_duty_epoch_core_direct pos delivery hclock hacts relays
      unforgeable noCut slots admitted fits prompt anchored anchorSlot anchorBoundary chain nonzero
      votes beginOk nextOk beginTimeOk endTimeOk fresh complete safe online started upBefore upAt
      acts restarts receiverKnown receiverClock restartsAt restartsBefore upToDate known rootFinal
      honest voterRestarts signerRestarts active voterOnline voterStarted duty)
  · exact .inr evidence

open Framework.RealStsMulticastMultisetLog Classical in
/-- An honest duty majority of an epoch keeps a later receiver's head above the root.

The receiver is read right after a tick at the epoch's end or later, up where votes are owed.

The majority counts voters up and honest from the first time to the reading, up at deadlines.

Otherwise two honest stores up to the receiver's reading collide on a block. -/
private theorem isAncestor_getHead_of_duty_epoch_core_direct
    {x : Exec (honestNode config checks sources anchorState anchorBlock assignment genesisTimeMs
      anchor)} {Δ ΔW ΔR : ℕ} (pos : 0 < Δ) (delivery : Delivery x 0 Δ ΔW)
    (hclock : ClockAtTime x.toObservedRun) (hacts : ActsWithinSkew 0 x.toObservedRun)
    (relays : RelaysWithin IsBlockOrEnvelope ΔR x) (unforgeable : UnforgeableOnRun x)
    (noCut : NoCrashDuring x.toObservedRun) (slots : 0 < config.SLOT_DURATION_MS)
    {first time : ℕ} (admitted : BlocksAdmitted x 0 (ΔR + Δ) time)
    (fits : DelayFits fork config genesisTimeMs (ΔR + Δ)) (prompt : Prompt x time)
    (anchored : getForkchoiceStore config anchorState anchorBlock = .ok anchor)
    (anchorSlot : anchorBlock.slot = anchorState.slot)
    (anchorBoundary : isStartSlotAtEpoch preset anchorBlock.slot = .ok true)
    -- Finalized-prefix compatibility is assumed.
    (chain : ∀ w i k li lk tk, i ≤ k → (x.cfg i).nodes w = some li →
      (x.cfg k).nodes w = some lk → (x.cfg k).clock w = some tk → tk ≤ time →
      lk.st.state.getCheckpointBlock lk.st.state.justifiedCheckpoint.root
        li.st.state.finalizedCheckpoint.epoch = .ok li.st.state.finalizedCheckpoint.root)
    -- Nonzero state roots of held blocks are assumed.
    (nonzero : HeldBlockStateRootsNonzero x time)
    -- The anchor parent is assumed absent.
    (anchorParent : AnchorParentAbsent x time)
    {root : Root} (safe : HonestHeadsCover x 0 ΔW root first time) (firstRoom : ΔW ≤ first)
    {block : BeaconBlock preset fork}
    -- Each up-to-date honest head read right after a tick at the time is above the block's parent.
    (parentSafe : ∀ u n l head, x.lbl n = .tick u → RestartsBefore x 0 ΔW n u →
      (x.cfg (n + 1)).nodes u = some l → (x.cfg (n + 1)).clock u = some time →
      UpToDate config checks sources time l.st.view l.st.state →
      l.st.state.getHead config = .ok head →
      l.st.state.isAncestor head ⟨block.parentRoot, .pending⟩ = .ok true)
    -- The receiver came online by the first time.
    {w : ValidatorIndex} {m t₀ : ℕ} (online : ComesOnlineAt x w m t₀) (started : t₀ ≤ first)
    -- The receiver is read right after a tick, after its restarts by the catch-up bound.
    {k : ℕ} (acts : x.lbl k = .tick w) (restarts : RestartsBefore x 0 ΔW k w)
    {lk : Local _ _ _} (receiverKnown : (x.cfg (k + 1)).nodes w = some lk)
    (receiverClock : (x.cfg (k + 1)).clock w = some time)
    -- It is restarted long enough before its ticks at slot starts up to its reading.
    (restartsAt : RestartsFromSlots x 0 ΔW w time)
    -- It is also restarted long enough before its ticks just before those slot starts.
    (restartsBefore : ∀ slot (start : UInt64),
      computeTimeAtSlotMs config genesisTimeMs slot = .ok start → start.toNat ≤ time →
      ∀ t, t + 1 = start.toNat → ∀ j, x.lbl j = .tick w → (x.cfg (j + 1)).clock w = some t →
      RestartsBefore x 0 ΔW j w)
    (upToDate : UpToDate config checks sources time lk.st.view lk.st.state)
    (known : lk.st.state.blocks[root]? = some block)
    {state : BeaconState preset fork} {nodes : List ForkChoiceNode} {head : ForkChoiceNode}
    -- The registry of the justified state must be within the limit.
    (stateOk : lk.st.state.checkpointState lk.st.state.justifiedCheckpoint = .ok state)
    (within : state.RegistryWithinLimit)
    (tree : lk.st.state.getFilteredNodeTree config = .ok nodes)
    (coverage : lk.st.state.isAncestor ⟨lk.st.state.justifiedCheckpoint.root, .pending⟩
        ⟨root, .pending⟩ = .ok true ∨
      (⟨root, .pending⟩ : ForkChoiceNode) ∈ nodes)
    (margin : ∃ (epoch : Epoch) (begin next : Slot) (beginTime endTime : UInt64),
      computeStartSlotAtEpoch preset epoch = .ok begin ∧
      addChecked begin preset.SLOTS_PER_EPOCH = .ok next ∧
      computeTimeAtSlotMs config genesisTimeMs begin = .ok beginTime ∧
      computeTimeAtSlotMs config genesisTimeMs next = .ok endTime ∧
      first ≤ beginTime.toNat ∧ endTime.toNat ≤ time ∧
      VotesInSlots x begin next ∧
      -- The receiver is up just before each slot start that follows a slot of the epoch.
      (∀ slot following (start : UInt64), begin ≤ slot → slot < next →
        addChecked slot 1 = .ok following →
        computeTimeAtSlotMs config genesisTimeMs following = .ok start →
        ∃ i t, (x.cfg i).clock w = some t ∧ t + 1 = start.toNat ∧ (x.cfg i).nodes w ≠ none ∧
          w ∉ (x.cfg i).crashed) ∧
      -- It is up at each of those slot starts too.
      (∀ slot following (start : UInt64), begin ≤ slot → slot < next →
        addChecked slot 1 = .ok following →
        computeTimeAtSlotMs config genesisTimeMs following = .ok start →
        ∃ i, (x.cfg i).clock w = some start.toNat ∧ (x.cfg i).nodes w ≠ none ∧
          w ∉ (x.cfg i).crashed) ∧
      -- The counted voters are up and honest from the first time to the receiver's reading.
      --
      -- They came online by the first time.
      --
      -- Each has a duty in the epoch and is up at a step where its clock reads the deadline.
      Models.stake (fun v => balanceAt state v.toNat)
          ((unslashedActiveBalances state).map (·.1)).toFinset +
          lk.st.state.boostScore config <
        2 * Models.stake (fun v => balanceAt state v.toNat)
          {v ∈ ((unslashedActiveBalances state).map (·.1)).toFinset |
            v ∈ UpHonest x (first - ΔW) time ∧
            ((∃ o t₁, ComesOnlineAt x v o t₁ ∧ t₁ ≤ first) ∧
            ∃ slot committeeIndex, begin ≤ slot ∧ slot < next ∧
              assignment.committee v slot = some committeeIndex ∧
              ∀ deadline, IsAttestationDeadline fork config genesisTimeMs slot deadline →
                ∃ i, (x.cfg i).clock v = some deadline ∧ (x.cfg i).nodes v ≠ none ∧
                  v ∉ (x.cfg i).crashed)})
    (headOk : lk.st.state.getHead config = .ok head) :
    lk.st.state.isAncestor head ⟨root, .pending⟩ = .ok true ∨ HonestCollision x time := by
  by_cases collision : HonestCollision x time
  · exact .inr collision
  left
  by_cases covered : lk.st.state.isAncestor
      ⟨lk.st.state.justifiedCheckpoint.root, .pending⟩ ⟨root, .pending⟩ = .ok true
  · obtain ⟨justified, held, _⟩ := Store.slot_le_of_isAncestor known covered
    exact Store.isAncestor_trans held known (Store.isAncestor_getHead headOk) covered
  have reached := (reachable_direct x
    (fun _ => Store.Reachable.anchor anchored) (k + 1) w lk receiverKnown).1
  have lower := reached.parentsBelow (UInt64.le_of_eq anchorSlot)
    (anchorParent w (k + 1) lk time receiverKnown receiverClock le_rfl)
  have rootFinal := (rootFinal_or_justified_covers_direct x anchored anchorSlot chain
    receiverKnown receiverClock le_rfl lower known tree coverage).resolve_left covered
  have parentAbove := parentSafe w k lk head acts restarts receiverKnown receiverClock upToDate
    headOk
  have parentRead := parentAbove
  unfold Store.isAncestor at parentRead
  simp only [bind_ok_iff] at parentRead
  obtain ⟨parent, parentOk, _⟩ := parentRead
  obtain ⟨epoch, begin, next, beginTime, endTime, beginOk, nextOk, beginTimeOk, endTimeOk,
    fresh, complete, votes, upBefore, upAt, majority⟩ := margin
  -- The receiver's tick is at the real time of its reading, which ends the counted voters' window.
  have clock₀ : (x.cfg k).clock w = some time :=
    ((x.step_at k).clock_eq (by rw [acts]; intro _; simp) (by rw [acts]; simp)).symm.trans
      receiverClock
  have tickTime := (tick_at_real_time x hclock hacts clock₀ acts).2
  -- The window starts by the epoch's first slot start, which is before its end.
  obtain ⟨beginTime', beginTimeOk', -, beginLe⟩ := exists_timeAtSlotMs_of_le (slot := begin)
    (UInt64.le_iff_toNat_le.mpr (by have := addChecked_ok_iff.mp nextOk; omega)) endTimeOk
  rw [beginTimeOk, Except.ok.injEq] at beginTimeOk'
  subst beginTime'
  have ordered : first ≤ time := by
    have := UInt64.le_iff_toNat_le.mp beginLe
    omega
  -- So each counted voter is not corrupted at the tick.
  have honestAt : ∀ v ∈ UpHonest x (first - ΔW) time, v ∉ (x.cfg k).adv := fun _ member =>
    UpHonest.not_adv member ((Nat.sub_le _ _).trans ordered) tickTime
  have supported : ∀ v ∈ ((unslashedActiveBalances state).map (·.1)).toFinset,
      v ∈ UpHonest x (first - ΔW) time →
      ((∃ o t₁, ComesOnlineAt x v o t₁ ∧ t₁ ≤ first) ∧
        ∃ slot committeeIndex, begin ≤ slot ∧ slot < next ∧
          assignment.committee v slot = some committeeIndex ∧
          ∀ deadline, IsAttestationDeadline fork config genesisTimeMs slot deadline →
            ∃ i, (x.cfg i).clock v = some deadline ∧ (x.cfg i).nodes v ≠ none ∧
              v ∉ (x.cfg i).crashed) →
      v ∈ lk.st.state.supportersOf state ⟨root, .pending⟩ := by
    intro v active honest ⟨⟨o, t₁, voterOnline, voterStarted⟩, duty⟩
    rcases mem_supportersOf_of_duty_epoch_core_direct pos delivery hclock hacts relays unforgeable
      noCut slots admitted fits prompt anchored anchorSlot anchorBoundary chain nonzero votes
      beginOk nextOk beginTimeOk endTimeOk fresh complete safe online started upBefore upAt acts
      restarts receiverKnown receiverClock restartsAt restartsBefore upToDate known
      (fun j lj tj le knownJ _ _ _ => Or.inl (rootFinal j le lj knownJ)) (honestAt v honest)
      -- The voter is in the moved count, so it restarted long before its votes and signings.
      (voterRestarts_of_upHonest x hclock hacts firstRoom honest)
      (signerRestarts_of_upHonest x hclock hacts firstRoom honest) active
      voterOnline voterStarted duty with support | found
    · exact support.resolve_right covered
    · exact False.elim (collision found)
  apply Store.isAncestor_getHead_of_duty_support (J := UpHonest x (first - ΔW) time)
    (fun v => (∃ o t₁, ComesOnlineAt x v o t₁ ∧ t₁ ≤ first) ∧
      ∃ slot committeeIndex, begin ≤ slot ∧ slot < next ∧
        assignment.committee v slot = some committeeIndex ∧
        ∀ deadline, IsAttestationDeadline fork config genesisTimeMs slot deadline →
          ∃ i, (x.cfg i).clock v = some deadline ∧ (x.cfg i).nodes v ≠ none ∧
            v ∉ (x.cfg i).crashed)
    within lower stateOk tree (coverage.resolve_left covered) known ?_
    (Store.block_ok_iff.mp parentOk) parentAbove supported (by convert majority) headOk
  -- A duty voter with stake supports the block, so its counted vote dates the block.
  intro _
  have forward := (forwardReachable_direct x
    (fun _ => Store.ForwardReachable.anchor anchored) (k + 1) w lk receiverKnown).1
  obtain ⟨current, currentOk, _, _⟩ := forward.slots_le_current slots (UInt64.le_of_eq anchorSlot)
  obtain ⟨v, member⟩ : Finset.Nonempty
      {v ∈ ((unslashedActiveBalances state).map (·.1)).toFinset | v ∈ UpHonest x (first - ΔW) time ∧
        ((∃ o t₁, ComesOnlineAt x v o t₁ ∧ t₁ ≤ first) ∧
        ∃ slot committeeIndex, begin ≤ slot ∧ slot < next ∧
          assignment.committee v slot = some committeeIndex ∧
          ∀ deadline, IsAttestationDeadline fork config genesisTimeMs slot deadline →
            ∃ i, (x.cfg i).clock v = some deadline ∧ (x.cfg i).nodes v ≠ none ∧
              v ∉ (x.cfg i).crashed)} := by
    rw [Finset.nonempty_iff_ne_empty]
    intro empty
    rw [empty] at majority
    simp [Models.stake] at majority
  obtain ⟨active, honest, duty⟩ := Finset.mem_filter.mp member
  exact ⟨current, currentOk, forward.votesHaveOrigins.slot_lt_of_voteCountsFor currentOk known
    (Store.voteCountsFor_of_mem_supportersOf (supported v active honest duty))⟩

open Framework.RealStsMulticastMultisetLog Classical in
/-- An honest duty majority of an epoch keeps a later receiver's head above the root.

Finalized-prefix compatibility is assumed only for checkpoints up to the horizon of honest epochs.

The majority counts voters up and honest from the first time to the reading, up at deadlines.

Otherwise two honest stores up to the receiver's reading collide on a block. -/
theorem isAncestor_getHead_of_duty_epoch_direct
    {x : Exec (honestNode config checks sources anchorState anchorBlock assignment genesisTimeMs
      anchor)} {Δ ΔW ΔR : ℕ} (pos : 0 < Δ) (delivery : Delivery x 0 Δ ΔW)
    (hclock : ClockAtTime x.toObservedRun) (hacts : ActsWithinSkew 0 x.toObservedRun)
    (relays : RelaysWithin IsBlockOrEnvelope ΔR x) (unforgeable : UnforgeableOnRun x)
    (noCut : NoCrashDuring x.toObservedRun) (slots : 0 < config.SLOT_DURATION_MS)
    {first time : ℕ} (admitted : BlocksAdmitted x 0 (ΔR + Δ) time)
    (fits : DelayFits fork config genesisTimeMs (ΔR + Δ)) (prompt : Prompt x time)
    (anchored : getForkchoiceStore config anchorState anchorBlock = .ok anchor)
    (sound : Invariant anchorState)
    (anchorSlot : anchorBlock.slot = anchorState.slot)
    (anchorBoundary : isStartSlotAtEpoch preset anchorBlock.slot = .ok true)
    {horizon : Epoch}
    -- Finalized-prefix compatibility is assumed for checkpoints up to the horizon.
    (chain : ∀ u w n k lu lw tu tw, (x.cfg n).nodes u = some lu → (x.cfg n).clock u = some tu →
      tu ≤ time → (x.cfg k).nodes w = some lw → (x.cfg k).clock w = some tw → tw ≤ time →
      ∀ checkpoint : Checkpoint,
      (checkpoint = lw.st.state.justifiedCheckpoint ∨
        checkpoint = lw.st.state.unrealizedJustifiedCheckpoint) →
      lu.st.state.finalizedCheckpoint.epoch ≤ checkpoint.epoch →
      checkpoint.epoch ≤ horizon →
      lw.st.state.getCheckpointBlock checkpoint.root lu.st.state.finalizedCheckpoint.epoch =
        .ok lu.st.state.finalizedCheckpoint.root)
    -- The current epochs of honest stores up to the time are at most the horizon.
    (inHorizon : HonestStoreEpochsBounded x horizon time)
    -- From Gloas, the anchor's registry must leave room for pending deposits.
    --
    -- The room covers the deposits of each epoch from the anchor's epoch to the horizon.
    (room : .glamsterdam ≤ fork → AnchorRegistryRoom preset anchorState horizon)
    -- Nonzero state roots of held blocks are assumed.
    (nonzero : HeldBlockStateRootsNonzero x time)
    -- The anchor parent is assumed absent.
    (anchorParent : AnchorParentAbsent x time)
    {root : Root} (safe : HonestHeadsCover x 0 ΔW root first time) (firstRoom : ΔW ≤ first)
    {block : BeaconBlock preset fork}
    -- Each up-to-date honest head read right after a tick at the time is above the block's parent.
    (parentSafe : ∀ u n l head, x.lbl n = .tick u → RestartsBefore x 0 ΔW n u →
      (x.cfg (n + 1)).nodes u = some l → (x.cfg (n + 1)).clock u = some time →
      UpToDate config checks sources time l.st.view l.st.state →
      l.st.state.getHead config = .ok head →
      l.st.state.isAncestor head ⟨block.parentRoot, .pending⟩ = .ok true)
    -- The receiver came online by the first time.
    {w : ValidatorIndex} {m t₀ : ℕ} (online : ComesOnlineAt x w m t₀) (started : t₀ ≤ first)
    -- The receiver is read right after a tick, after its restarts by the catch-up bound.
    {k : ℕ} (acts : x.lbl k = .tick w) (restarts : RestartsBefore x 0 ΔW k w)
    {lk : Local _ _ _} (receiverKnown : (x.cfg (k + 1)).nodes w = some lk)
    (receiverClock : (x.cfg (k + 1)).clock w = some time)
    -- It is restarted long enough before its ticks at slot starts up to its reading.
    (restartsAt : RestartsFromSlots x 0 ΔW w time)
    -- It is also restarted long enough before its ticks just before those slot starts.
    (restartsBefore : ∀ slot (start : UInt64),
      computeTimeAtSlotMs config genesisTimeMs slot = .ok start → start.toNat ≤ time →
      ∀ t, t + 1 = start.toNat → ∀ j, x.lbl j = .tick w → (x.cfg (j + 1)).clock w = some t →
      RestartsBefore x 0 ΔW j w)
    (upToDate : UpToDate config checks sources time lk.st.view lk.st.state)
    (known : lk.st.state.blocks[root]? = some block)
    {state : BeaconState preset fork} {nodes : List ForkChoiceNode} {head : ForkChoiceNode}
    (stateOk : lk.st.state.checkpointState lk.st.state.justifiedCheckpoint = .ok state)
    (tree : lk.st.state.getFilteredNodeTree config = .ok nodes)
    (coverage : lk.st.state.isAncestor ⟨lk.st.state.justifiedCheckpoint.root, .pending⟩
        ⟨root, .pending⟩ = .ok true ∨
      (⟨root, .pending⟩ : ForkChoiceNode) ∈ nodes)
    (margin : ∃ (epoch : Epoch) (begin next : Slot) (beginTime endTime : UInt64),
      computeStartSlotAtEpoch preset epoch = .ok begin ∧
      addChecked begin preset.SLOTS_PER_EPOCH = .ok next ∧
      computeTimeAtSlotMs config genesisTimeMs begin = .ok beginTime ∧
      computeTimeAtSlotMs config genesisTimeMs next = .ok endTime ∧
      first ≤ beginTime.toNat ∧ endTime.toNat ≤ time ∧
      VotesInSlots x begin next ∧
      -- The receiver is up just before each slot start that follows a slot of the epoch.
      (∀ slot following (start : UInt64), begin ≤ slot → slot < next →
        addChecked slot 1 = .ok following →
        computeTimeAtSlotMs config genesisTimeMs following = .ok start →
        ∃ i t, (x.cfg i).clock w = some t ∧ t + 1 = start.toNat ∧ (x.cfg i).nodes w ≠ none ∧
          w ∉ (x.cfg i).crashed) ∧
      -- It is up at each of those slot starts too.
      (∀ slot following (start : UInt64), begin ≤ slot → slot < next →
        addChecked slot 1 = .ok following →
        computeTimeAtSlotMs config genesisTimeMs following = .ok start →
        ∃ i, (x.cfg i).clock w = some start.toNat ∧ (x.cfg i).nodes w ≠ none ∧
          w ∉ (x.cfg i).crashed) ∧
      -- The counted voters are up and honest from the first time to the receiver's reading.
      --
      -- They came online by the first time.
      --
      -- Each has a duty in the epoch and is up at a step where its clock reads the deadline.
      Models.stake (fun v => balanceAt state v.toNat)
          ((unslashedActiveBalances state).map (·.1)).toFinset +
          lk.st.state.boostScore config <
        2 * Models.stake (fun v => balanceAt state v.toNat)
          {v ∈ ((unslashedActiveBalances state).map (·.1)).toFinset |
            v ∈ UpHonest x (first - ΔW) time ∧
            ((∃ o t₁, ComesOnlineAt x v o t₁ ∧ t₁ ≤ first) ∧
            ∃ slot committeeIndex, begin ≤ slot ∧ slot < next ∧
              assignment.committee v slot = some committeeIndex ∧
              ∀ deadline, IsAttestationDeadline fork config genesisTimeMs slot deadline →
                ∃ i, (x.cfg i).clock v = some deadline ∧ (x.cfg i).nodes v ≠ none ∧
                  v ∉ (x.cfg i).crashed)})
    (headOk : lk.st.state.getHead config = .ok head) :
    lk.st.state.isAncestor head ⟨root, .pending⟩ = .ok true ∨ HonestCollision x time :=
  isAncestor_getHead_of_duty_epoch_core_direct pos delivery hclock hacts relays unforgeable noCut
    slots admitted fits prompt anchored anchorSlot anchorBoundary
    (finalized_prefix_of_chain_direct x anchored sound slots anchorSlot chain inHorizon) nonzero
    anchorParent safe firstRoom parentSafe online started acts restarts receiverKnown receiverClock
    restartsAt restartsBefore upToDate known stateOk
    (justified_registry_within_limit_direct x anchored sound slots anchorSlot inHorizon room
      receiverKnown receiverClock le_rfl stateOk)
    tree coverage margin headOk

open Framework.RealStsMulticastMultisetLog Classical in
/-- An honest duty majority of an epoch keeps a later receiver's head above the root.

Otherwise two honest stores up to the receiver's reading collide on a block.

Otherwise again an honest validator's justified and finalized roots disagree, with evidence.

The evidence is relative to the anchor. -/
theorem isAncestor_getHead_of_duty_epoch_or_accountable_direct
    {x : Exec (honestNode config checks sources anchorState anchorBlock assignment genesisTimeMs
      anchor)} {Δ ΔW ΔR : ℕ} (pos : 0 < Δ) (delivery : Delivery x 0 Δ ΔW)
    (hclock : ClockAtTime x.toObservedRun) (hacts : ActsWithinSkew 0 x.toObservedRun)
    (relays : RelaysWithin IsBlockOrEnvelope ΔR x) (unforgeable : UnforgeableOnRun x)
    (noCut : NoCrashDuring x.toObservedRun) (slots : 0 < config.SLOT_DURATION_MS)
    {first time : ℕ} (admitted : BlocksAdmitted x 0 (ΔR + Δ) time)
    (fits : DelayFits fork config genesisTimeMs (ΔR + Δ)) (prompt : Prompt x time)
    (anchored : getForkchoiceStore config anchorState anchorBlock = .ok anchor)
    (sound : Invariant anchorState)
    (anchorSlot : anchorBlock.slot = anchorState.slot)
    (anchorBoundary : isStartSlotAtEpoch preset anchorBlock.slot = .ok true)
    {horizon : Epoch}
    (parameters : DirectSafety.Parameters preset)
    {g : ForkedBeaconState preset} (genesis : Genesis config checks g)
    (pre : Run config checks g ⟨fork, anchorState⟩)
    (early : HeldStatesBeforeUpgrade x time)
    (enough : HeldRunStakeFloor x pre horizon time)
    (heldEnough : HeldTerminalStakeFloor x horizon time)
    -- The current epochs of honest stores up to the time are at most the horizon.
    (inHorizon : HonestStoreEpochsBounded x horizon time)
    -- From Gloas, the anchor's registry must leave room for pending deposits.
    --
    -- The room covers the deposits of each epoch from the anchor's epoch to the horizon.
    (room : .glamsterdam ≤ fork → AnchorRegistryRoom preset anchorState horizon)
    -- Nonzero state roots of held blocks are assumed.
    (nonzero : HeldBlockStateRootsNonzero x time)
    -- The anchor parent is assumed absent.
    (anchorParent : AnchorParentAbsent x time)
    {root : Root} (safe : HonestHeadsCover x 0 ΔW root first time) (firstRoom : ΔW ≤ first)
    {block : BeaconBlock preset fork}
    -- Each up-to-date honest head read right after a tick at the time is above the block's parent.
    (parentSafe : ∀ u n l head, x.lbl n = .tick u → RestartsBefore x 0 ΔW n u →
      (x.cfg (n + 1)).nodes u = some l → (x.cfg (n + 1)).clock u = some time →
      UpToDate config checks sources time l.st.view l.st.state →
      l.st.state.getHead config = .ok head →
      l.st.state.isAncestor head ⟨block.parentRoot, .pending⟩ = .ok true)
    -- The receiver came online by the first time.
    {w : ValidatorIndex} {m t₀ : ℕ} (online : ComesOnlineAt x w m t₀) (started : t₀ ≤ first)
    -- The receiver is read right after a tick, after its restarts by the catch-up bound.
    {k : ℕ} (acts : x.lbl k = .tick w) (restarts : RestartsBefore x 0 ΔW k w)
    {lk : Local _ _ _} (receiverKnown : (x.cfg (k + 1)).nodes w = some lk)
    (receiverClock : (x.cfg (k + 1)).clock w = some time)
    -- It is restarted long enough before its ticks at slot starts up to its reading.
    (restartsAt : RestartsFromSlots x 0 ΔW w time)
    -- It is also restarted long enough before its ticks just before those slot starts.
    (restartsBefore : ∀ slot (start : UInt64),
      computeTimeAtSlotMs config genesisTimeMs slot = .ok start → start.toNat ≤ time →
      ∀ t, t + 1 = start.toNat → ∀ j, x.lbl j = .tick w → (x.cfg (j + 1)).clock w = some t →
      RestartsBefore x 0 ΔW j w)
    (upToDate : UpToDate config checks sources time lk.st.view lk.st.state)
    (known : lk.st.state.blocks[root]? = some block)
    {state : BeaconState preset fork} {nodes : List ForkChoiceNode} {head : ForkChoiceNode}
    (stateOk : lk.st.state.checkpointState lk.st.state.justifiedCheckpoint = .ok state)
    (tree : lk.st.state.getFilteredNodeTree config = .ok nodes)
    (coverage : lk.st.state.isAncestor ⟨lk.st.state.justifiedCheckpoint.root, .pending⟩
        ⟨root, .pending⟩ = .ok true ∨
      (⟨root, .pending⟩ : ForkChoiceNode) ∈ nodes)
    (margin : ∃ (epoch : Epoch) (begin next : Slot) (beginTime endTime : UInt64),
      computeStartSlotAtEpoch preset epoch = .ok begin ∧
      addChecked begin preset.SLOTS_PER_EPOCH = .ok next ∧
      computeTimeAtSlotMs config genesisTimeMs begin = .ok beginTime ∧
      computeTimeAtSlotMs config genesisTimeMs next = .ok endTime ∧
      first ≤ beginTime.toNat ∧ endTime.toNat ≤ time ∧
      VotesInSlots x begin next ∧
      -- The receiver is up just before each slot start that follows a slot of the epoch.
      (∀ slot following (start : UInt64), begin ≤ slot → slot < next →
        addChecked slot 1 = .ok following →
        computeTimeAtSlotMs config genesisTimeMs following = .ok start →
        ∃ i t, (x.cfg i).clock w = some t ∧ t + 1 = start.toNat ∧ (x.cfg i).nodes w ≠ none ∧
          w ∉ (x.cfg i).crashed) ∧
      -- It is up at each of those slot starts too.
      (∀ slot following (start : UInt64), begin ≤ slot → slot < next →
        addChecked slot 1 = .ok following →
        computeTimeAtSlotMs config genesisTimeMs following = .ok start →
        ∃ i, (x.cfg i).clock w = some start.toNat ∧ (x.cfg i).nodes w ≠ none ∧
          w ∉ (x.cfg i).crashed) ∧
      -- The counted voters are up and honest from the first time to the receiver's reading.
      --
      -- They came online by the first time.
      --
      -- Each has a duty in the epoch and is up at a step where its clock reads the deadline.
      Models.stake (fun v => balanceAt state v.toNat)
          ((unslashedActiveBalances state).map (·.1)).toFinset +
          lk.st.state.boostScore config <
        2 * Models.stake (fun v => balanceAt state v.toNat)
          {v ∈ ((unslashedActiveBalances state).map (·.1)).toFinset |
            v ∈ UpHonest x (first - ΔW) time ∧
            ((∃ o t₁, ComesOnlineAt x v o t₁ ∧ t₁ ≤ first) ∧
            ∃ slot committeeIndex, begin ≤ slot ∧ slot < next ∧
              assignment.committee v slot = some committeeIndex ∧
              ∀ deadline, IsAttestationDeadline fork config genesisTimeMs slot deadline →
                ∃ i, (x.cfg i).clock v = some deadline ∧ (x.cfg i).nodes v ≠ none ∧
                  v ∉ (x.cfg i).crashed)})
    (headOk : lk.st.state.getHead config = .ok head) :
    (lk.st.state.isAncestor head ⟨root, .pending⟩ = .ok true ∨ HonestCollision x time) ∨
    -- Otherwise one honest validator's justified root misses its earlier finalized root.
    --
    -- The two stores then give accountable safety evidence relative to the anchor.
    HistoricalDirectSafetyEvidence x pre time := by
  obtain ⟨anchorNonzero, bounded⟩ := duty_prefix_bounds_direct x anchored sound slots anchorSlot
    inHorizon nonzero receiverKnown receiverClock rfl
  rcases finalized_prefix_or_accountable_direct x anchored (fun _ => rfl) parameters genesis pre
      anchorSlot anchorBoundary anchorNonzero anchorParent bounded early enough heldEnough with
    chain | evidence
  · exact .inl (isAncestor_getHead_of_duty_epoch_core_direct pos delivery hclock hacts relays
      unforgeable noCut slots admitted fits prompt anchored anchorSlot anchorBoundary chain nonzero
      anchorParent safe firstRoom parentSafe online started acts restarts receiverKnown
      receiverClock
      restartsAt restartsBefore upToDate known stateOk
      (justified_registry_within_limit_direct x anchored sound slots anchorSlot inHorizon room
        receiverKnown receiverClock le_rfl stateOk)
      tree coverage margin headOk)
  · exact .inr evidence

end EthLib.Consensus.Models.Network.Direct
