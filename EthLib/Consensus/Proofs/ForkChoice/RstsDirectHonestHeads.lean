module

public import EthLib.Consensus.Proofs.ForkChoice.RstsDirectPins
public import EthLib.Consensus.Proofs.ForkChoice.RstsDirectBlockDelivery
public import EthLib.Consensus.Proofs.ForkChoice.RstsDirectVoteDelivery
public import EthLib.Consensus.Proofs.ForkChoice.RstsDirectHistoricalReads
public import EthLib.Consensus.Proofs.ForkChoice.RstsDirectDutyVotes
import all EthLib.Consensus.Proofs.ForkChoice.RstsDirectHistoricalReads
import all EthLib.Consensus.Proofs.ForkChoice.RstsDirectDutyVotes
import all EthLib.Consensus.Proofs.ForkChoice.RstsDirectHistorical
import all EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.HonestHeads

/-!
# Proofs: an honest vote recorded by a receiver prompt at the next slot, on rsts runs

A duty vote reaches a receiver up to date at the next slot start, which records it.

So up-to-date honest stores, up at the slot starts after their justified epoch's slots, have heads.

The receiver is read right after its ticks, restarted long enough before each of them.

The ticks at a slot start are the receiver's prompt readings.
-/

@[expose] public section

namespace EthLib.Consensus.Models.Network.Direct

open Base Uint64 Models Serialization.Ssz

variable {preset : Preset} {fork : Fork}

variable {config : Config} {checks : SignatureChecks} {sources : BlockSources preset fork}
  {anchorState : BeaconState preset fork} {anchorBlock : BeaconBlock preset fork}
  {assignment : Assignment preset} {genesisTimeMs : UInt64} {anchor : Store preset fork}

/-! ## The record of an honest vote at a later receiver -/

open Framework.RealStsMulticastMultisetLog in
/-- The receiver's tick at the next slot start, with its record before that tick.

When the receiver's own clock reads the next slot start, it is the receiver's own tick.

Otherwise it is the prompt tick at the next slot start, no later than the receiver's tick. -/
private theorem arrival_of_record_before_direct
    (x : Exec (honestNode config checks sources anchorState anchorBlock assignment genesisTimeMs
      anchor)) {ΔW : ℕ} {w : ValidatorIndex} {following time : ℕ}
    -- The receiver, read right after its tick `k`, its store up to date with its record before it.
    {k : ℕ} (acts : x.lbl k = .tick w) (restarts : RestartsBefore x 0 ΔW k w)
    {lk₀ lk : Local _ _ _} (receiverBefore : (x.cfg k).nodes w = some lk₀)
    (receiverKnown : (x.cfg (k + 1)).nodes w = some lk)
    (receiverClock : (x.cfg (k + 1)).clock w = some time)
    (upToDate : UpToDate config checks sources time lk₀.st.view lk.st.state)
    -- The prompt tick at the next slot start, as `Prompt` gives it.
    {boundary : ℕ} {lb : Local _ _ _} (boundaryActs : x.lbl boundary = .tick w)
    (boundaryRestarts : RestartsBefore x 0 ΔW boundary w)
    (boundaryKnown : (x.cfg (boundary + 1)).nodes w = some lb)
    (boundaryClock : (x.cfg (boundary + 1)).clock w = some following)
    (boundaryUp : UpToDate config checks sources following lb.st.view lb.st.state)
    (boundaryBefore : following ≠ time → boundary ≤ k) :
    ∃ arrival la₀ la, x.lbl arrival = .tick w ∧ RestartsBefore x 0 ΔW arrival w ∧
      (x.cfg arrival).nodes w = some la₀ ∧ (x.cfg (arrival + 1)).nodes w = some la ∧
      (x.cfg (arrival + 1)).clock w = some following ∧
      UpToDate config checks sources following la₀.st.view la.st.state ∧ arrival ≤ k := by
  by_cases same : following = time
  · subst same
    exact ⟨k, lk₀, lk, acts, restarts, receiverBefore, receiverKnown, receiverClock, upToDate,
      le_rfl⟩
  · obtain ⟨lb₀, boundaryBeforeKnown⟩ := known_before_tick_direct x boundaryActs
    exact ⟨boundary, lb₀, lb, boundaryActs, boundaryRestarts, boundaryBeforeKnown, boundaryKnown,
      boundaryClock,
      store_upToDate_with_record_before_of_after_direct x boundaryBeforeKnown boundaryKnown
        boundaryUp,
      boundaryBefore same⟩

open Framework.RealStsMulticastMultisetLog in
/-- An honest vote whose head supports a root is recorded by an up-to-date receiver.

Otherwise its justified checkpoint descends from the root, or bounded honest stores collide.

The receiver is read right after a tick in the next slot or later, and is up at the next slot start.

The receiver's store right after its tick is up to date with its record before it.

It is restarted long enough before its ticks at slot starts after `since`, up to the next one. -/
theorem latest_rank_of_voteAt_direct
    {x : Exec (honestNode config checks sources anchorState anchorBlock assignment genesisTimeMs
      anchor)} {Δ ΔW ΔR : ℕ} (pos : 0 < Δ) (delivery : Delivery x 0 Δ ΔW)
    (hclock : ClockAtTime x.toObservedRun) (hacts : ActsWithinSkew 0 x.toObservedRun)
    (relays : RelaysWithin IsBlockOrEnvelope ΔR x) (unforgeable : UnforgeableOnRun x)
    (noCut : NoCrashDuring x.toObservedRun) (slots : 0 < config.SLOT_DURATION_MS)
    {time : ℕ} (admitted : BlocksAdmitted x 0 (ΔR + Δ) time)
    (fits : DelayFits fork config genesisTimeMs (ΔR + Δ)) (prompt : Prompt x time)
    (anchored : getForkchoiceStore config anchorState anchorBlock = .ok anchor)
    (anchorSlot : anchorBlock.slot = anchorState.slot)
    (anchorBoundary : isStartSlotAtEpoch preset anchorBlock.slot = .ok true)
    (chain : ∀ w i k li lk tk, i ≤ k → (x.cfg i).nodes w = some li →
      (x.cfg k).nodes w = some lk → (x.cfg k).clock w = some tk → tk ≤ time →
      lk.st.state.getCheckpointBlock lk.st.state.justifiedCheckpoint.root
        li.st.state.finalizedCheckpoint.epoch = .ok li.st.state.finalizedCheckpoint.root)
    (nonzero : HeldBlockStateRootsNonzero x time)
    {v w : ValidatorIndex} {slot followingSlot : Slot} {committee : CommitteeIndex}
    {deadline n : ℕ} {l : Local _ _ _}
    {attestation : Attestation preset fork} {indexed : IndexedAttestation preset fork}
    (vote : VoteAt x v slot committee deadline n l attestation indexed)
    (committees : ∀ withTarget targetState,
      l.st.state.storeTargetCheckpointState config checks attestation.data.target =
        .ok withTarget →
      withTarget.checkpointState attestation.data.target = .ok targetState →
      checkAttestationCommittees targetState attestation = .ok ())
    {slotTime followingTime : UInt64}
    (nextSlotOk : addChecked slot 1 = .ok followingSlot)
    (slotTimeOk : computeTimeAtSlotMs config genesisTimeMs slot = .ok slotTime)
    (followingTimeOk : computeTimeAtSlotMs config genesisTimeMs followingSlot = .ok followingTime)
    (deadlineOk : IsAttestationDeadline fork config genesisTimeMs slot deadline)
    -- The receiver came online by the deadline, and is up at the next slot start.
    {m t₀ : ℕ} (online : ComesOnlineAt x w m t₀) (started : t₀ ≤ deadline)
    (upAt : ∃ i, (x.cfg i).clock w = some followingTime.toNat ∧ (x.cfg i).nodes w ≠ none ∧
      w ∉ (x.cfg i).crashed)
    -- The receiver is read right after a tick at or after the next slot start.
    {k : ℕ} (acts : x.lbl k = .tick w) (restarts : RestartsBefore x 0 ΔW k w)
    {lk₀ lk : Local _ _ _} (receiverBefore : (x.cfg k).nodes w = some lk₀)
    (receiverKnown : (x.cfg (k + 1)).nodes w = some lk)
    (receiverClock : (x.cfg (k + 1)).clock w = some time)
    (boundaryLe : followingTime.toNat ≤ time)
    -- It is restarted long enough before its ticks at slot starts after `since`, up to the next.
    --
    -- The next slot start is after `since`.
    {since : ℕ} (restartsAt : RestartsFromSlots x 0 ΔW w since followingTime.toNat)
    (sinceLt : since < followingTime.toNat)
    -- Its store right after the tick is up to date with its record right before it.
    (upToDate : UpToDate config checks sources time lk₀.st.view lk.st.state)
    -- The voter is not corrupted at the receiver's tick, so at no earlier step.
    (honest : v ∉ (x.cfg k).adv)
    {root : Root} {rootBlock : BeaconBlock preset fork}
    (known : lk.st.state.blocks[root]? = some rootBlock)
    (supports : ∀ head, l.st.state.getHead config = .ok head →
      l.st.state.isAncestor head ⟨root, .pending⟩ = .ok true)
    -- The root must fit each finalized checkpoint that the receiver holds from the deadline on.
    (rootFinal : ∀ k' lk' tk', k' ≤ k + 1 → (x.cfg k').nodes w = some lk' →
      (x.cfg k').clock w = some tk' → deadline ≤ tk' →
      UpToDate config checks sources tk' lk'.st.view lk'.st.state →
      ((∃ boundary,
        computeStartSlotAtEpoch preset lk'.st.state.finalizedCheckpoint.epoch = .ok boundary ∧
          boundary ≤ rootBlock.slot ∧
        lk.st.state.getCheckpointBlock root lk'.st.state.finalizedCheckpoint.epoch =
          .ok lk'.st.state.finalizedCheckpoint.root) ∨
        -- Otherwise the voter's head must fit it in the voter's store.
        ∀ head, l.st.state.getHead config = .ok head →
          l.st.state.getCheckpointBlock head.root lk'.st.state.finalizedCheckpoint.epoch =
            .ok lk'.st.state.finalizedCheckpoint.root) ∨
      lk.st.state.isAncestor ⟨lk'.st.state.finalizedCheckpoint.root, .pending⟩
        ⟨root, .pending⟩ = .ok true) :
    -- The receiver then holds a latest vote that ranks at least as high as the vote.
    ((∃ message, lk.st.state.latestMessages[v]? = some message ∧
      (LatestMessage.ofAttestation attestation).rank ≤ message.rank) ∨
      lk.st.state.isAncestor ⟨lk.st.state.justifiedCheckpoint.root, .pending⟩
        ⟨root, .pending⟩ = .ok true ∧
      ∃ k' lk' tk', k' ≤ k + 1 ∧ (x.cfg k').nodes w = some lk' ∧
        (x.cfg k').clock w = some tk' ∧ deadline ≤ tk' ∧
        UpToDate config checks sources tk' lk'.st.view lk'.st.state ∧
        ¬ ((∃ boundary,
          computeStartSlotAtEpoch preset lk'.st.state.finalizedCheckpoint.epoch =
            .ok boundary ∧ boundary ≤ rootBlock.slot ∧
          lk.st.state.getCheckpointBlock root lk'.st.state.finalizedCheckpoint.epoch =
            .ok lk'.st.state.finalizedCheckpoint.root) ∨
          ∀ head, l.st.state.getHead config = .ok head →
            l.st.state.getCheckpointBlock head.root lk'.st.state.finalizedCheckpoint.epoch =
              .ok lk'.st.state.finalizedCheckpoint.root)) ∨
    HonestCollision x time := by
  rcases blocksAgree_or_collision_direct x time with agree | collision
  swap
  · exact .inr collision
  have forward := forwardReachable_direct x (fun _ => Store.ForwardReachable.anchor anchored)
  obtain ⟨due, dueOk⟩ := fits.1
  have dueLt := fits.due_lt_slot nextSlotOk slotTimeOk followingTimeOk dueOk
  have beforeBoundary := fits.before_boundary nextSlotOk slotTimeOk followingTimeOk deadlineOk
  have deadlineLe : deadline ≤ time := by omega
  obtain ⟨dataSlot, -, head, headBlock, headOk, headKnown, dataRoot, notFuture⟩ :=
    vote.data_head_direct anchored (UInt64.le_of_eq anchorSlot) deadlineOk dueOk dueLt
  have supports := supports head headOk
  -- The voter holds the root as the receiver does, or two honest stores collide.
  have sourceKnown : l.st.state.blocks[root]? = some rootBlock := by
    have test := supports
    unfold Store.isAncestor at test
    simp only [bind_ok_iff] at test
    obtain ⟨block, held, _⟩ := test
    have held := Store.block_ok_iff.mp held
    have eq := agree v w n (k + 1) l lk deadline time vote.known vote.atTime deadlineLe
      receiverKnown receiverClock le_rfl root block rootBlock held known
    exact eq ▸ held
  have genesis := genesisTimeMs_eq_of_honest_direct x vote.known vote.genesis w
  -- The receiver is prompt right after a tick at the next slot start.
  have startedBefore : t₀ ≤ followingTime.toNat := by omega
  obtain ⟨boundary, lb, boundaryActs, boundaryKnown, boundaryClock, boundaryUp⟩ :=
    ((Prompt.of_le_direct prompt boundaryLe) w followingSlot followingTime followingTimeOk m t₀
      online startedBefore (Nat.le_refl _)) upAt
  -- The vote's tick and a later tick are read at their real times, a delay apart.
  have deliveredBy {j : ℕ} {tj : ℕ} (actsJ : x.lbl j = .tick w)
      (clockJ : (x.cfg (j + 1)).clock w = some tj) (lateJ : deadline + (ΔR + Δ) ≤ tj) :
      max (x.stamp (n + 1)) 0 + (ΔR + Δ) ≤ x.stamp (j + 1) := by
    have clockJ₀ : (x.cfg j).clock w = some tj :=
      ((x.step_at j).clock_eq (by rw [actsJ]; intro _; simp) (by rw [actsJ]; simp)).symm.trans
        clockJ
    have bound := deadline_le_of_clocks x hclock hacts vote.atTime vote.tick clockJ₀
      (GST := 0) (Δ := ΔR + Δ) (by simpa using lateJ)
    push_cast at bound
    exact bound
  -- The vote arrives at the next slot start, or at the receiver's own tick at that time.
  obtain ⟨arrival, la₀, la, arrivalActs, arrivalRestarts, arrivalBefore, arrivalKnown,
      arrivalClock, arrivalUp, arrivalLe⟩ :=
    arrival_of_record_before_direct x (following := followingTime.toNat) acts restarts
      receiverBefore receiverKnown receiverClock upToDate boundaryActs
      (restartsAt followingSlot followingTime followingTimeOk sinceLt le_rfl boundary boundaryActs
        boundaryClock) boundaryKnown boundaryClock boundaryUp
      (fun same => by
        by_contra h
        have := own_clock_mono x receiverClock boundaryClock (by omega)
        omega)
  -- A reading at the arrival's tick or right after it holds the arrival's store, up to date.
  obtain ⟨reading, lr, -, readingLe, readingKnown, readingClock, readingUp, readingStore, -⟩ :=
    reading_of_record_before_direct x arrivalActs arrivalBefore arrivalKnown arrivalClock arrivalUp
  -- The voter's head block is delivered by that tick too.
  rcases blocks_or_justified_covers_direct x pos delivery hclock hacts relays admitted anchored
      anchorSlot anchorBoundary chain vote.known arrivalActs arrivalRestarts arrivalBefore
      arrivalKnown arrivalClock arrivalLe acts
      restarts receiverKnown receiverClock le_rfl (deliveredBy arrivalActs arrivalClock (by omega))
      arrivalUp headKnown sourceKnown known supports
      (by
        rw [← readingStore]
        exact (rootFinal reading lr followingTime.toNat (by omega) readingKnown readingClock
          (by omega) readingUp).imp_left (Or.imp_right (· head headOk))) with delivered | collision
  swap
  · exact .inr collision
  rcases delivered with admittedHead | ⟨covered, unfit⟩
  swap
  · exact .inl (.inr ⟨covered, reading, lr, followingTime.toNat, by omega, readingKnown,
      readingClock, by omega, readingUp, fun fits => unfit (by
        rw [← readingStore]
        exact fits.imp_right (· head headOk))⟩)
  have currentOk : la.st.state.getCurrentSlot config = .ok followingSlot := by
    rw [← readingStore]
    exact getCurrentSlot_of_slot_start_direct x slots readingKnown readingClock
      (genesis reading lr readingKnown) followingTimeOk rfl readingUp
  have votedKnown : la.st.state.blocks[attestation.data.beaconBlockRoot]? = some headBlock :=
    dataRoot ▸ admittedHead
  -- The receiver reads the vote's target as the voter does.
  have targetRead := vote.data_target_direct anchored anchorSlot anchorBoundary
    (nonzero v n l deadline vote.known vote.atTime deadlineLe)
  obtain ⟨targetBoundary, targetBlock, targetBoundaryOk, targetKnown, targetLe, _⟩ :=
    Store.isAncestor_of_getCheckpointBlock targetRead
  have targetAbove := (forward n v l vote.known).1.reachable.anchorSlot_le
    (UInt64.le_of_eq anchorSlot) targetKnown
  have arrivalBound : followingTime.toNat ≤ time := boundaryLe
  have receiverRead := Store.getCheckpointBlock_of_same_blocks
    (forward (arrival + 1) w la arrivalKnown).1.reachable
    (agree v w n (arrival + 1) l la deadline followingTime.toNat vote.known vote.atTime
      deadlineLe arrivalKnown arrivalClock arrivalBound)
    targetBoundaryOk (UInt64.le_trans targetAbove targetLe) ⟨headBlock, votedKnown⟩ targetRead
  -- No honest store counts an honest validator as an equivocator.
  have honestAfter : v ∉ (x.cfg (k + 1)).adv := by
    have kept : (x.cfg (k + 1)).adv = (x.cfg k).adv :=
      (x.step_at k).adv_eq (by rw [acts]; intro _; simp)
    rwa [kept]
  have anchorEmpty := Store.getForkchoiceStore_equivocatingIndices anchored
  have counted : v ∉ la.st.state.equivocatingIndices := fun member =>
    honestAfter (x.adv_mono (Nat.succ_le_succ arrivalLe) (equivocatingIndices_honest_direct x
      unforgeable noCut slots (fun _ => by simp [anchorEmpty]) (arrival + 1) arrivalKnown v
      member))
  rcases vote.recorded_at_next_slot_direct (last := time) pos delivery hclock hacts relays
      (fun _ => UInt64.le_of_eq anchorSlot) anchored committees dataSlot nextSlotOk arrivalActs
      arrivalRestarts arrivalBefore arrivalKnown arrivalClock currentOk
      (deliveredBy arrivalActs arrivalClock (by omega)) arrivalUp counted arrivalLe acts
      restarts receiverKnown arrivalBound votedKnown notFuture receiverRead with
    ⟨latest, latestOk, rank⟩ | collision
  swap
  · exact .inr collision
  exact .inl (.inl ⟨latest, latestOk, rank⟩)


/-! ## The heads of up-to-date honest stores -/

open Framework.RealStsMulticastMultisetLog in
/-- An up-to-date honest store holds the state of its justified checkpoint.

Otherwise bounded honest stores collide, or a store's finalized checkpoints give evidence.

The store is read right after its own tick, where it meets the receiver condition since `since`.

It is up at the slot starts after the slots of its justified epoch, up to its reading. -/
private theorem justifiedState_or_evidence_direct
    {x : Exec (honestNode config checks sources anchorState anchorBlock assignment genesisTimeMs
      anchor)} {Δ ΔW ΔR : ℕ} (pos : 0 < Δ) (delivery : Delivery x 0 Δ ΔW)
    (hclock : ClockAtTime x.toObservedRun) (hacts : ActsWithinSkew 0 x.toObservedRun)
    (relays : RelaysWithin IsBlockOrEnvelope ΔR x) (unforgeable : UnforgeableOnRun x)
    (noCut : NoCrashDuring x.toObservedRun) (slots : 0 < config.SLOT_DURATION_MS)
    {last : ℕ} (admitted : BlocksAdmitted x 0 (ΔR + Δ) last)
    (fits : DelayFits fork config genesisTimeMs (ΔR + Δ)) (prompt : Prompt x last)
    (votes : ValidatedDutyVotes x last)
    (anchored : getForkchoiceStore config anchorState anchorBlock = .ok anchor)
    (anchorSlot : anchorBlock.slot = anchorState.slot)
    (anchorBoundary : isStartSlotAtEpoch preset anchorBlock.slot = .ok true)
    {anchorTime : UInt64}
    (_anchorTimeOk : computeTimeAtSlotMs config genesisTimeMs anchorBlock.slot = .ok anchorTime)
    {since signLo : ℕ} (_signLoAnchor : signLo ≤ anchorTime.toNat) (_signLoSince : signLo ≤ since)
    (_signRoom : ΔW ≤ signLo)
    (signed : JustifiedHonestlySigned x anchor.justifiedCheckpoint.epoch (signLo - ΔW) since 0
      last)
    (roots : HeldBlockStateRootsNonzero x last) (absent : AnchorParentAbsent x last)
    {horizon : Epoch} (bounded : HonestStoreEpochsBounded x horizon last)
    (parameters : DirectSafety.Parameters preset) {g : ForkedBeaconState preset}
    (genesis : Genesis config checks g) (pre : Run config checks g ⟨fork, anchorState⟩)
    (heldEarly : HeldStatesBeforeUpgrade x last)
    (enough : HeldRunStakeFloor x pre horizon last)
    (terminal : HeldTerminalStakeFloor x horizon last) :
    (∀ w k l t, x.lbl k = .tick w →
      (x.cfg (k + 1)).nodes w = some l → (x.cfg (k + 1)).clock w = some t →
      ReceiverCondition x 0 ΔW w since k t → UpAfterJustifiedSlots x w l.st.state t →
      RestartsAfterJustifiedSlots x 0 ΔW w l.st.state t → t ≤ last →
      UpToDate config checks sources t l.st.view l.st.state →
      ∃ state, l.st.state.checkpointState l.st.state.justifiedCheckpoint = .ok state) ∨
    HonestCollision x last ∨
    HistoricalDirectSafetyEvidence x pre last := by
  classical
  -- With no honest store in time, every store claim is vacuous.
  by_cases some : ∃ u n lu tu, (x.cfg n).nodes u = some lu ∧ (x.cfg n).clock u = some tu ∧
    tu ≤ last
  swap
  · push Not at some
    exact .inl fun w k l t _ known clock _ _ _ inTime =>
      absurd inTime (Nat.not_le.mpr (some w (k + 1) l t known clock))
  obtain ⟨u, n₀, lu, tu, knownU, clockU, inTimeU⟩ := some
  have sound : Invariant anchorState := (DirectSafety.run_justified_separated pre genesis).1
  rcases finalizedFamily_or_historical_evidence_direct x anchored sound anchorSlot anchorBoundary
      slots bounded roots absent parameters genesis pre heldEarly enough terminal knownU clockU
      inTimeU with chain | evidence
  swap
  · exact .inr (.inr evidence)
  rcases blocksAgree_or_collision_direct x last with agree | collision
  swap
  · exact .inr (.inl collision)
  have noCollision := not_honestCollision_of_agree_direct agree
  have forward := forwardReachable_direct x (fun _ => Store.ForwardReachable.anchor anchored)
  have anchorLe : anchorBlock.slot ≤ anchorState.slot := UInt64.le_of_eq anchorSlot
  left
  intro w k l t acts known clock condition upAt restartsAfter hk upToDate
  have restarts := condition.1
  by_cases early : l.st.state.justifiedCheckpoint.epoch ≤ anchor.justifiedCheckpoint.epoch
  · exact justifiedState_of_anchor_direct x anchored (k + 1) known early
  have later := UInt64.not_le.mp early
  -- The receiver's tick is at the real time of its reading.
  have clock₀ : (x.cfg k).clock w = some t :=
    ((x.step_at k).clock_eq (by rw [acts]; intro _; simp) (by rw [acts]; simp)).symm.trans clock
  have tickTime := (tick_at_real_time x hclock hacts clock₀ acts).1
  -- An honest validator signed the justified checkpoint before the store's current slot.
  obtain ⟨current, currentOk, -, -⟩ := (forward (k + 1) w l known).1.slots_le_current slots
    anchorLe
  obtain ⟨v, -, -, i, honestI, iLe, m, sent, data, member, target, before⟩ :=
    signed w k l t current acts known clock (Nat.zero_le _) hk upToDate currentOk later
  -- It signed that vote where it was up, at a duty.
  obtain ⟨k', k'Lt, lv', t', knownV', clockV', upV', duty⟩ :=
    exists_maySign_up_of_signed_direct x unforgeable sent member honestI
  obtain ⟨committeeIndex, assigned, deadline, -, -, honestData, -⟩ := duty
  -- The signer's reading is at most the receiver's: no offset.
  have t'Le : t' ≤ t := by
    have one := clock_le_stamp x hclock clockV'
    have two := x.stamp_mono (Nat.le_of_lt k'Lt)
    have three : (t' : ℝ) ≤ t := by rw [← tickTime]; linarith
    exact_mod_cast three
  obtain ⟨o, oLt, t₀, online⟩ := exists_comesOnlineAt_of_nodes x k' v (by simp [knownV'])
  have started : t₀ ≤ t' := le_clock_of_comesOnlineAt online (Nat.le_of_lt oLt) clockV'
  obtain ⟨n, lv, attestation, indexed, vote, committees⟩ :=
    votes v data.slot committeeIndex t' assigned deadline o t₀ online started (by omega)
      ⟨k', clockV', by simp [knownV'], upV'⟩
  -- The duty's timing: its slot, the next slot, and that slot's start before the store's time.
  have genesisOf := genesisTimeMs_eq_of_honest_direct x vote.known vote.genesis w
  have deadlineCopy := deadline
  obtain ⟨slotTime, due, slotTimeOk, dueOk, -⟩ := deadlineCopy
  obtain ⟨nextOk, followingTime, followingTimeOk, followingLe⟩ :=
    Store.nextSlotStart_le_clock (genesisOf (k + 1) l known) currentOk before
  rw [upToDate.1] at followingLe
  have dueLt := fits.due_lt_slot nextOk slotTimeOk followingTimeOk dueOk
  have beforeBoundary := fits.before_boundary nextOk slotTimeOk followingTimeOk deadline
  -- The duty vote carries the signed data, so its target is the justified checkpoint.
  obtain ⟨dataSlot, dataEpoch, head, headBlock, -, headKnown, dataRoot, notFuture⟩ :=
    vote.data_head_direct anchored anchorLe deadline dueOk dueLt
  have signedEpoch : data.target.epoch = computeEpochAtSlot preset data.slot := by
    obtain ⟨_, _, _, _, _, _, _, _, made⟩ := honestData
    exact target_epoch_eq_of_getAttestationData made
  obtain ⟨voteSent, voteSigned⟩ := vote.signed_sent_direct anchored
  have honestN : v ∉ (x.cfg n).adv := fun bad => by
    have none : (x.cfg n).nodes v = none := x.getElem_eq_none_of_mem_adv n v bad
    rw [vote.known] at none
    cases none
  have honestN' : v ∉ (x.cfg (n + 1)).adv := by
    have kept : (x.cfg (n + 1)).adv = (x.cfg n).adv :=
      (x.step_at n).adv_eq (by rw [vote.tick]; intro _; simp)
    rwa [kept]
  have sameData : attestation.data = data :=
    data_eq_of_signed_of_target_epoch_direct x unforgeable noCut slots voteSent sent voteSigned
      member honestN' honestI (dataEpoch.trans signedEpoch.symm)
  have targetEq : attestation.data.target = l.st.state.justifiedCheckpoint := sameData ▸ target
  -- The receiver is up at the next slot start, which is after a slot of its justified epoch.
  have upAtFollowing := upAt data.slot (data.slot + 1) followingTime
    (by rw [← target, signedEpoch]) nextOk followingTimeOk followingLe
  -- The vote arrives at the next slot's start, right after a tick, or at the store's own tick.
  obtain ⟨arrival, la, arrivalActs, arrivalRestarts, arrivalKnown, arrivalClock, arrivalUp,
      arrivalLe⟩ : ∃ arrival la, x.lbl arrival = .tick w ∧
      RestartsBefore x 0 ΔW arrival w ∧ (x.cfg (arrival + 1)).nodes w = some la ∧
      (x.cfg (arrival + 1)).clock w = some followingTime.toNat ∧
      UpToDate config checks sources followingTime.toNat la.st.view la.st.state ∧
      arrival ≤ k := by
    by_cases same : followingTime.toNat = t
    · exact ⟨k, l, acts, restarts, known, same ▸ clock, same ▸ upToDate, le_rfl⟩
    · obtain ⟨iw, clockW, nodesW, upW⟩ := upAtFollowing
      obtain ⟨ow, owLt, tw₀, onlineW⟩ := exists_comesOnlineAt_of_nodes x iw w nodesW
      have startedW : tw₀ ≤ followingTime.toNat :=
        le_clock_of_comesOnlineAt onlineW (Nat.le_of_lt owLt) clockW
      obtain ⟨boundary, lb, boundaryActs, boundaryKnown, boundaryClock, boundaryUp⟩ :=
        prompt w (data.slot + 1) followingTime followingTimeOk ow tw₀ onlineW startedW
          (by omega) ⟨iw, clockW, nodesW, upW⟩
      have boundaryBefore : boundary ≤ k := by
        by_contra h
        have := own_clock_mono x clock boundaryClock (by omega)
        omega
      exact ⟨boundary, lb, boundaryActs, restartsAfter data.slot (data.slot + 1) followingTime
        (by rw [← target, signedEpoch]) nextOk followingTimeOk followingLe boundary boundaryActs
        boundaryClock, boundaryKnown, boundaryClock, boundaryUp, boundaryBefore⟩
  have arrivalBound : followingTime.toNat ≤ last := by omega
  have nBound : t' ≤ last := by omega
  -- The vote's tick and the arrival tick are read at their real times, a delay apart.
  have arrivalClock₀ : (x.cfg arrival).clock w = some followingTime.toNat :=
    ((x.step_at arrival).clock_eq (by rw [arrivalActs]; intro _; simp)
      (by rw [arrivalActs]; simp)).symm.trans arrivalClock
  have late : max (x.stamp (n + 1)) 0 + (ΔR + Δ) ≤ x.stamp (arrival + 1) := by
    have bound := deadline_le_of_clocks x hclock hacts vote.atTime vote.tick arrivalClock₀
      (GST := 0) (Δ := ΔR + Δ) (by simp; omega)
    push_cast at bound
    exact bound
  have late₀ : max (x.stamp (n + 1)) ((0 : ℕ) : ℝ) + (ΔR + Δ) ≤ x.stamp (arrival + 1) := by
    rw [Nat.cast_zero]
    exact late
  have arrivalSlot : la.st.state.getCurrentSlot config = .ok (data.slot + 1) :=
    getCurrentSlot_of_slot_start_direct x slots arrivalKnown arrivalClock
      (genesisOf (arrival + 1) la arrivalKnown) followingTimeOk rfl arrivalUp
  -- The voter's head reads the finalized checkpoint that the receiver holds at arrival.
  have targetRead := vote.data_target_direct anchored anchorSlot anchorBoundary
    (roots v n lv t' vote.known vote.atTime nBound)
  obtain ⟨targetBoundary, targetBlock, targetBoundaryOk, targetKnown, -, -⟩ :=
    Store.isAncestor_of_getCheckpointBlock targetRead
  have arrivalLe' : arrival + 1 ≤ k + 1 := Nat.succ_le_succ arrivalLe
  have chainRead := chain w (arrival + 1) (k + 1) la l t arrivalLe' arrivalKnown known clock hk
  rw [← targetEq] at chainRead
  obtain ⟨finalBoundary, finalBlock, finalBoundaryOk, finalKnown, finalLe, -⟩ :=
    Store.isAncestor_of_getCheckpointBlock chainRead
  have aboveAnchor : anchorBlock.slot ≤ finalBoundary := UInt64.le_trans
    ((forward (k + 1) w l known).1.reachable.anchorSlot_le anchorLe finalKnown) finalLe
  have voterRead := Store.getCheckpointBlock_of_same_blocks
    (forward n v lv vote.known).1.reachable
    (agree w v (k + 1) n l lv t t' known clock hk vote.known vote.atTime nBound)
    finalBoundaryOk aboveAnchor ⟨targetBlock, targetKnown⟩ chainRead
  have finalLeTarget : la.st.state.finalizedCheckpoint.epoch ≤ attestation.data.target.epoch := by
    rw [targetEq]
    exact UInt64.le_trans
      (checkpointsAdvance_of_le_direct x w arrivalLe' arrivalKnown known).2.epoch_le
      ((forward (k + 1) w l known).1.reachable.finalized_le_justified sound)
  have headCheckpoint : lv.st.state.getCheckpointBlock attestation.data.beaconBlockRoot
      la.st.state.finalizedCheckpoint.epoch = .ok la.st.state.finalizedCheckpoint.root := by
    rw [Store.getCheckpointBlock_trans targetRead finalLeTarget]
    exact voterRead
  -- So the head reaches the receiver by arrival, with its checkpoint blocks.
  obtain ⟨_, finalized, _, finalizedKnown, _, _⟩ := Store.isAncestor_of_getCheckpointBlock
    (chain w (arrival + 1) (arrival + 1) la la followingTime.toNat le_rfl arrivalKnown
      arrivalKnown arrivalClock arrivalBound)
  rcases blocks_of_partiallySynchronous_of_anchorSlot_direct x pos delivery hclock hacts relays
      (fun _ => anchorLe) admitted anchored vote.known arrivalActs arrivalRestarts
      (known_before_tick_direct x arrivalActs).choose_spec arrivalKnown
      arrivalClock late₀ arrivalBound
      (store_upToDate_with_record_before_of_after_direct x
        (known_before_tick_direct x arrivalActs).choose_spec arrivalKnown arrivalUp)
      ⟨finalized, finalizedKnown⟩
      (dataRoot ▸ headKnown) headCheckpoint with ⟨votedKnown, transport⟩ | collision
  swap
  · exact absurd collision noCollision
  have receiverRead := transport _ _ finalLeTarget targetRead
  -- From Gloas the vote's index names the payload of its head, which then reaches the receiver.
  have payload : ∀ gloas : .glamsterdam ≤ fork,
      la.st.state.validatePayloadVote gloas attestation headBlock = .ok () := by
    intro gloas
    rcases vote.validatePayloadVote_or_collision_direct pos delivery hclock hacts relays gloas
        anchorLe anchored arrivalActs arrivalRestarts
        (known_before_tick_direct x arrivalActs).choose_spec arrivalKnown arrivalClock late
        arrivalBound
        (fun _ _ mem accepted =>
          (store_upToDate_with_record_before_of_after_direct x
            (known_before_tick_direct x arrivalActs).choose_spec arrivalKnown arrivalUp).2 _
            (.envelope mem accepted) ▸ Store.onExecutionPayloadEnvelope_verified accepted)
        votedKnown with checked | collision
    · exact checked
    · exact absurd collision noCollision
  rcases vote.accepted_at_next_slot_of_payloadVote_direct anchored committees dataSlot nextOk
      arrivalKnown arrivalSlot vote.atTime arrivalClock arrivalBound nBound votedKnown notFuture
      payload receiverRead with
    ⟨⟨after, accepted⟩, reads⟩ | collision
  swap
  · exact absurd collision noCollision
  -- The store then accepts the vote, which stores the target state.
  --
  -- The receiver is a fixed point at arrival, so it already holds the target state, and keeps it.
  have nodeAt := x.step arrival
  rw [arrivalActs] at nodeAt
  obtain ⟨-, la₀, -, -, arrivalKnown₀, -⟩ := nodeAt
  have seen₀ := VoteAt.mem_view_direct pos delivery vote arrivalActs arrivalRestarts
    (by have : (0 : ℝ) ≤ ΔR := Nat.cast_nonneg _; linarith)
    arrivalKnown₀
  have seen := view_mono_of_nodes x (Nat.le_succ arrival) arrivalKnown₀ arrivalKnown seen₀
  obtain ⟨state, stateOk⟩ := UpToDate.checkpointState_of_accepted arrivalUp seen accepted reads
  refine ⟨state, ?_⟩
  rw [← targetEq]
  have kept := checkpointStates_of_le_direct x w arrivalLe' arrivalKnown known
    (Store.checkpointState_ok_iff.mp stateOk)
  exact Store.checkpointState_ok_iff.mpr kept

open Framework.RealStsMulticastMultisetLog in
/-- Before Gloas, every up-to-date honest store up to `last` has a head.

Otherwise two honest stores collide by `last`, or direct-safety evidence holds.

Each store is read right after its own tick, where it meets the receiver condition since `since`.

The claim holds from every start time. -/
theorem honestHeadsExist_or_evidence_direct
    {x : Exec (honestNode config checks sources anchorState anchorBlock assignment genesisTimeMs
      anchor)} {Δ ΔW ΔR : ℕ} (pos : 0 < Δ) (delivery : Delivery x 0 Δ ΔW)
    (hclock : ClockAtTime x.toObservedRun) (hacts : ActsWithinSkew 0 x.toObservedRun)
    (relays : RelaysWithin IsBlockOrEnvelope ΔR x) (unforgeable : UnforgeableOnRun x)
    (noCut : NoCrashDuring x.toObservedRun)
    (slots : 0 < config.SLOT_DURATION_MS) (preGloas : fork < .glamsterdam)
    {last : ℕ} (admitted : BlocksAdmitted x 0 (ΔR + Δ) last)
    (fits : DelayFits fork config genesisTimeMs (ΔR + Δ)) (prompt : Prompt x last)
    (votes : ValidatedDutyVotes x last)
    (anchored : getForkchoiceStore config anchorState anchorBlock = .ok anchor)
    (anchorSlot : anchorBlock.slot = anchorState.slot)
    (anchorBoundary : isStartSlotAtEpoch preset anchorBlock.slot = .ok true)
    {anchorTime : UInt64}
    (anchorTimeOk : computeTimeAtSlotMs config genesisTimeMs anchorBlock.slot = .ok anchorTime)
    {since signLo : ℕ} (signLoAnchor : signLo ≤ anchorTime.toNat) (signLoSince : signLo ≤ since)
    (signRoom : ΔW ≤ signLo)
    (signed : JustifiedHonestlySigned x anchor.justifiedCheckpoint.epoch (signLo - ΔW) since 0
      last)
    (roots : HeldBlockStateRootsNonzero x last) (absent : AnchorParentAbsent x last)
    {horizon : Epoch} (bounded : HonestStoreEpochsBounded x horizon last)
    (parameters : DirectSafety.Parameters preset) {g : ForkedBeaconState preset}
    (genesis : Genesis config checks g) (pre : Run config checks g ⟨fork, anchorState⟩)
    (heldEarly : HeldStatesBeforeUpgrade x last)
    (enough : HeldRunStakeFloor x pre horizon last)
    (terminal : HeldTerminalStakeFloor x horizon last)
    (ceiling : CheckpointStakeCeiling x (2 * 10 ^ 17) last)
    (scoreFits : config.ProposerScoreFits preset (2 * 10 ^ 17))
    -- The epoch of the latest 64-bit time plus the history of mixes must fit in 64 bits.
    (seeds : (2 ^ 64 - 1) / (config.SLOT_DURATION_MS.toNat * preset.SLOTS_PER_EPOCH.toNat) +
      preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat < 2 ^ 64) (first : ℕ) :
    HonestHeadsExist x 0 ΔW since first last ∨ HonestCollision x last ∨
      HistoricalDirectSafetyEvidence x pre last := by
  rcases justifiedState_or_evidence_direct pos delivery hclock hacts relays unforgeable noCut slots
      admitted fits prompt votes anchored anchorSlot anchorBoundary anchorTimeOk signLoAnchor
      signLoSince signRoom signed
      roots absent bounded
      parameters genesis pre heldEarly enough terminal with states | alternative
  · left
    have sound : Invariant anchorState := (DirectSafety.run_justified_separated pre genesis).1
    have history : 2 ≤ preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat := by
      have := parameters.lookahead
      omega
    intro w k l t acts known clock condition upAt restartsAfter _ inTime upToDate
    obtain ⟨state, stateOk⟩ := states w k l t acts known clock condition upAt restartsAfter inTime
      upToDate
    have unknown := absent w (k + 1) l t known clock inTime
    obtain ⟨forward, nodes, tree⟩ := filteredTree_of_justifiedState_direct x anchored sound slots
      (UInt64.le_of_eq anchorSlot) anchorBoundary seeds history (k + 1) known unknown stateOk
    -- The stake ceiling and the fit of the proposer boost keep every weight below `2^64`.
    exact Store.getHead_exists preGloas forward (UInt64.le_of_eq anchorSlot) unknown
      parameters.slots scoreFits tree stateOk (ceiling w (k + 1) l t known clock inTime _ state
        stateOk)
  · exact .inr alternative

open Framework.RealStsMulticastMultisetLog in
/-- From Gloas, an up-to-date honest store up to `last` has a head.

Otherwise two honest stores collide by `last`, or direct-safety evidence holds.

Each store is read right after its own tick, where it meets the receiver condition since `since`.

The claim holds from every start time. -/
theorem honestHeadsExist_or_evidence_of_gloas_direct
    {x : Exec (honestNode config checks sources anchorState anchorBlock assignment genesisTimeMs
      anchor)} {Δ ΔW ΔR : ℕ} (pos : 0 < Δ) (delivery : Delivery x 0 Δ ΔW)
    (hclock : ClockAtTime x.toObservedRun) (hacts : ActsWithinSkew 0 x.toObservedRun)
    (relays : RelaysWithin IsBlockOrEnvelope ΔR x) (unforgeable : UnforgeableOnRun x)
    (noCut : NoCrashDuring x.toObservedRun)
    (gloas : .glamsterdam ≤ fork)
    {last : ℕ} (admitted : BlocksAdmitted x 0 (ΔR + Δ) last)
    (fits : DelayFits fork config genesisTimeMs (ΔR + Δ)) (prompt : Prompt x last)
    (votes : ValidatedDutyVotes x last)
    (anchored : getForkchoiceStore config anchorState anchorBlock = .ok anchor)
    (anchorSlot : anchorBlock.slot = anchorState.slot)
    (anchorBoundary : isStartSlotAtEpoch preset anchorBlock.slot = .ok true)
    {anchorTime : UInt64}
    (anchorTimeOk : computeTimeAtSlotMs config genesisTimeMs anchorBlock.slot = .ok anchorTime)
    {since signLo : ℕ} (signLoAnchor : signLo ≤ anchorTime.toNat) (signLoSince : signLo ≤ since)
    (signRoom : ΔW ≤ signLo)
    (signed : JustifiedHonestlySigned x anchor.justifiedCheckpoint.epoch (signLo - ΔW) since 0
      last)
    (roots : HeldBlockStateRootsNonzero x last) (absent : AnchorParentAbsent x last)
    {horizon : Epoch} (bounded : HonestStoreEpochsBounded x horizon last)
    (parameters : DirectSafety.Parameters preset) {g : ForkedBeaconState preset}
    (genesis : Genesis config checks g) (pre : Run config checks g ⟨fork, anchorState⟩)
    (heldEarly : HeldStatesBeforeUpgrade x last)
    (enough : HeldRunStakeFloor x pre horizon last)
    (terminal : HeldTerminalStakeFloor x horizon last)
    (scoreFits : config.ProposerScoreFits preset (2 * 10 ^ 17))
    (fit : config.CommitteeWindowsFit preset)
    (weights : config.HeadWeightsFit preset (2 * 10 ^ 17))
    (room : AnchorRegistryRoom preset anchorState horizon)
    (heads : CheckpointHeadWeightCeiling x (2 * 10 ^ 17) last) (first : ℕ) :
    HonestHeadsExist x 0 ΔW since first last ∨ HonestCollision x last ∨
      HistoricalDirectSafetyEvidence x pre last := by
  have slots : 0 < config.SLOT_DURATION_MS := UInt64.lt_trans (by decide) weights.slots
  have sound : Invariant anchorState := (DirectSafety.run_justified_separated pre genesis).1
  rcases justifiedState_or_evidence_direct pos delivery hclock hacts relays unforgeable noCut slots
      admitted fits prompt votes anchored anchorSlot anchorBoundary anchorTimeOk signLoAnchor
      signLoSince signRoom signed
      roots absent bounded
      parameters genesis pre heldEarly enough terminal with states | alternative
  swap
  · exact .inr alternative
  rcases activeEquivocatorsRegistered_or_evidence_direct x anchored anchorSlot anchorBoundary slots
      bounded roots absent parameters genesis pre heldEarly enough terminal with
    registered | evidence
  swap
  · exact .inr (.inr evidence)
  have registries := honestRegistries_of_room_direct x slots gloas anchored
    (UInt64.le_of_eq anchorSlot) sound bounded room
  left
  have history : 2 ≤ preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat := by
    have := parameters.lookahead
    omega
  intro w k l t acts known clock condition upAt restartsAfter _ inTime upToDate
  obtain ⟨state, stateOk⟩ := states w k l t acts known clock condition upAt restartsAfter inTime
    upToDate
  obtain ⟨held, within⟩ := registries w (k + 1) l t known clock inTime
  have unknown := absent w (k + 1) l t known clock inTime
  obtain ⟨forward, nodes, tree⟩ := filteredTree_of_justifiedState_direct x anchored sound slots
    (UInt64.le_of_eq anchorSlot) anchorBoundary fit.seeds history (k + 1) known unknown stateOk
  exact Store.getHead_exists_of_gloas gloas forward (UInt64.le_of_eq anchorSlot) unknown fit
    scoreFits weights tree stateOk (within state stateOk) held
    (heads w (k + 1) l t state known clock inTime stateOk)
    (registered w (k + 1) l t state known clock inTime stateOk)

open Framework.RealStsMulticastMultisetLog in
/-- An up-to-date honest store up to `last` has a head, at every fork.

Otherwise two honest stores collide by `last`, or direct-safety evidence holds.

Each store is read right after its own tick, where it meets the receiver condition since `since`.

The claim holds from every start time. -/
theorem honestHeadsExist_or_evidence_of_gated_direct
    {x : Exec (honestNode config checks sources anchorState anchorBlock assignment genesisTimeMs
      anchor)} {Δ ΔW ΔR : ℕ} (pos : 0 < Δ) (delivery : Delivery x 0 Δ ΔW)
    (hclock : ClockAtTime x.toObservedRun) (hacts : ActsWithinSkew 0 x.toObservedRun)
    (relays : RelaysWithin IsBlockOrEnvelope ΔR x) (unforgeable : UnforgeableOnRun x)
    (noCut : NoCrashDuring x.toObservedRun)
    (slots : 0 < config.SLOT_DURATION_MS)
    {last : ℕ} (admitted : BlocksAdmitted x 0 (ΔR + Δ) last)
    (fits : DelayFits fork config genesisTimeMs (ΔR + Δ)) (prompt : Prompt x last)
    (votes : ValidatedDutyVotes x last)
    (anchored : getForkchoiceStore config anchorState anchorBlock = .ok anchor)
    (anchorSlot : anchorBlock.slot = anchorState.slot)
    (anchorBoundary : isStartSlotAtEpoch preset anchorBlock.slot = .ok true)
    {anchorTime : UInt64}
    (anchorTimeOk : computeTimeAtSlotMs config genesisTimeMs anchorBlock.slot = .ok anchorTime)
    {since signLo : ℕ} (signLoAnchor : signLo ≤ anchorTime.toNat) (signLoSince : signLo ≤ since)
    (signRoom : ΔW ≤ signLo)
    (signed : JustifiedHonestlySigned x anchor.justifiedCheckpoint.epoch (signLo - ΔW) since 0
      last)
    (roots : HeldBlockStateRootsNonzero x last) (absent : AnchorParentAbsent x last)
    {horizon : Epoch} (bounded : HonestStoreEpochsBounded x horizon last)
    (parameters : DirectSafety.Parameters preset) {g : ForkedBeaconState preset}
    (genesis : Genesis config checks g) (pre : Run config checks g ⟨fork, anchorState⟩)
    (heldEarly : HeldStatesBeforeUpgrade x last)
    (enough : HeldRunStakeFloor x pre horizon last)
    (terminal : HeldTerminalStakeFloor x horizon last)
    (ceiling : CheckpointStakeCeiling x (2 * 10 ^ 17) last)
    (scoreFits : config.ProposerScoreFits preset (2 * 10 ^ 17))
    (seeds : (2 ^ 64 - 1) / (config.SLOT_DURATION_MS.toNat * preset.SLOTS_PER_EPOCH.toNat) +
      preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat < 2 ^ 64)
    (room : .glamsterdam ≤ fork → AnchorRegistryRoom preset anchorState horizon)
    (weights : .glamsterdam ≤ fork → config.HeadWeightsFit preset (2 * 10 ^ 17))
    (supply : .glamsterdam ≤ fork → CheckpointHeadWeightCeiling x (2 * 10 ^ 17) last)
    (fit : .glamsterdam ≤ fork → config.CommitteeWindowsFit preset) (first : ℕ) :
    HonestHeadsExist x 0 ΔW since first last ∨ HonestCollision x last ∨
      HistoricalDirectSafetyEvidence x pre last := by
  by_cases gloas : .glamsterdam ≤ fork
  · exact honestHeadsExist_or_evidence_of_gloas_direct pos delivery hclock hacts relays
      unforgeable noCut gloas admitted fits prompt votes anchored anchorSlot anchorBoundary
      anchorTimeOk signLoAnchor signLoSince signRoom signed
      roots absent bounded parameters genesis pre heldEarly enough terminal scoreFits (fit gloas)
      (weights gloas) (room gloas) (supply gloas) first
  · exact honestHeadsExist_or_evidence_direct pos delivery hclock hacts relays unforgeable noCut
      slots (Nat.lt_of_not_le gloas) admitted fits prompt votes anchored anchorSlot anchorBoundary
      anchorTimeOk signLoAnchor signLoSince signRoom
      signed roots absent bounded parameters genesis pre heldEarly enough terminal ceiling
      scoreFits seeds first

end EthLib.Consensus.Models.Network.Direct
