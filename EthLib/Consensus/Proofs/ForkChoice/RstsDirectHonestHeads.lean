module

public import EthLib.Consensus.Proofs.ForkChoice.RstsDirectPins
public import EthLib.Consensus.Proofs.ForkChoice.RstsDirectBlockDelivery
public import EthLib.Consensus.Proofs.ForkChoice.RstsDirectVoteDelivery
public import EthLib.Consensus.Proofs.ForkChoice.RstsDirectHistoricalReads
public import EthLib.Consensus.Proofs.ForkChoice.RstsDirectDutyVotes
import all EthLib.Consensus.Proofs.ForkChoice.RstsDirectHistoricalReads

/-!
# Proofs: an honest vote recorded by a receiver prompt at the next slot, on rsts runs

A duty vote reaches a receiver up to date at the next slot start, which records it.

The receiver is read right after its ticks, restarted long enough before each of them.

The ticks at a slot start and just before it are the receiver's prompt readings.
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
/-- An honest vote whose head supports a root is recorded by an up-to-date receiver.

Otherwise its justified checkpoint descends from the root, or bounded honest stores collide.

The receiver is read right after a tick in the next slot or later, and is up at its two prompts.

It is restarted long enough before its ticks at slot starts, and just before them, up to then. -/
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
    -- The receiver came online by the deadline, and is up at the next slot start and just before.
    {m t₀ : ℕ} (online : ComesOnlineAt x w m t₀) (started : t₀ ≤ deadline)
    (upBefore : ∃ i t, (x.cfg i).clock w = some t ∧ t + 1 = followingTime.toNat ∧
      (x.cfg i).nodes w ≠ none ∧ w ∉ (x.cfg i).crashed)
    (upAt : ∃ i, (x.cfg i).clock w = some followingTime.toNat ∧ (x.cfg i).nodes w ≠ none ∧
      w ∉ (x.cfg i).crashed)
    -- The receiver is read right after a tick at or after the next slot start.
    {k : ℕ} (acts : x.lbl k = .tick w) (restarts : RestartsBefore x 0 ΔW k w)
    {lk : Local _ _ _} (receiverKnown : (x.cfg (k + 1)).nodes w = some lk)
    (receiverClock : (x.cfg (k + 1)).clock w = some time)
    (boundaryLe : followingTime.toNat ≤ time)
    -- It is restarted long enough before its ticks at slot starts up to its reading.
    (restartsAt : RestartsFromSlots x 0 ΔW w time)
    -- It is also restarted long enough before its ticks just before those slot starts.
    (restartsBefore : ∀ slot (start : UInt64),
      computeTimeAtSlotMs config genesisTimeMs slot = .ok start → start.toNat ≤ time →
      ∀ t, t + 1 = start.toNat → ∀ j, x.lbl j = .tick w → (x.cfg (j + 1)).clock w = some t →
      RestartsBefore x 0 ΔW j w)
    (upToDate : UpToDate config checks sources time lk.st.view lk.st.state)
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
  -- The receiver is prompt right after ticks just before the next slot start and at it.
  obtain ⟨⟨pre, lp, tp, preActs, preKnown, preClock, preEq, preLate, preUp⟩,
      ⟨boundary, lb, boundaryActs, boundaryKnown, boundaryClock, boundaryUp⟩⟩ :=
    exists_duty_boundaries_direct fits (Prompt.of_le_direct prompt boundaryLe) online nextSlotOk
      slotTimeOk followingTimeOk deadlineOk started upBefore upAt
  have preLe : pre ≤ k := by
    by_contra h
    have := own_clock_mono x receiverClock preClock (by omega)
    omega
  -- Those ticks are at a slot start or just before it, up to the receiver's reading.
  have preRestarts : RestartsBefore x 0 ΔW pre w :=
    restartsBefore followingSlot followingTime followingTimeOk boundaryLe tp preEq pre preActs
      preClock
  -- The vote's tick and the prompt tick are read at their real times, a delay apart.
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
  rcases blocks_or_justified_covers_direct x pos delivery hclock hacts relays admitted anchored
      anchorSlot anchorBoundary chain vote.known preActs preRestarts preKnown preClock preLe acts
      restarts receiverKnown receiverClock le_rfl (deliveredBy preActs preClock preLate) preUp
      headKnown sourceKnown known supports
      ((rootFinal (pre + 1) lp tp (by omega) preKnown preClock (by omega) preUp).imp_left
        (Or.imp_right (· head headOk))) with delivered | collision
  swap
  · exact .inr collision
  rcases delivered with admittedHead | ⟨covered, unfit⟩
  swap
  · exact .inl (.inr ⟨covered, pre + 1, lp, tp, by omega, preKnown, preClock, by omega, preUp,
      fun fits => unfit (fits.imp_right (· head headOk))⟩)
  -- The vote arrives at the next slot start, or at the receiver's own tick at that time.
  obtain ⟨arrival, la, arrivalActs, arrivalRestarts, arrivalKnown, arrivalClock, arrivalUp,
      preArrival, arrivalLe⟩ : ∃ arrival la, x.lbl arrival = .tick w ∧
      RestartsBefore x 0 ΔW arrival w ∧ (x.cfg (arrival + 1)).nodes w = some la ∧
      (x.cfg (arrival + 1)).clock w = some followingTime.toNat ∧
      UpToDate config checks sources followingTime.toNat la.st.view la.st.state ∧
      pre ≤ arrival ∧ arrival ≤ k := by
    by_cases same : followingTime.toNat = time
    · exact ⟨k, lk, acts, restarts, receiverKnown, same ▸ receiverClock, same ▸ upToDate,
        preLe, le_rfl⟩
    · have boundaryBefore : boundary ≤ k := by
        by_contra h
        have := own_clock_mono x receiverClock boundaryClock (by omega)
        omega
      have preBefore : pre ≤ boundary := by
        by_contra h
        have := own_clock_mono x boundaryClock preClock (by omega)
        omega
      exact ⟨boundary, lb, boundaryActs, restartsAt followingSlot followingTime followingTimeOk
        boundaryLe boundary boundaryActs boundaryClock, boundaryKnown, boundaryClock, boundaryUp,
        preBefore, boundaryBefore⟩
  have currentOk : la.st.state.getCurrentSlot config = .ok followingSlot :=
    getCurrentSlot_of_slot_start_direct x slots arrivalKnown arrivalClock
      (genesis (arrival + 1) la arrivalKnown) followingTimeOk rfl arrivalUp
  have votedKnown : la.st.state.blocks[attestation.data.beaconBlockRoot]? = some headBlock :=
    dataRoot ▸ blocks_of_le_direct x (Nat.succ_le_succ preArrival) preKnown arrivalKnown
      admittedHead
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
      arrivalRestarts arrivalKnown arrivalClock currentOk
      (deliveredBy arrivalActs arrivalClock (by omega)) arrivalUp counted arrivalLe acts
      restarts receiverKnown arrivalBound votedKnown notFuture receiverRead with
    ⟨latest, latestOk, rank⟩ | collision
  swap
  · exact .inr collision
  exact .inl (.inl ⟨latest, latestOk, rank⟩)

end EthLib.Consensus.Models.Network.Direct
