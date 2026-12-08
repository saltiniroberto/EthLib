module

public import EthLib.Consensus.Proofs.ForkChoice.RstsDirectBlockDelivery
public import EthLib.Consensus.Proofs.ForkChoice.RstsDirectHistorical
public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.HistoricalReads
public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.DutySupport
import EthLib.Consensus.Proofs.ForkChoice.CheckpointBlocks
import EthLib.Consensus.Proofs.ForkChoice.BlockRuns

/-!
# Proofs: blocks and checkpoints that honest stores carry to later honest receivers, on rsts runs

A block and a state that an honest holder has reach a later up-to-date honest receiver.

So the receiver's justified epoch is at least the holder's checkpoint epochs.

The holder's step and the receiver's step are read at their real times, a delay apart.

The receiver is read at its ticks, after its restarts by the catch-up bound.

Its state and clock are read right after each of those ticks.
-/

@[expose] public section

namespace EthLib.Consensus.Models.Network.Direct

open Base Uint64 Models Serialization.Ssz

variable {preset : Preset} {fork : Fork}

variable {config : Config} {checks : SignatureChecks} {sources : BlockSources preset fork}
  {anchorState : BeaconState preset fork} {anchorBlock : BeaconBlock preset fork}
  {assignment : Assignment preset} {genesisTimeMs : UInt64} {anchor : Store preset fork}

/-! ## The head of a vote, or the cover of the receiver's justified checkpoint -/

open Framework.RealStsMulticastMultisetLog in
/-- Finality compatibility admits the head, covers the prefix, or names a store collision.

The holder's step and the receiver's arrival are read at their real times, a delay apart. -/
private theorem blocks_or_justified_covers_direct
    (x : Exec (honestNode config checks sources anchorState anchorBlock assignment genesisTimeMs
      anchor)) {Δ ΔW ΔR last : ℕ} (pos : 0 < Δ) (delivery : Delivery x 0 Δ ΔW)
    (hclock : ClockAtTime x.toObservedRun) (hacts : ActsWithinSkew 0 x.toObservedRun)
    (relays : RelaysWithin IsBlockOrEnvelope ΔR x)
    (admitted : BlocksAdmitted x 0 (ΔR + Δ) last)
    (anchored : getForkchoiceStore config anchorState anchorBlock = .ok anchor)
    (anchorSlot : anchorBlock.slot = anchorState.slot)
    (anchorBoundary : isStartSlotAtEpoch preset anchorBlock.slot = .ok true)
    (chain : ∀ w i k li lk tk, i ≤ k → (x.cfg i).nodes w = some li →
      (x.cfg k).nodes w = some lk → (x.cfg k).clock w = some tk → tk ≤ last →
      lk.st.state.getCheckpointBlock lk.st.state.justifiedCheckpoint.root
        li.st.state.finalizedCheckpoint.epoch = .ok li.st.state.finalizedCheckpoint.root)
    {v w : ValidatorIndex} {n arrival endpoint : ℕ} {lv la le : Local _ _ _}
    (senderKnown : (x.cfg n).nodes v = some lv)
    -- The receiver is read right after a tick, after its restarts by the catch-up bound.
    (acts : x.lbl arrival = .tick w) (restarts : RestartsBefore x 0 ΔW arrival w)
    {la₀ : Local _ _ _} (arrivalBefore : (x.cfg arrival).nodes w = some la₀)
    (arrivalKnown : (x.cfg (arrival + 1)).nodes w = some la) {ta : ℕ}
    (arrivalClock : (x.cfg (arrival + 1)).clock w = some ta)
    -- The later step is a tick of the receiver too, after its restarts by the catch-up bound.
    --
    -- The receiver is read right after that tick too.
    (later : arrival ≤ endpoint) (_endpointActs : x.lbl endpoint = .tick w)
    (_endpointRestarts : RestartsBefore x 0 ΔW endpoint w)
    (endpointKnown : (x.cfg (endpoint + 1)).nodes w = some le) {te : ℕ}
    (endpointClock : (x.cfg (endpoint + 1)).clock w = some te) (bounded : te ≤ last)
    (late : max (x.stamp (n + 1)) 0 + (ΔR + Δ) ≤ x.stamp (arrival + 1))
    -- Its store right after the tick is up to date with its record right before it.
    (upToDate : UpToDate config checks sources ta la₀.st.view la.st.state)
    {head : ForkChoiceNode} {root : Root} {headBlock rootBlock : BeaconBlock preset fork}
    (headKnown : lv.st.state.blocks[head.root]? = some headBlock)
    (sourceKnown : lv.st.state.blocks[root]? = some rootBlock)
    (known : le.st.state.blocks[root]? = some rootBlock)
    (supports : lv.st.state.isAncestor head ⟨root, .pending⟩ = .ok true)
    (compatible : ((∃ boundary,
      computeStartSlotAtEpoch preset la.st.state.finalizedCheckpoint.epoch = .ok boundary ∧
        boundary ≤ rootBlock.slot ∧
      le.st.state.getCheckpointBlock root la.st.state.finalizedCheckpoint.epoch =
        .ok la.st.state.finalizedCheckpoint.root) ∨
      lv.st.state.getCheckpointBlock head.root la.st.state.finalizedCheckpoint.epoch =
        .ok la.st.state.finalizedCheckpoint.root) ∨
      le.st.state.isAncestor ⟨la.st.state.finalizedCheckpoint.root, .pending⟩
        ⟨root, .pending⟩ = .ok true) :
    (la.st.state.blocks[head.root]? = some headBlock ∨
      le.st.state.isAncestor ⟨le.st.state.justifiedCheckpoint.root, .pending⟩
        ⟨root, .pending⟩ = .ok true ∧
      ¬ ((∃ boundary,
        computeStartSlotAtEpoch preset la.st.state.finalizedCheckpoint.epoch = .ok boundary ∧
          boundary ≤ rootBlock.slot ∧
        le.st.state.getCheckpointBlock root la.st.state.finalizedCheckpoint.epoch =
          .ok la.st.state.finalizedCheckpoint.root) ∨
        lv.st.state.getCheckpointBlock head.root la.st.state.finalizedCheckpoint.epoch =
          .ok la.st.state.finalizedCheckpoint.root)) ∨
    HonestCollision x last := by
  have late₀ : max (x.stamp (n + 1)) ((0 : ℕ) : ℝ) + (ΔR + Δ) ≤ x.stamp (arrival + 1) := by
    rw [Nat.cast_zero]
    exact late
  rcases blocksAgree_or_collision_direct x last with agree | collision
  swap
  · exact .inr collision
  have arrivalBound : ta ≤ last :=
    (own_clock_mono x arrivalClock endpointClock (Nat.succ_le_succ later)).trans bounded
  have arrivalClock₀ : (x.cfg arrival).clock w = some ta :=
    ((x.step_at arrival).clock_eq (by rw [acts]; intro _; simp) (by rw [acts]; simp)).symm.trans
      arrivalClock
  have finalRead := chain w (arrival + 1) (arrival + 1) la la ta le_rfl arrivalKnown arrivalKnown
    arrivalClock arrivalBound
  obtain ⟨_, finalized, _, finalizedKnown, _, _⟩ :=
    Store.isAncestor_of_getCheckpointBlock finalRead
  -- The voter's head fits the finalized checkpoint, or the checkpoint descends from the root.
  by_cases fits : (∃ boundary,
        computeStartSlotAtEpoch preset la.st.state.finalizedCheckpoint.epoch = .ok boundary ∧
          boundary ≤ rootBlock.slot ∧
        le.st.state.getCheckpointBlock root la.st.state.finalizedCheckpoint.epoch =
          .ok la.st.state.finalizedCheckpoint.root) ∨
      lv.st.state.getCheckpointBlock head.root la.st.state.finalizedCheckpoint.epoch =
        .ok la.st.state.finalizedCheckpoint.root
  · -- A root that fits at a boundary below it passes the fit to the head that descends from it.
    have headCheckpoint : lv.st.state.getCheckpointBlock head.root
          la.st.state.finalizedCheckpoint.epoch = .ok la.st.state.finalizedCheckpoint.root := by
      rcases fits with ⟨boundary, boundaryOk, belowRoot, checkpoint⟩ | headFits
      swap
      · exact headFits
      have aboveAnchor : anchorBlock.slot ≤ boundary := by
        obtain ⟨_, _, _, _, _, initial, _, _⟩ := getForkchoiceStore_anchor anchored
        obtain ⟨m₀, le₀, l₀, firstKnown, first⟩ := exists_start_of_nodes x (arrival + 1) w la
          arrivalKnown
        have epochs := (checkpointsAdvance_of_le_direct x w le₀ firstKnown arrivalKnown).2.epoch_le
        simp only [first, initial] at epochs
        have floor := computeStartSlotAtEpoch_computeEpochAtSlot (preset := preset) anchorState.slot
        refine UInt64.le_trans (le_computeStartSlotAtEpoch_of_isStartSlotAtEpoch anchorBoundary
          (UInt64.le_of_eq anchorSlot) floor) ?_
        rw [UInt64.le_iff_toNat_le, (computeStartSlotAtEpoch_ok_iff.mp floor).2,
          (computeStartSlotAtEpoch_ok_iff.mp boundaryOk).2]
        exact Nat.mul_le_mul_right _ (UInt64.le_iff_toNat_le.mp epochs)
      have sourceReached := (reachable_direct x (fun _ => Store.Reachable.anchor anchored) n v lv
        senderKnown).1
      -- The holder's reading at its step is at most the receiver's at its tick, then at the end.
      obtain ⟨tn, senderClock⟩ := clock_of_known x (q := v) (i := n) (by rw [senderKnown]; simp)
      have nBound : tn ≤ last := ((clock_le_of_stamp_le x hclock hacts senderClock acts
        arrivalClock₀ (stamp_le_of_late x (Nat.le_succ n) late₀)).trans arrivalBound)
      have sourceCheckpoint := Store.getCheckpointBlock_of_same_blocks sourceReached
        (agree w v (endpoint + 1) n le lv te tn endpointKnown endpointClock bounded senderKnown
          senderClock nBound) boundaryOk aboveAnchor ⟨rootBlock, sourceKnown⟩ checkpoint
      exact Store.getCheckpointBlock_of_isAncestor sourceKnown
        supports boundaryOk belowRoot sourceCheckpoint
    rcases blocks_of_partiallySynchronous_of_anchorSlot_direct x pos delivery hclock hacts relays
      (fun _ => UInt64.le_of_eq anchorSlot) admitted anchored senderKnown acts restarts
      arrivalBefore arrivalKnown arrivalClock late₀ arrivalBound upToDate
      ⟨finalized, finalizedKnown⟩ headKnown headCheckpoint with delivered | collision
    · exact .inl (.inl delivered.1)
    · exact .inr collision
  · have covered := compatible.resolve_left fits
    refine .inl (.inr ⟨?_, fits⟩)
    have checkpoint := chain w (arrival + 1) (endpoint + 1) la le te (Nat.succ_le_succ later)
      arrivalKnown endpointKnown endpointClock bounded
    obtain ⟨_, finalized, _, held, _, descends⟩ :=
      Store.isAncestor_of_getCheckpointBlock checkpoint
    exact Store.isAncestor_trans held known descends covered

/-! ## A held block and state reach a later receiver -/

open Framework.RealStsMulticastMultisetLog in
/-- A block and state an honest holder has reach each up-to-date honest receiver a delay later.

The holder reads the receiver's finalized checkpoint at the block.

Both clocks read at most `last`. -/
theorem carrier_delivered_direct
    (x : Exec (honestNode config checks sources anchorState anchorBlock assignment genesisTimeMs
      anchor)) {Δ ΔW ΔR last : ℕ} (pos : 0 < Δ) (delivery : Delivery x 0 Δ ΔW)
    (hclock : ClockAtTime x.toObservedRun) (hacts : ActsWithinSkew 0 x.toObservedRun)
    (relays : RelaysWithin IsBlockOrEnvelope ΔR x)
    (positive : 0 < preset.SLOTS_PER_EPOCH.toNat)
    (window : 2 * preset.SLOTS_PER_EPOCH.toNat ≤ preset.SLOTS_PER_HISTORICAL_ROOT.toNat)
    (admitted : BlocksAdmitted x 0 (ΔR + Δ) last)
    (anchored : getForkchoiceStore config anchorState anchorBlock = .ok anchor)
    (sound : Invariant anchorState) (anchorSlot : anchorBlock.slot = anchorState.slot)
    (nonzero : HeldBlockStateRootsNonzero x last)
    (agree : ∀ a b i j la lb ta tb, (x.cfg i).nodes a = some la → (x.cfg i).clock a = some ta →
      ta ≤ last → (x.cfg j).nodes b = some lb → (x.cfg j).clock b = some tb → tb ≤ last →
      ∀ (r : Root) (left right : BeaconBlock preset fork),
      la.st.state.blocks[r]? = some left → lb.st.state.blocks[r]? = some right → left = right)
    {u w : ValidatorIndex} {m k : ℕ} {lu lw : Local _ _ _}
    (senderKnown : (x.cfg m).nodes u = some lu) {tm : ℕ}
    (senderClock : (x.cfg m).clock u = some tm) (mBound : tm ≤ last)
    (late : max (x.stamp (m + 1)) 0 + (ΔR + Δ) ≤ x.stamp (k + 1))
    -- The receiver is read right after a tick, after its restarts by the catch-up bound.
    (acts : x.lbl k = .tick w) (restarts : RestartsBefore x 0 ΔW k w)
    (receiverKnown : (x.cfg (k + 1)).nodes w = some lw) {tk : ℕ}
    (receiverClock : (x.cfg (k + 1)).clock w = some tk) (bounded : tk ≤ last)
    (upToDate : UpToDate config checks sources tk lw.st.view lw.st.state)
    {root : Root} {block : BeaconBlock preset fork} {state : BeaconState preset fork}
    (known : lu.st.state.blocks[root]? = some block)
    (stored : lu.st.state.blockStates[root]? = some state)
    (final : lu.st.state.getCheckpointBlock root lw.st.state.finalizedCheckpoint.epoch =
      .ok lw.st.state.finalizedCheckpoint.root) :
    lw.st.state.blocks[root]? = some block ∧ lw.st.state.blockStates[root]? = some state := by
  have late₀ : max (x.stamp (m + 1)) ((0 : ℕ) : ℝ) + (ΔR + Δ) ≤ x.stamp (k + 1) := by
    rw [Nat.cast_zero]
    exact late
  have reachedW := (reachable_direct x (fun _ => Store.Reachable.anchor anchored) (k + 1) w lw
    receiverKnown).1
  -- The receiver holds its finalized block, as the anchor state's root is not zero.
  have finalizedKnown := reachedW.finalized_known sound (UInt64.le_of_eq anchorSlot) positive
    window (anchor_stateRoot_nonzero_direct anchored nonzero receiverKnown receiverClock bounded)
  rcases blocks_of_partiallySynchronous_of_anchorSlot_direct x pos delivery hclock hacts relays
      (fun _ => UInt64.le_of_eq anchorSlot) admitted anchored senderKnown acts restarts
      (known_before_tick_direct x acts).choose_spec receiverKnown receiverClock late₀ bounded
      (store_upToDate_with_record_before_of_after_direct x
        (known_before_tick_direct x acts).choose_spec receiverKnown upToDate)
      finalizedKnown known final with
    ⟨held, -⟩ | collision
  · -- The receiver's state for the block is the holder's.
    obtain ⟨post, postFound, -, -⟩ := reachedW.blockStatesFromParents held
    have same := blockStates_eq_direct x anchored rfl rfl senderKnown receiverKnown
      (agree u w m (k + 1) lu lw tm tk senderKnown senderClock mBound receiverKnown receiverClock
        bounded) stored postFound
    subst post
    exact ⟨held, postFound⟩
  · exact absurd collision (not_honestCollision_of_agree_direct agree)

/-! ## Checkpoint epochs carried to a later receiver -/

open Framework.RealStsMulticastMultisetLog in
/-- An honest holder's checkpoint epoch is at most a later up-to-date receiver's justified epoch. -/
private theorem held_epoch_le_justified_of_late_direct
    (x : Exec (honestNode config checks sources anchorState anchorBlock assignment genesisTimeMs
      anchor)) {Δ ΔW ΔR last : ℕ} (pos : 0 < Δ) (delivery : Delivery x 0 Δ ΔW)
    (hclock : ClockAtTime x.toObservedRun) (hacts : ActsWithinSkew 0 x.toObservedRun)
    (relays : RelaysWithin IsBlockOrEnvelope ΔR x) (slots : 0 < config.SLOT_DURATION_MS)
    (positive : 0 < preset.SLOTS_PER_EPOCH.toNat)
    (window : 2 * preset.SLOTS_PER_EPOCH.toNat ≤ preset.SLOTS_PER_HISTORICAL_ROOT.toNat)
    (admitted : BlocksAdmitted x 0 (ΔR + Δ) last)
    (anchored : getForkchoiceStore config anchorState anchorBlock = .ok anchor)
    (sound : Invariant anchorState) (anchorSlot : anchorBlock.slot = anchorState.slot)
    (nonzero : HeldBlockStateRootsNonzero x last)
    (agree : ∀ a b i j la lb ta tb, (x.cfg i).nodes a = some la → (x.cfg i).clock a = some ta →
      ta ≤ last → (x.cfg j).nodes b = some lb → (x.cfg j).clock b = some tb → tb ≤ last →
      ∀ (r : Root) (left right : BeaconBlock preset fork),
      la.st.state.blocks[r]? = some left → lb.st.state.blocks[r]? = some right → left = right)
    {u w : ValidatorIndex} {m k : ℕ} {lu lw : Local _ _ _}
    (senderKnown : (x.cfg m).nodes u = some lu)
    (late : max (x.stamp (m + 1)) 0 + (ΔR + Δ) ≤ x.stamp (k + 1))
    -- The receiver is read right after a tick, after its restarts by the catch-up bound.
    (acts : x.lbl k = .tick w) (restarts : RestartsBefore x 0 ΔW k w)
    (receiverKnown : (x.cfg (k + 1)).nodes w = some lw) {tk : ℕ}
    (receiverClock : (x.cfg (k + 1)).clock w = some tk) (bounded : tk ≤ last)
    (upToDate : UpToDate config checks sources tk lw.st.view lw.st.state)
    {receiverSlot : Slot}
    (receiverSlotOk : lw.st.state.getCurrentSlot config = .ok receiverSlot)
    {checkpoint : Checkpoint}
    -- The checkpoint is the anchor's: the anchor state's epoch and the anchor block's root.
    (origin : (∃ root, Serialization.Ssz.SszType.hashTreeRoot anchorBlock = .ok root ∧
        checkpoint = (⟨getCurrentEpoch anchorState, root⟩ : Checkpoint)) ∨
      -- Or it is the current justified checkpoint of a state the holder has.
      (∃ (root : Root) (state : BeaconState preset fork),
        lu.st.state.blockStates[root]? = some state ∧
        checkpoint = state.currentJustifiedCheckpoint) ∨
      -- Or it is that checkpoint after justification and finalization on a held block's state.
      ∃ (root : Root) (block : BeaconBlock preset fork) (state pulled : BeaconState preset fork),
        lu.st.state.blocks[root]? = some block ∧
        lu.st.state.blockStates[root]? = some state ∧
        processJustificationAndFinalization state = .ok pulled ∧
        checkpoint = pulled.currentJustifiedCheckpoint ∧
        -- That block is of an epoch before the receiver's current epoch.
        computeEpochAtSlot preset block.slot < computeEpochAtSlot preset receiverSlot)
    -- In the holder's store, the checkpoint's root reads the receiver's older finalized one.
    (final : lw.st.state.finalizedCheckpoint.epoch < checkpoint.epoch →
      lu.st.state.getCheckpointBlock checkpoint.root lw.st.state.finalizedCheckpoint.epoch =
        .ok lw.st.state.finalizedCheckpoint.root) :
    checkpoint.epoch ≤ lw.st.state.justifiedCheckpoint.epoch := by
  have late₀ : max (x.stamp (m + 1)) ((0 : ℕ) : ℝ) + (ΔR + Δ) ≤ x.stamp (k + 1) := by
    rw [Nat.cast_zero]
    exact late
  have forward := forwardReachable_direct x (fun _ => Store.ForwardReachable.anchor anchored)
  have reachedU := (forward m u lu senderKnown).1.reachable
  have reachedW := (forward (k + 1) w lw receiverKnown).1.reachable
  -- The holder's reading at its step is at most the receiver's at its tick.
  have receiverClock₀ : (x.cfg k).clock w = some tk :=
    ((x.step_at k).clock_eq (by rw [acts]; intro _; simp) (by rw [acts]; simp)).symm.trans
      receiverClock
  obtain ⟨tm, senderClock⟩ := clock_of_known x (q := u) (i := m) (by rw [senderKnown]; simp)
  have mBound : tm ≤ last := (clock_le_of_stamp_le x hclock hacts senderClock acts receiverClock₀
    (stamp_le_of_late x (Nat.le_succ m) late₀)).trans bounded
  have aligned : anchorBlock.slot ≤ anchorState.slot := UInt64.le_of_eq anchorSlot
  -- The receiver may have finalized the epoch already.
  by_cases covered : checkpoint.epoch ≤ lw.st.state.finalizedCheckpoint.epoch
  · exact UInt64.le_trans covered (reachedW.finalized_le_justified sound)
  have below := UInt64.not_le.mp covered
  have later : getCurrentEpoch anchorState < checkpoint.epoch :=
    UInt64.lt_of_le_of_lt reachedW.anchor_le_finalized below
  have notZero := anchorState_hash_nonzero_direct anchored nonzero senderKnown senderClock mBound
  have finalRead := final below
  -- A held block that reads the checkpoint reaches the receiver.
  have carry {root : Root} {state : BeaconState preset fork} {block : BeaconBlock preset fork}
      (known : lu.st.state.blocks[root]? = some block)
      (stored : lu.st.state.blockStates[root]? = some state)
      (read : lu.st.state.getCheckpointBlock root checkpoint.epoch = .ok checkpoint.root) :
      lw.st.state.blocks[root]? = some block ∧ lw.st.state.blockStates[root]? = some state := by
    refine carrier_delivered_direct x pos delivery hclock hacts relays positive window admitted
      anchored sound anchorSlot nonzero agree senderKnown senderClock mBound late acts restarts
      receiverKnown receiverClock bounded upToDate known stored ?_
    rw [Store.getCheckpointBlock_trans read (UInt64.le_of_lt below)]
    exact finalRead
  -- The block of that state reaches the receiver, whose justified epoch is then at least as late.
  rcases origin with ⟨root, _, same⟩ | ⟨root, state, stored, same⟩ |
      ⟨root, block, state, pulled, known, stored, run, same, earlier⟩
  · rw [same] at later
    exact (UInt64.lt_irrefl _ later).elim
  · obtain ⟨block, known⟩ := reachedU.known_of_blockState stored
    have read := (reachedU.getCheckpointBlock_of_blockState sound aligned positive window stored
      (.inl (by simp [same])) later).resolve_right notZero
    obtain ⟨_, held⟩ := carry known stored read.1
    rw [same]
    exact reachedW.justified_le_of_blockState sound held
  · have read := (reachedU.getCheckpointBlock_of_blockState sound aligned positive window stored
      (.inr ⟨pulled, run, by simp [same]⟩) later).resolve_right notZero
    obtain ⟨blockHeld, stateHeld⟩ := carry known stored read.1
    rw [same]
    exact (forward (k + 1) w lw receiverKnown).1.justified_le_of_pulledUp sound positive slots
      receiverSlotOk blockHeld stateHeld run earlier

open Framework.RealStsMulticastMultisetLog in
/-- An up-to-date honest receiver's justified epoch is at least an honest holder's finalized epoch.

The receiver's tick is at least a delay after the holder's step, and its clock reads at most `last`.
-/
private theorem finalized_epoch_le_justified_of_late_direct
    (x : Exec (honestNode config checks sources anchorState anchorBlock assignment genesisTimeMs
      anchor)) {Δ ΔW ΔR last : ℕ} (pos : 0 < Δ) (delivery : Delivery x 0 Δ ΔW)
    (hclock : ClockAtTime x.toObservedRun) (hacts : ActsWithinSkew 0 x.toObservedRun)
    (relays : RelaysWithin IsBlockOrEnvelope ΔR x) (slots : 0 < config.SLOT_DURATION_MS)
    (positive : 0 < preset.SLOTS_PER_EPOCH.toNat)
    (window : 2 * preset.SLOTS_PER_EPOCH.toNat ≤ preset.SLOTS_PER_HISTORICAL_ROOT.toNat)
    (admitted : BlocksAdmitted x 0 (ΔR + Δ) last)
    (anchored : getForkchoiceStore config anchorState anchorBlock = .ok anchor)
    (sound : Invariant anchorState) (anchorSlot : anchorBlock.slot = anchorState.slot)
    (nonzero : HeldBlockStateRootsNonzero x last)
    (agree : ∀ a b i j la lb ta tb, (x.cfg i).nodes a = some la → (x.cfg i).clock a = some ta →
      ta ≤ last → (x.cfg j).nodes b = some lb → (x.cfg j).clock b = some tb → tb ≤ last →
      ∀ (r : Root) (left right : BeaconBlock preset fork),
      la.st.state.blocks[r]? = some left → lb.st.state.blocks[r]? = some right → left = right)
    -- Through `last`, a justified root reads each honest finalized checkpoint of no later epoch.
    (crossFinal : ∀ a b i j la lb ta tb, (x.cfg i).nodes a = some la →
      (x.cfg i).clock a = some ta → ta ≤ last → (x.cfg j).nodes b = some lb →
      (x.cfg j).clock b = some tb → tb ≤ last →
      la.st.state.finalizedCheckpoint.epoch ≤ lb.st.state.justifiedCheckpoint.epoch →
      lb.st.state.getCheckpointBlock lb.st.state.justifiedCheckpoint.root
        la.st.state.finalizedCheckpoint.epoch = .ok la.st.state.finalizedCheckpoint.root)
    {u w : ValidatorIndex} {n k : ℕ} {lu lw : Local _ _ _}
    (senderKnown : (x.cfg n).nodes u = some lu)
    (late : max (x.stamp (n + 1)) 0 + (ΔR + Δ) ≤ x.stamp (k + 1))
    -- The receiver is read right after a tick, after its restarts by the catch-up bound.
    (acts : x.lbl k = .tick w) (restarts : RestartsBefore x 0 ΔW k w)
    (receiverKnown : (x.cfg (k + 1)).nodes w = some lw) {tk : ℕ}
    (receiverClock : (x.cfg (k + 1)).clock w = some tk) (bounded : tk ≤ last)
    (upToDate : UpToDate config checks sources tk lw.st.view lw.st.state) :
    lu.st.state.finalizedCheckpoint.epoch ≤ lw.st.state.justifiedCheckpoint.epoch := by
  have late₀ : max (x.stamp (n + 1)) ((0 : ℕ) : ℝ) + (ΔR + Δ) ≤ x.stamp (k + 1) := by
    rw [Nat.cast_zero]
    exact late
  have forward := forwardReachable_direct x (fun _ => Store.ForwardReachable.anchor anchored)
  -- The holder's reading at its step is at most the receiver's at its tick.
  have receiverClock₀ : (x.cfg k).clock w = some tk :=
    ((x.step_at k).clock_eq (by rw [acts]; intro _; simp) (by rw [acts]; simp)).symm.trans
      receiverClock
  obtain ⟨tn, senderClock⟩ := clock_of_known x (q := u) (i := n) (by rw [senderKnown]; simp)
  have nLe : tn ≤ tk := clock_le_of_stamp_le x hclock hacts senderClock acts receiverClock₀
    (stamp_le_of_late x (Nat.le_succ n) late₀)
  have nBound : tn ≤ last := nLe.trans bounded
  obtain ⟨currentU, currentUOk⟩ := (forward n u lu senderKnown).1.exists_getCurrentSlot slots
  obtain ⟨currentW, currentWOk⟩ :=
    (forward (k + 1) w lw receiverKnown).1.exists_getCurrentSlot slots
  -- The receiver's clock is at or after the holder's.
  have slotLe := currentSlot_le_of_time_le_direct x senderKnown receiverKnown senderClock
    receiverClock nLe upToDate currentUOk currentWOk
  have epochLe : computeEpochAtSlot preset currentU ≤ computeEpochAtSlot preset currentW :=
    UInt64.le_iff_toNat_le.mpr (epoch_le_of_slot_le _ _ (UInt64.le_iff_toNat_le.mp slotLe))
  -- The holder's finalized epoch is at most its justified one, which reaches the receiver.
  refine UInt64.le_trans ((forward n u lu senderKnown).1.reachable.finalized_le_justified sound)
    (held_epoch_le_justified_of_late_direct x pos delivery hclock hacts relays slots positive
      window admitted anchored sound anchorSlot nonzero agree senderKnown late acts restarts
      receiverKnown receiverClock bounded upToDate currentWOk ?_ ?_)
  · rcases (forward n u lu senderKnown).1.justified_origins_epoch positive slots currentUOk with
      anchorCase | stateCase | ⟨root, block, state, pulled, known, stored, run, same, earlier⟩
    · exact .inl anchorCase
    · exact .inr (.inl stateCase)
    · exact .inr (.inr ⟨root, block, state, pulled, known, stored, run, same,
        UInt64.lt_of_lt_of_le earlier epochLe⟩)
  · -- The holder reads the receiver's older finalized checkpoint at its justified root.
    intro older
    exact crossFinal w u (k + 1) n lw lu tk tn receiverKnown receiverClock bounded senderKnown
      senderClock nBound (UInt64.le_of_lt older)

open Framework.RealStsMulticastMultisetLog in
/-- An up-to-date honest receiver's justified epoch is at least an honest holder's pending one.

The receiver's tick is at least a delay after the holder's step, and in a later epoch.

In the holder's store, the pending root reads the receiver's finalized checkpoint, when older. -/
theorem unrealized_epoch_le_justified_of_late_direct
    (x : Exec (honestNode config checks sources anchorState anchorBlock assignment genesisTimeMs
      anchor)) {Δ ΔW ΔR last : ℕ} (pos : 0 < Δ) (delivery : Delivery x 0 Δ ΔW)
    (hclock : ClockAtTime x.toObservedRun) (hacts : ActsWithinSkew 0 x.toObservedRun)
    (relays : RelaysWithin IsBlockOrEnvelope ΔR x) (slots : 0 < config.SLOT_DURATION_MS)
    (positive : 0 < preset.SLOTS_PER_EPOCH.toNat)
    (window : 2 * preset.SLOTS_PER_EPOCH.toNat ≤ preset.SLOTS_PER_HISTORICAL_ROOT.toNat)
    (admitted : BlocksAdmitted x 0 (ΔR + Δ) last)
    (anchored : getForkchoiceStore config anchorState anchorBlock = .ok anchor)
    (sound : Invariant anchorState) (anchorSlot : anchorBlock.slot = anchorState.slot)
    (nonzero : HeldBlockStateRootsNonzero x last)
    (agree : ∀ a b i j la lb ta tb, (x.cfg i).nodes a = some la → (x.cfg i).clock a = some ta →
      ta ≤ last → (x.cfg j).nodes b = some lb → (x.cfg j).clock b = some tb → tb ≤ last →
      ∀ (r : Root) (left right : BeaconBlock preset fork),
      la.st.state.blocks[r]? = some left → lb.st.state.blocks[r]? = some right → left = right)
    {u w : ValidatorIndex} {m k : ℕ} {lu lw : Local _ _ _}
    (senderKnown : (x.cfg m).nodes u = some lu)
    (late : max (x.stamp (m + 1)) 0 + (ΔR + Δ) ≤ x.stamp (k + 1))
    -- The receiver is read right after a tick, after its restarts by the catch-up bound.
    (acts : x.lbl k = .tick w) (restarts : RestartsBefore x 0 ΔW k w)
    (receiverKnown : (x.cfg (k + 1)).nodes w = some lw) {tk : ℕ}
    (receiverClock : (x.cfg (k + 1)).clock w = some tk) (bounded : tk ≤ last)
    (upToDate : UpToDate config checks sources tk lw.st.view lw.st.state)
    {senderSlot receiverSlot : Slot}
    (senderSlotOk : lu.st.state.getCurrentSlot config = .ok senderSlot)
    (receiverSlotOk : lw.st.state.getCurrentSlot config = .ok receiverSlot)
    (laterEpoch : computeEpochAtSlot preset senderSlot < computeEpochAtSlot preset receiverSlot)
    -- In the holder's store, the pending root reads the receiver's older finalized checkpoint.
    (final : lw.st.state.finalizedCheckpoint.epoch <
        lu.st.state.unrealizedJustifiedCheckpoint.epoch →
      lu.st.state.getCheckpointBlock lu.st.state.unrealizedJustifiedCheckpoint.root
        lw.st.state.finalizedCheckpoint.epoch = .ok lw.st.state.finalizedCheckpoint.root) :
    lu.st.state.unrealizedJustifiedCheckpoint.epoch ≤ lw.st.state.justifiedCheckpoint.epoch := by
  have forward := (forwardReachable_direct x (fun _ => Store.ForwardReachable.anchor anchored) m u
    lu senderKnown).1
  refine held_epoch_le_justified_of_late_direct x pos delivery hclock hacts relays slots positive
    window admitted anchored sound anchorSlot nonzero agree senderKnown late acts restarts
    receiverKnown receiverClock bounded upToDate receiverSlotOk ?_ final
  -- The pending checkpoint comes from the anchor, a held state, or a held block's pull-up.
  rcases forward.unrealizedJustified_origins_epoch positive slots senderSlotOk with
    anchorCase | stateCase | ⟨root, block, state, pulled, known, stored, run, same, earlier⟩
  · exact .inl anchorCase
  · exact .inr (.inl stateCase)
  · -- The block is of the holder's epoch or earlier, so before the receiver's epoch.
    exact .inr (.inr ⟨root, block, state, pulled, known, stored, run, same,
      UInt64.lt_of_le_of_lt earlier laterEpoch⟩)

end EthLib.Consensus.Models.Network.Direct
