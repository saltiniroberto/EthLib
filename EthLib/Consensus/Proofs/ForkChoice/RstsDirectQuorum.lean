module

public import EthLib.Consensus.Proofs.ForkChoice.RstsDirectMiddle
public import EthLib.Consensus.Proofs.ForkChoice.RstsDirectStore
public import EthLib.Consensus.Proofs.ForkChoice.RstsDirectViews
public import EthLib.Consensus.Proofs.ForkChoice.RstsDirectDuties
public import EthLib.Consensus.Proofs.ForkChoice.RstsDirectHistorical
public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.QuorumDrift
public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.TargetCount
public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.TargetVotes
import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.QuorumDriftBound
import all EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.QuorumDrift

/-!
# Proofs: the runs and the quorum of a fast confirmation call, directly on the runs of rsts

A call is read in an honest validator's known store at a step, at the reading of its own clock.

The runs of a call go from one state at the start of its target's epoch to the counting states.

The quorum of a call keeps its stake there, up to a reserve, or two honest stores collide.

The honest count of a call names voters not corrupted at the step of the call.

Each theorem holds on every run, with any clocks, crashes, restarts and corruptions.
-/

@[expose] public section

namespace EthLib.Consensus.Models.Network.Direct

open Base Uint64 Models Serialization.Ssz

variable {preset : Preset} {fork : Fork}

variable {config : Config} {checks : SignatureChecks} {sources : BlockSources preset fork}
  {anchorState : BeaconState preset fork} {anchorBlock : BeaconBlock preset fork}
  {assignment : Assignment preset} {genesisTimeMs : UInt64} {anchor : Store preset fork}

/-! ## Held states before the next fork -/

/-- Honest stores whose epochs stay within a horizon before the next fork hold states before it.

Each store is read at a step where its validator's own clock reads at most the time. -/
theorem heldStatesBeforeUpgrade_of_bounded_direct
    (x : Framework.RealStsMulticastMultisetLog.Exec
      (honestNode config checks sources anchorState anchorBlock assignment genesisTimeMs anchor))
    {horizon : Epoch} {limit : ℕ}
    (anchored : getForkchoiceStore config anchorState anchorBlock = .ok anchor)
    (anchorSlot : anchorBlock.slot = anchorState.slot)
    (slots : 0 < config.SLOT_DURATION_MS) (positive : 0 < preset.SLOTS_PER_EPOCH.toNat)
    (forkWindow : ∀ next ∈ config.nextFork fork, horizon.toNat < next.2.toNat)
    (bounded : HonestStoreEpochsBounded x horizon limit) :
    HeldStatesBeforeUpgrade x limit := by
  intro w k l t known clock time next member root state stored
  have forward := (forwardReachableWith_direct x (anchorState := anchorState)
    (anchorBlock := anchorBlock) (fun _ => Store.ForwardReachableWith.anchor anchored) k w l
      known).1
  exact (held_beforeFork forkWindow positive slots anchorSlot forward.forwardReachable
    (fun epoch ok => bounded w k l t known clock time epoch ok)).2 root state stored next member

/-! ## The runs of a call -/

/-- The target's lookahead reaches the pulled-up state before the next fork.

The call is read in an honest store at a step where its own clock reads at most the time. -/
private theorem call_lookahead_run_direct
    (x : Framework.RealStsMulticastMultisetLog.Exec
      (honestNode config .bls sources anchorState anchorBlock assignment genesisTimeMs anchor))
    {limit : ℕ} {horizon : Epoch}
    (anchored : getForkchoiceStore config anchorState anchorBlock = .ok anchor)
    (anchorSlot : anchorBlock.slot = anchorState.slot)
    (positive : 0 < preset.SLOTS_PER_EPOCH.toNat)
    (window : ∀ next ∈ config.nextFork fork, horizon.toNat < next.2.toNat)
    (bounded : HonestStoreEpochsBounded x horizon limit)
    {u : ValidatorIndex} {n : ℕ} {lu : Framework.RealStsMulticastMultisetLog.Local _ _ _}
    (callerKnown : (x.cfg n).nodes u = some lu) {tu : ℕ}
    (callerClock : (x.cfg n).clock u = some tu) (callTime : tu ≤ limit)
    {head : Root} {pulled anc : BeaconState preset fork} {target : Checkpoint}
    (pulledOk : lu.st.state.getPulledUpHeadState config head = .ok pulled)
    (targetOk : lu.st.state.getCurrentTarget config head = .ok target)
    (held : lu.st.state.blockStates[target.root]? = some anc) :
    getCurrentEpoch pulled = target.epoch ∧
      (∀ slot : Slot, slot.toNat / preset.SLOTS_PER_EPOCH.toNat ≤ target.epoch.toNat →
        (∀ next ∈ config.nextFork fork,
          slot.toNat < next.2.toNat * preset.SLOTS_PER_EPOCH.toNat)) ∧
      ∃ start : Slot, computeStartSlotAtEpoch preset target.epoch = .ok start ∧ anc.slot ≤ start ∧
      ∃ middle, lookaheadState config .bls anc start = .ok middle ∧
        Nonempty (Run config .bls ⟨fork, anchorState⟩ ⟨fork, anc⟩) ∧
        Nonempty (Run config .bls ⟨fork, middle⟩ ⟨fork, pulled⟩) := by
  have forward := (forwardReachableWith_direct x (anchorState := anchorState)
    (anchorBlock := anchorBlock) (fun _ => Store.ForwardReachableWith.anchor anchored) n u lu
      callerKnown).1
  obtain ⟨epoch, checkpoint, epochOk, checkpointOk, rfl⟩ :=
    Store.getCurrentTarget_eq_ok_iff.mp targetOk
  have slots := slotDuration_pos_of_target targetOk
  obtain ⟨epochBefore, heldBefore⟩ := held_beforeFork window positive slots anchorSlot
    forward.forwardReachable
    (fun epoch ok => bounded u n lu tu callerKnown callerClock callTime epoch ok)
  dsimp only at held ⊢
  obtain ⟨boundary, aBlock, boundaryOk, aFound, aLe, -⟩ :=
    Store.isAncestor_of_getCheckpointBlock checkpointOk
  have boundaryNat := (computeStartSlotAtEpoch_ok_iff.mp boundaryOk).2
  have ancSlot : anc.slot = aBlock.slot :=
    forward.reachable.blockState_slot_eq anchorSlot aFound held
  have ancLe : anc.slot ≤ boundary := ancSlot ▸ aLe
  have pulledEpoch := forward.forwardReachable.pulledUpHeadState_epoch positive epochOk pulledOk
  simp only [Store.getPulledUpHeadState, bind_ok_iff] at pulledOk
  obtain ⟨headState, headOk, current, currentOk, pulledOk⟩ := pulledOk
  have headStored := Store.blockState_ok_iff.mp headOk
  obtain rfl : current = epoch := Except.ok.inj (currentOk.symm.trans epochOk)
  -- The pulled-up head state is the head state, or the target state processed to the start.
  obtain ⟨pulledReach, pulledLater⟩ :
      (pulled = headState ∨ ∃ slot, processSlots config .bls headState slot = .ok pulled) ∧
        boundary ≤ pulled.slot := by
    split at pulledOk
    · simp only [bind_ok_iff] at pulledOk
      obtain ⟨boundary', boundaryOk', processed⟩ := pulledOk
      obtain rfl : boundary = boundary' :=
        Except.ok.inj (boundaryOk.symm.trans (mapError_ok_iff.mp boundaryOk'))
      have processed := mapError_ok_iff.mp processed
      have atSlot := (processSlots_slot processed).2
      exact ⟨.inr ⟨boundary, processed⟩, UInt64.le_of_eq atSlot.symm⟩
    · rename_i notOlder
      simp only [pure, Except.pure, Except.ok.injEq] at pulledOk
      subst pulledOk
      have notOlderNat := UInt64.le_iff_toNat_le.mp (UInt64.not_lt.mp notOlder)
      rw [getCurrentEpoch_toNat] at notOlderNat
      refine ⟨.inl rfl, ?_⟩
      rw [UInt64.le_iff_toNat_le, boundaryNat]
      exact (Nat.le_div_iff_mul_le positive).mp notOlderNat
  obtain ⟨middle, lookOk, toPulled⟩ := lookahead_runsTo anchorSlot forward
    (checkpoint := ⟨current, checkpoint⟩) boundaryOk held headStored checkpointOk pulledReach
    pulledLater
  have epochBoundaryOk : ∀ slot : Slot, slot.toNat / preset.SLOTS_PER_EPOCH.toNat ≤
      current.toNat → (∀ next ∈ config.nextFork fork,
      slot.toNat < next.2.toNat * preset.SLOTS_PER_EPOCH.toNat) :=
    epochBefore current epochOk
  obtain ⟨tail⟩ := toPulled.2
    (epochBoundaryOk pulled.slot (by rw [← getCurrentEpoch_toNat, pulledEpoch]))
  exact ⟨pulledEpoch, epochBoundaryOk, boundary, boundaryOk, ancLe, middle, lookOk,
    run_of_held forward heldBefore held, ⟨tail⟩⟩

/-- A boundary state within the hysteresis bands reaches the pulled-up head state.

The call is read in an honest store at a step where its own clock reads at most the time. -/
private theorem call_runs_direct
    (x : Framework.RealStsMulticastMultisetLog.Exec
      (honestNode config .bls sources anchorState anchorBlock assignment genesisTimeMs anchor))
    {limit : ℕ} {horizon : Epoch}
    (anchored : getForkchoiceStore config anchorState anchorBlock = .ok anchor)
    (anchorSlot : anchorBlock.slot = anchorState.slot)
    (positive : 0 < preset.SLOTS_PER_EPOCH.toNat)
    {g : ForkedBeaconState preset} (genesis : Genesis config .bls g)
    (history : Run config .bls g ⟨fork, anchorState⟩)
    (altair : .altair ≤ fork)
    (window : ∀ next ∈ config.nextFork fork, horizon.toNat < next.2.toNat)
    (bounded : HonestStoreEpochsBounded x horizon limit)
    (bands : preset.IncrementWithinUpwardBand)
    (caps : CapOrder preset) (activation : ActivationWithinMaxEffective preset)
    {u : ValidatorIndex} {n : ℕ} {lu : Framework.RealStsMulticastMultisetLog.Local _ _ _}
    (callerKnown : (x.cfg n).nodes u = some lu) {tu : ℕ}
    (callerClock : (x.cfg n).clock u = some tu) (callTime : tu ≤ limit)
    {head : Root} {pulled anc : BeaconState preset fork} {target : Checkpoint}
    (pulledOk : lu.st.state.getPulledUpHeadState config head = .ok pulled)
    (targetOk : lu.st.state.getCurrentTarget config head = .ok target)
    (held : lu.st.state.blockStates[target.root]? = some anc) :
    getCurrentEpoch pulled = target.epoch ∧
      (∀ slot : Slot, slot.toNat / preset.SLOTS_PER_EPOCH.toNat ≤ target.epoch.toNat →
        (∀ next ∈ config.nextFork fork,
          slot.toNat < next.2.toNat * preset.SLOTS_PER_EPOCH.toNat)) ∧
      ∃ start : Slot, computeStartSlotAtEpoch preset target.epoch = .ok start ∧ anc.slot ≤ start ∧
      ∃ boundary middle : BeaconState preset fork,
        lookaheadState config .bls anc start = .ok middle ∧ middle.slot = start ∧
        boundary.slot = start ∧ Hysteresis boundary ∧
        Nonempty (Run config .bls g ⟨fork, boundary⟩) ∧
        (∀ electra : .pectra ≤ fork,
          middle.pendingPartialWithdrawals electra = anc.pendingPartialWithdrawals electra) ∧
        ∃ (edge : Run config .bls ⟨fork, boundary⟩ ⟨fork, middle⟩)
          (tail : Run config .bls ⟨fork, middle⟩ ⟨fork, pulled⟩),
          edge.blockCount ≤ 1 ∧
          edge.blockCount + tail.blockCount ≤
            pulled.slot.toNat - target.epoch.toNat * preset.SLOTS_PER_EPOCH.toNat + 1 := by
  obtain ⟨pulledEpoch, epochBoundaryOk, boundary, boundaryOk, ancLe, middle, lookOk, ⟨ancRun⟩,
    ⟨tail⟩⟩ := call_lookahead_run_direct x anchored anchorSlot positive window bounded
      callerKnown callerClock callTime pulledOk targetOk held
  have boundaryNat := (computeStartSlotAtEpoch_ok_iff.mp boundaryOk).2
  have atStart : boundary % preset.SLOTS_PER_EPOCH = 0 := by
    apply UInt64.toNat_inj.mp
    rw [UInt64.toNat_mod, boundaryNat, Nat.mul_mod_left, UInt64.toNat_zero]
  have boundaryBefore :=
    epochBoundaryOk boundary (by rw [boundaryNat, Nat.mul_div_cancel _ positive])
  obtain ⟨middleBoundary, start, startSlot, banded, first, edge, single, queue⟩ :=
    boundary_of_lookahead genesis history altair bands caps activation atStart
      boundaryBefore ancRun ancLe lookOk
  have counted := (edge.append tail).blocks_le_slots (a := boundary.toNat)
    (b := pulled.slot.toNat) (by rw [startSlot]) (Nat.le_refl _)
  rw [Run.blockCount_append, boundaryNat] at counted
  exact ⟨pulledEpoch, epochBoundaryOk, boundary, boundaryOk, ancLe, start, middle, lookOk,
    middleBoundary, startSlot, banded, first, queue, edge, tail, single, counted⟩

/-- The runs of a call, from one state at the start of its target's epoch.

The call and the receiver are read in honest stores at steps where their clocks are within the time.

Honest stores read at such steps must agree on the blocks they both hold. -/
private theorem runs_of_call_direct
    (x : Framework.RealStsMulticastMultisetLog.Exec
      (honestNode config .bls sources anchorState anchorBlock assignment genesisTimeMs anchor))
    {limit : ℕ} {horizon : Epoch}
    (anchored : getForkchoiceStore config anchorState anchorBlock = .ok anchor)
    (anchorSlot : anchorBlock.slot = anchorState.slot)
    (slots : 0 < config.SLOT_DURATION_MS) (positive : 0 < preset.SLOTS_PER_EPOCH.toNat)
    {g : ForkedBeaconState preset} (genesis : Genesis config .bls g)
    (history : Run config .bls g ⟨fork, anchorState⟩)
    (altair : .altair ≤ fork)
    (window : ∀ next ∈ config.nextFork fork, horizon.toNat < next.2.toNat)
    (bounded : HonestStoreEpochsBounded x horizon limit)
    (agree : ∀ a b i j la lb ta tb, (x.cfg i).nodes a = some la → (x.cfg i).clock a = some ta →
      ta ≤ limit → (x.cfg j).nodes b = some lb → (x.cfg j).clock b = some tb → tb ≤ limit →
      ∀ (r : Root) (left right : BeaconBlock preset fork),
      la.st.state.blocks[r]? = some left → lb.st.state.blocks[r]? = some right → left = right)
    (bands : preset.IncrementWithinUpwardBand)
    (caps : CapOrder preset) (activation : ActivationWithinMaxEffective preset)
    {u : ValidatorIndex} {n : ℕ} {lu : Framework.RealStsMulticastMultisetLog.Local _ _ _}
    (callerKnown : (x.cfg n).nodes u = some lu) {tu : ℕ}
    (callerClock : (x.cfg n).clock u = some tu) (callTime : tu ≤ limit)
    {head : Root} {pulled anc : BeaconState preset fork} {target : Checkpoint}
    -- The call is the pulled-up head state and the current target of an honest store.
    (pulledOk : lu.st.state.getPulledUpHeadState config head = .ok pulled)
    (targetOk : lu.st.state.getCurrentTarget config head = .ok target)
    (held : lu.st.state.blockStates[target.root]? = some anc)
    {w : ValidatorIndex} {k : ℕ} {lw : Framework.RealStsMulticastMultisetLog.Local _ _ _}
    (receiverKnown : (x.cfg k).nodes w = some lw) {tw : ℕ}
    (receiverClock : (x.cfg k).clock w = some tw) (receiveTime : tw ≤ limit)
    -- The receiver state is on the chain of a block of another honest store.
    {root : Root} {rootState state : BeaconState preset fork}
    (stored : lw.st.state.blockStates[root]? = some rootState)
    -- The checkpoint block of that chain for the target's epoch is the target.
    (read : lw.st.state.getCheckpointBlock root target.epoch = .ok target.root)
    (reach : state = rootState ∨ ∃ slot, processSlots config .bls rootState slot = .ok state)
    (later : target.epoch ≤ getCurrentEpoch state) (inside : getCurrentEpoch state ≤ horizon) :
    getCurrentEpoch pulled = target.epoch ∧
      -- The boundary state is at the start of the target's epoch, and genesis reaches it.
      ∃ boundary middle : BeaconState preset fork,
        getCurrentEpoch boundary = target.epoch ∧ getCurrentEpoch middle = target.epoch ∧
        -- The boundary state is right after the epoch transition.
        --
        -- So the bands of hysteresis hold there.
        Hysteresis boundary ∧ Nonempty (Run config .bls g ⟨fork, boundary⟩) ∧
        -- A middle state at the same slot holds the queue of partial withdrawals.
        --
        -- That queue is the one of the target block.
        (∀ electra : .pectra ≤ fork,
          middle.pendingPartialWithdrawals electra = anc.pendingPartialWithdrawals electra) ∧
        -- From the middle state, runs reach the pulled-up head state and the receiver state.
        ∃ (edge : Run config .bls ⟨fork, boundary⟩ ⟨fork, middle⟩)
          (tail : Run config .bls ⟨fork, middle⟩ ⟨fork, pulled⟩),
          -- At most one block lies between the boundary state and the middle state.
          --
          -- It is the target block itself, when that block is at the start of the epoch.
          edge.blockCount ≤ 1 ∧
          -- After the boundary state, at most one block per slot leads to the pulled-up head state.
          edge.blockCount + tail.blockCount ≤
            pulled.slot.toNat - target.epoch.toNat * preset.SLOTS_PER_EPOCH.toNat + 1 ∧
          Nonempty (Run config .bls ⟨fork, middle⟩ ⟨fork, state⟩) ∧
          -- The anchor state runs on to the middle state.
          Nonempty (Run config .bls ⟨fork, anchorState⟩ ⟨fork, middle⟩) := by
  obtain ⟨pulledEpoch, epochBefore, start', startOk, -, boundary, middle, lookOk, middleSlot,
    boundarySlot, banded, first, queue, edge, tail, single, counted⟩ :=
    call_runs_direct x anchored anchorSlot positive genesis history altair window bounded
      bands caps activation callerKnown callerClock callTime pulledOk targetOk held
  have startNat := (computeStartSlotAtEpoch_ok_iff.mp startOk).2
  have epochAt {s : BeaconState preset fork} (atSlot : s.slot = start') :
      getCurrentEpoch s = target.epoch := by
    simp only [getCurrentEpoch, atSlot]
    exact computeEpochAtSlot_computeStartSlotAtEpoch (UInt64.lt_iff_toNat_lt.mpr positive) startOk
  -- The receiver holds the same target state, and its state runs on from the middle state.
  have forward := (forwardReachableWith_direct x (anchorState := anchorState)
    (anchorBlock := anchorBlock) (fun _ => Store.ForwardReachableWith.anchor anchored) k w lw
      receiverKnown).1
  obtain ⟨-, aBlockW, -, aFoundW, -, -⟩ := Store.isAncestor_of_getCheckpointBlock read
  obtain ⟨ancW, heldW, -⟩ := forward.reachable.blockStatesFromParents aFoundW
  obtain rfl : anc = ancW := blockStates_eq_direct x anchored rfl rfl callerKnown receiverKnown
    (agree u w n k lu lw tu tw callerKnown callerClock callTime receiverKnown receiverClock
      receiveTime) held heldW
  have stateLater : start' ≤ state.slot := by
    have := UInt64.le_iff_toNat_le.mp later
    rw [getCurrentEpoch_toNat] at this
    rw [UInt64.le_iff_toNat_le, startNat]
    exact (Nat.le_div_iff_mul_le positive).mp this
  obtain ⟨middle', lookOk', toState⟩ :=
    lookahead_runsTo anchorSlot forward startOk heldW stored read reach stateLater
  obtain rfl : middle = middle' := Except.ok.inj (lookOk.symm.trans lookOk')
  obtain ⟨toStateRun⟩ := toState.2 (beforeFork_of_epoch window positive
    (by rw [← getCurrentEpoch_toNat]; exact UInt64.le_iff_toNat_le.mp inside))
  -- The anchor state runs on to the target state, and on to the middle state by slots.
  obtain ⟨-, heldBeforeW⟩ := held_beforeFork window positive slots anchorSlot
    forward.forwardReachable
    (fun epoch ok => bounded w k lw tw receiverKnown receiverClock receiveTime epoch ok)
  obtain ⟨ancRun⟩ := run_of_held forward heldBeforeW heldW
  have middleBefore : (∀ next ∈ config.nextFork fork,
      middle.slot.toNat < next.2.toNat * preset.SLOTS_PER_EPOCH.toNat) :=
    epochBefore _ (by rw [middleSlot, startNat, Nat.mul_div_cancel _ positive])
  obtain ⟨ancToMiddle⟩ :=
    (RunsTo.ofReach (checks := .bls) (reach_of_lookahead lookOk)).2 middleBefore
  exact ⟨pulledEpoch, boundary, middle, epochAt boundarySlot, epochAt middleSlot, banded, first,
    queue, edge, tail, single, counted, ⟨toStateRun⟩, ⟨ancRun.append ancToMiddle⟩⟩

/-- The runs and epochs of the pin's setting, for one call and one counting state.

Both are read in honest stores at steps where their clocks are in time; any fork is allowed.

Genesis reaches the finalized block's state `fin`, and `fin` a split state at or after its epoch.

From the split state, runs reach the pulled-up head state and the counting state. -/
theorem setting_runs_of_call_direct
    (x : Framework.RealStsMulticastMultisetLog.Exec
      (honestNode config .bls sources anchorState anchorBlock assignment genesisTimeMs anchor))
    {limit : ℕ} {horizon : Epoch}
    (anchored : getForkchoiceStore config anchorState anchorBlock = .ok anchor)
    (anchorSlot : anchorBlock.slot = anchorState.slot)
    (positive : 0 < preset.SLOTS_PER_EPOCH.toNat)
    {g : ForkedBeaconState preset} (genesis : Genesis config .bls g)
    (history : Run config .bls g ⟨fork, anchorState⟩)
    (window : ∀ next ∈ config.nextFork fork, horizon.toNat < next.2.toNat)
    (bounded : HonestStoreEpochsBounded x horizon limit)
    {u : ValidatorIndex} {n : ℕ} {lu : Framework.RealStsMulticastMultisetLog.Local _ _ _}
    (callerKnown : (x.cfg n).nodes u = some lu) {tu : ℕ}
    (callerClock : (x.cfg n).clock u = some tu) (callTime : tu ≤ limit)
    {head : Root} {pulled anc fin : BeaconState preset fork} {target : Checkpoint}
    (pulledOk : lu.st.state.getPulledUpHeadState config head = .ok pulled)
    (targetOk : lu.st.state.getCurrentTarget config head = .ok target)
    (held : lu.st.state.blockStates[target.root]? = some anc)
    (finHeld : getCurrentEpoch anchorState < anc.finalizedCheckpoint.epoch →
      lu.st.state.blockStates[anc.finalizedCheckpoint.root]? = some fin)
    (finAnchor : anc.finalizedCheckpoint.epoch ≤ getCurrentEpoch anchorState → fin = anchorState)
    (ancRead : getCurrentEpoch anchorState < anc.finalizedCheckpoint.epoch →
      lu.st.state.getCheckpointBlock target.root anc.finalizedCheckpoint.epoch =
        .ok anc.finalizedCheckpoint.root)
    {w : ValidatorIndex} {k : ℕ} {lw : Framework.RealStsMulticastMultisetLog.Local _ _ _}
    (receiverKnown : (x.cfg k).nodes w = some lw) {tw : ℕ}
    (receiverClock : (x.cfg k).clock w = some tw) (receiveTime : tw ≤ limit)
    (agree : ∀ (r : Root) (left right : BeaconBlock preset fork),
      lu.st.state.blocks[r]? = some left → lw.st.state.blocks[r]? = some right → left = right)
    {root : Root} {rootState counted : BeaconState preset fork}
    (stored : lw.st.state.blockStates[root]? = some rootState)
    (reach : counted = rootState ∨ ∃ slot, processSlots config .bls rootState slot = .ok counted)
    (finRead : getCurrentEpoch anchorState < anc.finalizedCheckpoint.epoch →
      lw.st.state.getCheckpointBlock root anc.finalizedCheckpoint.epoch =
        .ok anc.finalizedCheckpoint.root)
    (later : target.epoch ≤ getCurrentEpoch counted) (inside : getCurrentEpoch counted ≤ horizon) :
    getCurrentEpoch pulled = target.epoch ∧
      ∃ split : BeaconState preset fork,
        Nonempty (Run config .bls g ⟨fork, fin⟩) ∧
        Nonempty (Run config .bls ⟨fork, fin⟩ ⟨fork, split⟩) ∧
        Nonempty (Run config .bls ⟨fork, split⟩ ⟨fork, pulled⟩) ∧
        Nonempty (Run config .bls ⟨fork, split⟩ ⟨fork, counted⟩) ∧
        anc.finalizedCheckpoint.epoch ≤ getCurrentEpoch split ∧
        getCurrentEpoch pulled ≤ getCurrentEpoch counted := by
  obtain ⟨sound, -, -⟩ := DirectSafety.run_justified_separated history genesis
  have slots := slotDuration_pos_of_target targetOk
  have forwardU := (forwardReachableWith_direct x (anchorState := anchorState)
    (anchorBlock := anchorBlock) (fun _ => Store.ForwardReachableWith.anchor anchored) n u lu
      callerKnown).1
  have forwardW := (forwardReachableWith_direct x (anchorState := anchorState)
    (anchorBlock := anchorBlock) (fun _ => Store.ForwardReachableWith.anchor anchored) k w lw
      receiverKnown).1
  obtain ⟨-, heldBefore⟩ := held_beforeFork window positive slots anchorSlot
    forwardU.forwardReachable
    (fun epoch ok => bounded u n lu tu callerKnown callerClock callTime epoch ok)
  obtain ⟨-, heldBeforeW⟩ := held_beforeFork window positive slots anchorSlot
    forwardW.forwardReachable
    (fun epoch ok => bounded w k lw tw receiverKnown receiverClock receiveTime epoch ok)
  -- The target's lookahead reaches the pulled-up state on the caller's branch.
  obtain ⟨pulledEpoch, epochBefore, startE, startEOk, ancLe, middleE, lookE, ⟨ancRun⟩, ⟨tailM⟩⟩ :=
    call_lookahead_run_direct x anchored anchorSlot positive window bounded callerKnown
      callerClock callTime pulledOk targetOk held
  have middleSlot := lookaheadState_slot ancLe lookE
  have startENat := (computeStartSlotAtEpoch_ok_iff.mp startEOk).2
  have epochAt {s : BeaconState preset fork} {epoch : Epoch} {slot : Slot}
      (startOk : computeStartSlotAtEpoch preset epoch = .ok slot) (atSlot : s.slot = slot) :
      getCurrentEpoch s = epoch := by
    simp only [getCurrentEpoch, atSlot]
    exact computeEpochAtSlot_computeStartSlotAtEpoch (UInt64.lt_iff_toNat_lt.mpr positive) startOk
  have middleBefore : (∀ next ∈ config.nextFork fork,
      middleE.slot.toNat < next.2.toNat * preset.SLOTS_PER_EPOCH.toNat) :=
    epochBefore _ (by rw [middleSlot, startENat, Nat.mul_div_cancel _ positive])
  have countedBefore : (∀ next ∈ config.nextFork fork,
      counted.slot.toNat < next.2.toNat * preset.SLOTS_PER_EPOCH.toNat) :=
    beforeFork_of_epoch window positive
      (by rw [← getCurrentEpoch_toNat]; exact UInt64.le_iff_toNat_le.mp inside)
  have countedLater := UInt64.le_iff_toNat_le.mp later
  rw [getCurrentEpoch_toNat] at countedLater
  have ancReach := reach_of_lookahead lookE
  refine ⟨pulledEpoch, ?_⟩
  -- The split state, with its runs from genesis through `fin` to the middle and counted states.
  --
  -- Once finality has passed the anchor, it is the lookahead of `fin` to its epoch's start.
  --
  -- The counting state's chain reads the same finalized checkpoint, so it has the same split.
  --
  -- Before finality has passed the anchor, the split state is the anchor state.
  suffices runs : ∃ split : BeaconState preset fork,
      Nonempty (Run config .bls g ⟨fork, fin⟩) ∧
      Nonempty (Run config .bls ⟨fork, fin⟩ ⟨fork, split⟩) ∧
      Nonempty (Run config .bls ⟨fork, split⟩ ⟨fork, middleE⟩) ∧
      Nonempty (Run config .bls ⟨fork, split⟩ ⟨fork, counted⟩) ∧
      anc.finalizedCheckpoint.epoch ≤ getCurrentEpoch split by
    obtain ⟨split, toFin, fromFin, ⟨toMiddle⟩, toCounted, finalizedLe⟩ := runs
    have toPulled := toMiddle.append tailM
    exact ⟨split, toFin, fromFin, ⟨toPulled⟩, toCounted, finalizedLe, pulledEpoch ▸ later⟩
  by_cases passed : getCurrentEpoch anchorState < anc.finalizedCheckpoint.epoch
  · -- After the anchor: the split is the finalized block's state at the start of its epoch.
    have finStored := finHeld passed
    obtain ⟨startF, fBlock, startFOk, fFound, fLe, -⟩ :=
      Store.isAncestor_of_getCheckpointBlock (ancRead passed)
    have startFNat := (computeStartSlotAtEpoch_ok_iff.mp startFOk).2
    have finSlot : fin.slot = fBlock.slot :=
      forwardU.reachable.blockState_slot_eq anchorSlot fFound finStored
    -- The finalized epoch is at most the target's: the target block's state settled it.
    have ancHolds := (forwardU.reachable.ordered sound).2 held
    have settled := UInt64.le_iff_toNat_le.mp (UInt64.le_trans
      (Store.finalized_le_currentJustified ancHolds.ordered)
      (UInt64.le_trans ancHolds.settled (getPreviousEpoch_le _)))
    have ancEpoch : (getCurrentEpoch anc).toNat ≤ target.epoch.toNat := by
      rw [getCurrentEpoch_toNat]
      have := UInt64.le_iff_toNat_le.mp ancLe
      rw [startENat] at this
      exact Nat.div_le_of_le_mul (by rw [Nat.mul_comm]; exact this)
    have finalizedLe : startF.toNat ≤ startE.toNat := by
      rw [startFNat, startENat]
      exact Nat.mul_le_mul_right _ (by omega)
    obtain ⟨split, lookF, toMiddleE⟩ := lookahead_runsTo anchorSlot forwardU
      startFOk finStored held (ancRead passed) ancReach
      (by rw [middleSlot, UInt64.le_iff_toNat_le]; exact finalizedLe)
    -- The receiver holds the same finalized block's state, and so the same split state.
    obtain ⟨-, fBlockW, -, fFoundW, -, -⟩ := Store.isAncestor_of_getCheckpointBlock
      (finRead passed)
    obtain ⟨finW, finStoredW, -⟩ := forwardW.reachable.blockStatesFromParents fFoundW
    obtain rfl : fin = finW := blockStates_eq_direct x anchored rfl rfl callerKnown
      receiverKnown agree finStored finStoredW
    obtain ⟨split', lookF', toCounted⟩ := lookahead_runsTo anchorSlot forwardW
      startFOk finStoredW stored (finRead passed) reach
      (by
        rw [UInt64.le_iff_toNat_le, startFNat]
        exact (Nat.le_div_iff_mul_le positive).mp (by omega))
    obtain rfl : split = split' := Except.ok.inj (lookF.symm.trans lookF')
    -- The split state is at the start of the finalized epoch.
    have splitSlot := lookaheadState_slot (finSlot ▸ fLe) lookF
    have startFBefore :=
      epochBefore startF (by rw [startFNat, Nat.mul_div_cancel _ positive]; omega)
    obtain ⟨finRun⟩ := run_of_held forwardU heldBefore finStored
    obtain ⟨fromFin⟩ := (RunsTo.ofReach (checks := .bls) (reach_of_lookahead lookF)).2
      (splitSlot ▸ startFBefore)
    obtain ⟨toMiddle⟩ := toMiddleE.2 middleBefore
    obtain ⟨tailS⟩ := toCounted.2 countedBefore
    exact ⟨split, ⟨history.append finRun⟩, ⟨fromFin⟩, ⟨toMiddle⟩, ⟨tailS⟩,
      UInt64.le_of_eq (epochAt startFOk splitSlot).symm⟩
  · -- Before finality passes the anchor: the split is the anchor state itself.
    obtain rfl := finAnchor (UInt64.not_lt.mp passed)
    obtain ⟨ancToMiddle⟩ := (RunsTo.ofReach (checks := .bls) ancReach).2 middleBefore
    obtain ⟨rootRun⟩ := run_of_held forwardW heldBeforeW stored
    obtain ⟨rootToCounted⟩ := (RunsTo.ofReach (checks := .bls) reach).2 countedBefore
    exact ⟨fin, ⟨history⟩, ⟨.nil⟩, ⟨ancRun.append ancToMiddle⟩, ⟨rootRun.append rootToCounted⟩,
      UInt64.not_lt.mp passed⟩

/-- The quorum of each call of an honest store drifts by at most its reserve, at every receiver.

For each call, the bound holds or two honest stores collide on a root by the time bound.

The stores are read at steps where their validators' own clocks read at most the time bound. -/
theorem quorumDriftWithin_direct
    -- The bound needs BLS checks, because the spec pulls the head state up with them.
    (x : Framework.RealStsMulticastMultisetLog.Exec
      (honestNode config .bls sources anchorState anchorBlock assignment genesisTimeMs anchor))
    {g : ForkedBeaconState preset} {horizon : Epoch} {limit : ℕ}
    -- The anchor store comes from a successful read of the fork-choice store of the anchor.
    --
    -- The anchor block is at the anchor state's slot.
    (anchored : getForkchoiceStore config anchorState anchorBlock = .ok anchor)
    (anchorSlot : anchorBlock.slot = anchorState.slot)
    -- Slots last a positive time.
    --
    -- An epoch has at least one slot.
    (slots : 0 < config.SLOT_DURATION_MS) (positive : 0 < preset.SLOTS_PER_EPOCH.toNat)
    -- The anchor state is reached by a run with BLS checks from a genesis built from deposits.
    (genesis : Genesis config .bls g) (history : Run config .bls g ⟨fork, anchorState⟩)
    -- From Gloas, an assumption on the anchor and the horizon.
    --
    -- Up to the horizon, the anchor's registry has room for an epoch of pending deposits per epoch.
    --
    -- Before Gloas it says nothing.
    (room : .glamsterdam ≤ fork → AnchorRegistryRoom preset anchorState horizon)
    -- An assumption on the run: its fork is Altair or later.
    --
    -- The bounds read the epoch transition from Altair on.
    (altair : .altair ≤ fork)
    -- An assumption on the run: the stores stay before the next fork through the horizon.
    --
    -- It keeps every run inside one fork, and says nothing about a run that crosses a fork.
    (forkWindow : ∀ next ∈ config.nextFork fork, horizon.toNat < next.2.toNat)
    -- An assumption on the run: every honest store's current epoch stays within the horizon.
    --
    -- It ties the horizon to the time bound, and says nothing about stores past it.
    (bounded : HonestStoreEpochsBounded x horizon limit)
    -- The seed lookahead covers at least one epoch.
    --
    -- So activity in the next epoch is fixed in the current.
    (maxLookahead : 1 ≤ preset.MAX_SEED_LOOKAHEAD.toNat)
    -- The preset keeps the bands of hysteresis.
    (bands : preset.IncrementWithinUpwardBand)
    -- The withdrawal delay is at least one epoch.
    (withdrawDelay : 1 ≤ config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    -- The caps are ordered, and the activation balance is at most the largest before Electra.
    (caps : CapOrder preset) (activation : ActivationWithinMaxEffective preset) :
    QuorumDriftWithin x horizon limit := by
  intro u n lu tu head pulled anc target callerKnown callerClock callTime pulledOk targetOk held
    w k lw tw root rootState state receiverKnown receiverClock receiveTime stored read reach
    later near inside voters total pulledTotal voting totalOk pulledTotalOk
  rcases blocksAgree_or_collision_direct x limit with agree | collision
  swap
  · exact .inr collision
  left
  obtain ⟨pulledEpoch, boundary, middle, boundaryEpoch, middleEpoch, banded, ⟨toBoundary⟩,
    queue, edge, tail, single, counted, ⟨toState⟩, ⟨toMiddle⟩⟩ :=
    runs_of_call_direct x anchored anchorSlot slots positive genesis history altair
      forkWindow bounded agree bands caps activation callerKnown callerClock callTime pulledOk
      targetOk held receiverKnown receiverClock receiveTime stored read reach later inside
  -- The counting state ends a run from the anchor within the horizon, so its registry fits.
  have within := Run.registryWithinLimit_of_room (toMiddle.append toState) inside room
  rw [← pulledEpoch] at counted later near
  exact quorumDrift_le_quorumReserve genesis toBoundary edge tail toState within altair bands
    withdrawDelay caps maxLookahead banded single counted queue
    (middleEpoch.trans boundaryEpoch.symm) (pulledEpoch.trans boundaryEpoch.symm) later near
    voting totalOk pulledTotalOk

/-! ## The source of a call in a receiver -/

/-- A block at or above a call's parent reads the call's source block, or honest stores collide.

So does the source's block itself, in a receiver that holds the parent.

The caller and the receiver are read at steps where their own clocks read at most the time. -/
theorem getCheckpointBlock_of_aboveParent_direct
    (x : Framework.RealStsMulticastMultisetLog.Exec
      (honestNode config checks sources anchorState anchorBlock assignment genesisTimeMs anchor))
    (anchored : getForkchoiceStore config anchorState anchorBlock = .ok anchor)
    (anchorSlot : anchorBlock.slot = anchorState.slot)
    (positive : 0 < preset.SLOTS_PER_EPOCH.toNat)
    {last : ℕ} {u w : ValidatorIndex} {n k : ℕ}
    {lu lw : Framework.RealStsMulticastMultisetLog.Local _ _ _}
    (callerKnown : (x.cfg n).nodes u = some lu) (receiverKnown : (x.cfg k).nodes w = some lw)
    {tu tw : ℕ} (callerClock : (x.cfg n).clock u = some tu)
    (receiverClock : (x.cfg k).clock w = some tw)
    (callTime : tu ≤ last) (receiveTime : tw ≤ last)
    -- The call's source is a checkpoint on the parent's chain, and the receiver holds the parent.
    {checkpoint : Checkpoint} {parentRoot top : Root} {parent : BeaconBlock preset fork}
    (onChain : SourceOnParentChain lu.st.state checkpoint parentRoot parent)
    (receiverParent : lw.st.state.blocks[parentRoot]? = some parent)
    -- In the receiver's store, the block is the parent or descends from it, or is the source's.
    (placed : lw.st.state.isAncestor ⟨top, .pending⟩ ⟨parentRoot, .pending⟩ =
      .ok true ∨ top = checkpoint.root) :
    lw.st.state.getCheckpointBlock top checkpoint.epoch = .ok checkpoint.root ∨
      HonestCollision x last := by
  rcases blocksAgree_or_collision_direct x last with agree | collision
  swap
  · exact .inr collision
  left
  have same := agree u w n k lu lw tu tw callerKnown callerClock callTime receiverKnown
    receiverClock receiveTime
  have reachedU := (reachable_direct x (fun _ => Store.Reachable.anchor anchored) n u lu
    callerKnown).1
  have reachedW := (reachable_direct x (fun _ => Store.Reachable.anchor anchored) k w lw
    receiverKnown).1
  obtain ⟨parentLow, -, callerRead⟩ := onChain
  -- The caller's checkpoint block, at or before the first slot of the source's epoch.
  obtain ⟨boundary, checkpointBlock, boundaryOk, checkpointFound, checkpointLe, -⟩ :=
    Store.isAncestor_of_getCheckpointBlock callerRead
  -- The receiver's parent reads the source's block as the caller's does.
  have aboveAnchor : anchorBlock.slot ≤ boundary :=
    UInt64.le_trans (reachedU.anchorSlot_le (UInt64.le_of_eq anchorSlot)
      checkpointFound) checkpointLe
  have receiverRead := Store.getCheckpointBlock_of_same_blocks reachedW same
    boundaryOk aboveAnchor ⟨parent, receiverParent⟩ callerRead
  rcases placed with above | rfl
  · -- A block above the parent walks through the parent's node at the source's boundary.
    exact Store.getCheckpointBlock_of_isAncestor receiverParent above boundaryOk
      (computeStartSlotAtEpoch_le_of_epoch_le boundaryOk parentLow) receiverRead
  · -- The source's block is the last block of its own chain by the boundary.
    obtain ⟨-, -, -, self⟩ := Store.getCheckpointBlock_self positive receiverRead
    exact self

/-- A call's current target reads the call's source block in a receiver, or honest stores collide.

The call's head descends from the parent, whose chain reads the source's block.

The target is the head's block at an epoch not before the source's, so it reads that block too.

The caller and the receiver are read at steps where their own clocks read at most the time. -/
theorem getCheckpointBlock_of_currentTarget_direct
    (x : Framework.RealStsMulticastMultisetLog.Exec
      (honestNode config checks sources anchorState anchorBlock assignment genesisTimeMs anchor))
    (anchored : getForkchoiceStore config anchorState anchorBlock = .ok anchor)
    (anchorSlot : anchorBlock.slot = anchorState.slot)
    {last : ℕ} {u w : ValidatorIndex} {n k : ℕ}
    {lu lw : Framework.RealStsMulticastMultisetLog.Local _ _ _}
    (callerKnown : (x.cfg n).nodes u = some lu) (receiverKnown : (x.cfg k).nodes w = some lw)
    {tu tw : ℕ} (callerClock : (x.cfg n).clock u = some tu)
    (receiverClock : (x.cfg k).clock w = some tw)
    (callTime : tu ≤ last) (receiveTime : tw ≤ last)
    -- The call's source is a checkpoint on the parent's chain, and the caller holds the parent.
    {checkpoint : Checkpoint} {parentRoot head : Root} {parent : BeaconBlock preset fork}
    (onChain : SourceOnParentChain lu.st.state checkpoint parentRoot parent)
    (callerParent : lu.st.state.blocks[parentRoot]? = some parent)
    -- The call's head descends from the parent, and its current target is not before the source.
    (descends : lu.st.state.isAncestor ⟨head, .pending⟩ ⟨parentRoot, .pending⟩ = .ok true)
    {target : Checkpoint}
    (targetOk : lu.st.state.getCurrentTarget config head = .ok target)
    (ordered : checkpoint.epoch ≤ target.epoch)
    -- The receiver holds the target's block.
    {block : BeaconBlock preset fork}
    (held : lw.st.state.blocks[target.root]? = some block) :
    lw.st.state.getCheckpointBlock target.root checkpoint.epoch = .ok checkpoint.root ∨
      HonestCollision x last := by
  rcases blocksAgree_or_collision_direct x last with agree | collision
  swap
  · exact .inr collision
  left
  have same := agree u w n k lu lw tu tw callerKnown callerClock callTime receiverKnown
    receiverClock receiveTime
  have reachedU := (reachable_direct x (fun _ => Store.Reachable.anchor anchored) n u lu
    callerKnown).1
  have reachedW := (reachable_direct x (fun _ => Store.Reachable.anchor anchored) k w lw
    receiverKnown).1
  obtain ⟨parentLow, -, callerRead⟩ := onChain
  -- The caller's checkpoint block, at or before the first slot of the source's epoch.
  obtain ⟨boundary, checkpointBlock, boundaryOk, checkpointFound, checkpointLe, -⟩ :=
    Store.isAncestor_of_getCheckpointBlock callerRead
  have aboveAnchor : anchorBlock.slot ≤ boundary :=
    UInt64.le_trans (reachedU.anchorSlot_le (UInt64.le_of_eq anchorSlot)
      checkpointFound) checkpointLe
  -- The head walks through the parent's node at the source's boundary.
  have headRead := Store.getCheckpointBlock_of_isAncestor callerParent descends boundaryOk
    (computeStartSlotAtEpoch_le_of_epoch_le boundaryOk parentLow) callerRead
  -- The target is the head's block at its epoch, which is at or after the source's.
  obtain ⟨epoch, targetRoot, -, targetRead, rfl⟩ := Store.getCurrentTarget_eq_ok_iff.mp targetOk
  have targetCallerRead :
      lu.st.state.getCheckpointBlock targetRoot checkpoint.epoch = .ok checkpoint.root := by
    rw [← Store.getCheckpointBlock_trans targetRead ordered]
    exact headRead
  exact Store.getCheckpointBlock_of_same_blocks reachedW same boundaryOk aboveAnchor
    ⟨block, held⟩ targetCallerRead

/-- A near receiver's justified state follows a call's source, or two honest stores collide.

It assumes that the receiver's justified block reads the source's block on its chain.

The caller and the receiver are read at steps where their own clocks read at most the time. -/
theorem justifiedRun_of_sourceOnParentChain_direct
    (x : Framework.RealStsMulticastMultisetLog.Exec
      (honestNode config checks sources anchorState anchorBlock assignment genesisTimeMs anchor))
    (anchored : getForkchoiceStore config anchorState anchorBlock = .ok anchor)
    (anchorSlot : anchorBlock.slot = anchorState.slot)
    (sound : Invariant anchorState) (slots : 0 < config.SLOT_DURATION_MS)
    (positive : 0 < preset.SLOTS_PER_EPOCH.toNat)
    (window : 2 * preset.SLOTS_PER_EPOCH.toNat ≤ preset.SLOTS_PER_HISTORICAL_ROOT.toNat)
    {last : ℕ} (nonzero : HeldBlockStateRootsNonzero x last)
    {u w : ValidatorIndex} {n k : ℕ}
    {lu lw : Framework.RealStsMulticastMultisetLog.Local _ _ _}
    (callerKnown : (x.cfg n).nodes u = some lu) (receiverKnown : (x.cfg k).nodes w = some lw)
    {tu tw : ℕ} (callerClock : (x.cfg n).clock u = some tu)
    (receiverClock : (x.cfg k).clock w = some tw)
    (callTime : tu ≤ last) (receiveTime : tw ≤ last)
    -- The call's source is a checkpoint on the parent's chain, recent for the parent.
    {checkpoint : Checkpoint} {source : BeaconState preset fork} {parentRoot : Root}
    {parent : BeaconBlock preset fork}
    (sourceOk : lu.st.state.checkpointState checkpoint = .ok source)
    (onChain : SourceOnParentChain lu.st.state checkpoint parentRoot parent)
    {state : BeaconState preset fork} {epoch : Epoch}
    (stateOk : lw.st.state.checkpointState lw.st.state.justifiedCheckpoint = .ok state)
    -- An assumption on the receiver's store: its justified block's chain reads the source's block.
    --
    -- Without it, the justified block can be an earlier ancestor of the source's block.
    --
    -- Justified on another branch, its state then follows no run from the source.
    (justifiedRead : lw.st.state.getCheckpointBlock lw.st.state.justifiedCheckpoint.root
      checkpoint.epoch = .ok checkpoint.root)
    (ordered : checkpoint.epoch ≤ lw.st.state.justifiedCheckpoint.epoch)
    -- The receiver's epoch is at most two epochs after the parent's.
    (epochOk : lw.st.state.getCurrentStoreEpoch config = .ok epoch)
    (near : epoch.toNat ≤ (computeEpochAtSlot preset parent.slot).toNat + 2)
    -- The justified epoch is before the next fork.
    (forkWindow : ∀ next ∈ config.nextFork fork,
      lw.st.state.justifiedCheckpoint.epoch.toNat < next.2.toNat) :
    -- Both states start their epochs, at most four epochs apart, and a run joins them.
    (getCurrentEpoch source = checkpoint.epoch ∧
      getCurrentEpoch state = lw.st.state.justifiedCheckpoint.epoch ∧
      (getCurrentEpoch state).toNat ≤ (getCurrentEpoch source).toNat + 4 ∧
      Nonempty (Run config checks ⟨fork, source⟩ ⟨fork, state⟩)) ∨
    HonestCollision x last := by
  rcases blocksAgree_or_collision_direct x last with agree | collision
  swap
  · exact .inr collision
  left
  have same := agree u w n k lu lw tu tw callerKnown callerClock callTime receiverKnown
    receiverClock receiveTime
  have reachedU := (reachable_direct x (fun _ => Store.Reachable.anchor anchored) n u lu
    callerKnown).1
  have reachedW := (reachable_direct x (fun _ => Store.Reachable.anchor anchored) k w lw
    receiverKnown).1
  have forward := (forwardReachableWith_direct x (anchorState := anchorState)
    (anchorBlock := anchorBlock) (fun _ => Store.ForwardReachableWith.anchor anchored) k w lw
      receiverKnown).1
  obtain ⟨-, parentHigh, callerRead⟩ := onChain
  -- The caller's checkpoint block, at or before the first slot of the source's epoch.
  obtain ⟨boundary, checkpointBlock, boundaryOk, checkpointFound, checkpointLe, -⟩ :=
    Store.isAncestor_of_getCheckpointBlock callerRead
  have aboveAnchor : anchorBlock.slot ≤ boundary :=
    UInt64.le_trans (reachedU.anchorSlot_le (UInt64.le_of_eq anchorSlot)
      checkpointFound) checkpointLe
  -- The receiver's states of the source's checkpoint block and of its justified block.
  obtain ⟨-, receiverCheckpoint, -, receiverCheckpointFound, -, -⟩ :=
    Store.isAncestor_of_getCheckpointBlock justifiedRead
  obtain ⟨base, baseFound, -, -⟩ := reachedW.blockStatesFromParents receiverCheckpointFound
  obtain ⟨justifiedBase, late, justifiedBaseFound, lateOk, stateComputed⟩ :=
    checkpointStates_fixedChecks_direct x anchored receiverKnown
      (Store.checkpointState_ok_iff.mp stateOk)
  have boundaryNat := (computeStartSlotAtEpoch_ok_iff.mp boundaryOk).2
  have lateNat := (computeStartSlotAtEpoch_ok_iff.mp lateOk).2
  have orderedNat := UInt64.le_iff_toNat_le.mp ordered
  have boundaryLeLate : boundary ≤ late := by
    rw [UInt64.le_iff_toNat_le, boundaryNat, lateNat]
    exact Nat.mul_le_mul_right _ orderedNat
  -- The justified block is at or before the first slot of the justified epoch.
  obtain ⟨justifiedBlock, justifiedFound, justifiedLe⟩ :
      ∃ block, lw.st.state.blocks[lw.st.state.justifiedCheckpoint.root]? =
        some block ∧ block.slot ≤ late := by
    have notZero := anchorState_hash_nonzero_direct anchored nonzero receiverKnown receiverClock
      receiveTime
    have fromRead {root : Root}
        (read : lw.st.state.getCheckpointBlock root lw.st.state.justifiedCheckpoint.epoch =
          .ok lw.st.state.justifiedCheckpoint.root) :
        ∃ block, lw.st.state.blocks[lw.st.state.justifiedCheckpoint.root]? =
          some block ∧ block.slot ≤ late := by
      obtain ⟨late', block, lateOk', found, le, -⟩ := Store.isAncestor_of_getCheckpointBlock read
      rw [lateOk, Except.ok.injEq] at lateOk'
      exact ⟨block, found, lateOk' ▸ le⟩
    rcases reachedW.checkpoints_known sound (UInt64.le_of_eq anchorSlot) positive
        window (checkpoint := lw.st.state.justifiedCheckpoint) (by simp) with
      ⟨-, hashed, -⟩ | ⟨later, -⟩ | zero
    · -- The anchor block is at or before the source's boundary, so before the justified one.
      obtain ⟨anchorRoot, anchorHashed, held⟩ := reachedW.anchor_known
      rw [Except.ok.inj (hashed.symm.trans anchorHashed)]
      exact ⟨anchorBlock, held, UInt64.le_trans aboveAnchor boundaryLeLate⟩
    · rcases reachedW.justified_origins _ (.inl rfl) with
        ⟨_, _, same⟩ | ⟨root, held, stored, same⟩ | ⟨root, held, pulled, stored, run, same⟩
      · rw [same] at later
        exact (UInt64.lt_irrefl _ later).elim
      · exact fromRead ((reachedW.getCheckpointBlock_of_blockState sound
          (UInt64.le_of_eq anchorSlot) positive window stored (.inl (by simp [same]))
          later).resolve_right notZero).1
      · exact fromRead ((reachedW.getCheckpointBlock_of_blockState sound
          (UInt64.le_of_eq anchorSlot) positive window stored
          (.inr ⟨pulled, run, by simp [same]⟩) later).resolve_right notZero).1
    · exact (notZero zero).elim
  have justifiedBaseSlot := reachedW.blockState_slot_eq anchorSlot justifiedFound
    justifiedBaseFound
  have stateSlot := lookaheadState_slot (justifiedBaseSlot ▸ justifiedLe) stateComputed
  have boundaryLate : boundary ≤ state.slot := stateSlot ▸ boundaryLeLate
  -- The lookahead of the source's block runs on to the justified state.
  obtain ⟨middle, middleOk, runs⟩ := lookahead_runsTo anchorSlot forward boundaryOk baseFound
    justifiedBaseFound justifiedRead (reach_of_lookahead stateComputed) boundaryLate
  -- In the caller's store, the source is the same lookahead with the same checks.
  obtain ⟨callerBase, callerSlot, callerBaseFound, callerSlotOk, sourceComputed⟩ :=
    checkpointStates_fixedChecks_direct x anchored callerKnown
      (Store.checkpointState_ok_iff.mp sourceOk)
  rw [boundaryOk, Except.ok.injEq] at callerSlotOk
  subst callerSlot
  have sameBase : callerBase = base :=
    blockStates_eq_direct x anchored rfl rfl callerKnown receiverKnown same callerBaseFound
      baseFound
  subst sameBase
  have sameSource : middle = source := Except.ok.inj (middleOk.symm.trans sourceComputed)
  subst sameSource
  -- The source is at the first slot of its epoch, and so is the justified state.
  have baseSlot := reachedU.blockState_slot_eq anchorSlot checkpointFound callerBaseFound
  have sourceSlot := lookaheadState_slot (baseSlot ▸ checkpointLe) sourceComputed
  have epochOf {s : BeaconState preset fork} {atEpoch : Epoch} {startSlot : Slot}
      (startOk : computeStartSlotAtEpoch preset atEpoch = .ok startSlot)
      (atSlot : s.slot = startSlot) :
      getCurrentEpoch s = atEpoch := by
    rw [getCurrentEpoch, atSlot]
    exact computeEpochAtSlot_computeStartSlotAtEpoch (UInt64.lt_iff_toNat_lt.mpr positive) startOk
  have sourceEpoch := epochOf boundaryOk sourceSlot
  have stateEpoch := epochOf lateOk stateSlot
  -- The justified epoch is at most the receiver's, which is at most four after the source's.
  have justifiedLeCurrent := UInt64.le_iff_toNat_le.mp
    (forward.forwardReachable.justified_epoch_le_current sound slots
      (UInt64.le_of_eq anchorSlot) epochOk).1
  refine ⟨sourceEpoch, stateEpoch, by rw [sourceEpoch, stateEpoch]; omega, runs.2 ?_⟩
  -- The justified state's slot starts an epoch before the next fork.
  intro next member
  rw [stateSlot, lateNat]
  exact Nat.mul_lt_mul_of_pos_right (forkWindow next member) positive

/-! ## The committees and the honest count of a call -/

/-- A voter for the target of the head is in the committees that the rule reads.

The store is read at a step where its validator's own clock reads at most the time.

For a stale head, whose block is two epochs or more back, the premise on stale heads gives it.

For a head with a block in the current epoch, or a block at most one epoch back, it is proved. -/
private theorem mem_window_of_target_or_stale_direct
    (x : Framework.RealStsMulticastMultisetLog.Exec
      (honestNode config checks sources anchorState anchorBlock assignment genesisTimeMs anchor))
    (anchored : getForkchoiceStore config anchorState anchorBlock = .ok anchor)
    (anchorSlot : anchorBlock.slot ≤ anchorState.slot)
    (minLookahead : 1 ≤ preset.MIN_SEED_LOOKAHEAD.toNat)
    (maxLookahead : 1 ≤ preset.MAX_SEED_LOOKAHEAD.toNat)
    (ring : preset.MIN_SEED_LOOKAHEAD.toNat + 1 < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    {limit : ℕ} (stale : StaleHeadVotersInWindow x limit)
    {w : ValidatorIndex} {k : ℕ} {lw : Framework.RealStsMulticastMultisetLog.Local _ _ _}
    (known : (x.cfg k).nodes w = some lw) {tw : ℕ} (clock : (x.cfg k).clock w = some tw)
    (bounded : tw ≤ limit)
    {head : ForkChoiceNode} {slot first lastSlot : Slot}
    {participants : Std.TreeSet ValidatorIndex} {v : ValidatorIndex}
    {attestation : Attestation preset fork}
    (headOk : lw.st.state.getHead config = .ok head)
    (slotOk : lw.st.state.getCurrentSlot config = .ok slot)
    (firstOk : computeStartSlotAtEpoch preset (computeEpochAtSlot preset slot) = .ok first)
    (lastOk : subChecked slot 1 = .ok lastSlot)
    (windowOk : lw.st.state.getCommitteesBetweenSlots head.root first lastSlot =
      .ok participants)
    (targetOk : lw.st.state.getCurrentTarget config head.root = .ok attestation.data.target)
    (origin : lw.st.state.VoteOrigin config v attestation) :
    v ∈ participants := by
  by_cases atOrAfter : ∀ headBlock : BeaconBlock preset fork,
      lw.st.state.blocks[head.root]? = some headBlock → first ≤ headBlock.slot
  · exact mem_window_of_target_direct x anchored anchorSlot minLookahead maxLookahead ring known
      slotOk firstOk lastOk windowOk targetOk origin (.inr atOrAfter)
  -- The block of the head is before the start of the epoch, so it is the block of the target.
  obtain ⟨headBlock, headFound, below⟩ : ∃ headBlock : BeaconBlock preset fork,
      lw.st.state.blocks[head.root]? = some headBlock ∧ headBlock.slot < first := by
    simp only [not_forall] at atOrAfter
    obtain ⟨headBlock, found, not_le⟩ := atOrAfter
    exact ⟨headBlock, found, UInt64.not_le.mp not_le⟩
  obtain ⟨epoch, targetRoot, epochOk, headTarget, targetEq⟩ :=
    Store.getCurrentTarget_eq_ok_iff.mp targetOk
  have epochEq : epoch = computeEpochAtSlot preset slot :=
    Store.getCurrentStoreEpoch_eq slotOk epochOk
  have rootIsHead : attestation.data.target.root = head.root := by
    rw [targetEq]
    simp only [Store.getCheckpointBlock, bind_ok_iff, mapError_ok_iff, pure, Except.pure,
      Except.ok.injEq] at headTarget
    obtain ⟨boundary, boundaryOk, ancestor, walk, rooted⟩ := headTarget
    rw [epochEq, firstOk, Except.ok.injEq] at boundaryOk
    subst boundaryOk
    rw [Store.getAncestor_of_le (node := ⟨head.root, .pending⟩) headFound (UInt64.le_of_lt below),
      Except.ok.injEq] at walk
    subst walk
    exact rooted.symm
  by_cases near : (computeEpochAtSlot preset slot).toNat ≤
      (computeEpochAtSlot preset headBlock.slot).toNat + 1
  · refine mem_window_of_target_direct x anchored anchorSlot minLookahead maxLookahead ring known
      slotOk firstOk lastOk windowOk targetOk origin (.inl ?_)
    intro rootBlock found
    rw [rootIsHead, headFound, Option.some.injEq] at found
    subst found
    exact near
  · exact stale w k lw tw known clock bounded head headBlock slot first lastSlot participants v
      attestation headOk headFound slotOk firstOk below (by omega) lastOk windowOk targetOk origin

/-- Instantiating honest count with successful support reads supplies its concrete voters.

The count is read in the store of a validator known at a step, at its own clock's reading there.

Each voter is up and honest throughout the window of the count. -/
theorem quorum_of_count_direct
    {x : Framework.RealStsMulticastMultisetLog.Exec
      (honestNode config checks sources anchorState anchorBlock assignment genesisTimeMs anchor)}
    {u : ValidatorIndex} {n margin since windowFirst windowLast : ℕ}
    {head : Root} (count : HonestTargetVotes x since windowFirst windowLast margin u n head)
    {lu : Framework.RealStsMulticastMultisetLog.Local _ _ _}
    (callerKnown : (x.cfg n).nodes u = some lu) {tu : ℕ}
    (callerClock : (x.cfg n).clock u = some tu)
    {state : BeaconState preset fork} {support : Gwei}
    (stateOk : lu.st.state.getPulledUpHeadState config head = .ok state)
    (supportOk : lu.st.state.computeHonestFfgSupportForCurrentTarget config head =
      .ok support) :
    ∃ target slot first last participants, ∃ voters : Finset ValidatorIndex,
      lu.st.state.getCurrentTarget config head = .ok target ∧
      lu.st.state.getCurrentSlot config = .ok slot ∧
      lu.st.state.getCurrentStoreEpoch config = .ok target.epoch ∧
      computeStartSlotAtEpoch preset (computeEpochAtSlot preset slot) = .ok first ∧
      subChecked slot 1 = .ok last ∧
      lu.st.state.getCommitteesBetweenSlots head first last = .ok participants ∧
      lu.st.state.getCheckpointBlock head target.epoch = .ok target.root ∧
      (∀ v ∈ voters, v ∈ UpHonest x windowFirst windowLast ∧ UpAtSlotStarts x v since windowLast ∧
        v ∈ (getActiveValidatorIndices state (getCurrentEpoch state)).toFinset ∧
        (SignsTarget x v target (x.stamp n) ∨ v ∉ participants)) ∧
      3 * support.toNat + margin ≤ 3 * stake (fun v => balanceAt state v.toNat) voters := by
  have supportRead := supportOk
  simp only [Store.computeHonestFfgSupportForCurrentTarget, bind_ok_iff, mapError_ok_iff]
    at supportRead
  obtain ⟨slot, slotOk, readState, stateRead, total, totalOk, score, scoreOk, first, firstOk,
    last, lastOk, weight, weightOk, rest⟩ := supportRead
  have stateEq := Except.ok.inj (stateRead.symm.trans stateOk)
  subst readState
  have targetScore := scoreOk
  unfold Store.getCurrentTargetScore at targetScore
  obtain ⟨target, targetOk, _⟩ := bind_ok_iff.mp targetScore
  obtain ⟨_, _, _, _, _, _, adversary, adversaryOk, _⟩ := rest
  obtain ⟨_, _, _, _, _, equivocationOk, _⟩ :=
    Store.computeAdversarialWeight_steps adversaryOk
  unfold Store.getEquivocationScore at equivocationOk
  obtain ⟨participants, participantsOk, _⟩ := bind_ok_iff.mp equivocationOk
  have epochOk : lu.st.state.getCurrentStoreEpoch config =
      .ok (computeEpochAtSlot preset slot) := by
    simp [Store.getCurrentStoreEpoch, slotOk, bind, Except.bind, pure, Except.pure]
  have targetRead := targetOk
  simp only [Store.getCurrentTarget, epochOk, Store.getCheckpointForBlock, bind_ok_iff,
    pure, Except.pure, Except.ok.injEq] at targetRead
  obtain ⟨_, rfl, root, checkpointOk, rfl⟩ := targetRead
  obtain ⟨voters, members, bound⟩ := count lu tu callerKnown callerClock state support
    ⟨computeEpochAtSlot preset slot, root⟩ slot first last participants
    stateOk supportOk targetOk slotOk firstOk lastOk participantsOk
  exact ⟨_, slot, first, last, participants, voters, targetOk,
    slotOk, epochOk, firstOk, lastOk, participantsOk, checkpointOk, members, bound⟩

/-- An accepted no-conflict test names the unrealized target or the honest set of the count.

Honest count is assumed, not established by the Boolean test.

The count is read in the store of a validator known at a step, at its own clock's reading there.

In the numerical branch, three times the voters' stake exceeds total balance plus `margin`. -/
theorem quorum_of_no_conflicting_checkpoint_direct
    {x : Framework.RealStsMulticastMultisetLog.Exec
      (honestNode config checks sources anchorState anchorBlock assignment genesisTimeMs anchor)}
    {u : ValidatorIndex} {n margin since windowFirst windowLast : ℕ}
    {head : Root} (count : HonestTargetVotes x since windowFirst windowLast margin u n head)
    {lu : Framework.RealStsMulticastMultisetLog.Local _ _ _}
    (callerKnown : (x.cfg n).nodes u = some lu) {tu : ℕ}
    (callerClock : (x.cfg n).clock u = some tu)
    (checked : lu.st.state.willNoConflictingCheckpointBeJustified config head = .ok true) :
    lu.st.state.getCurrentTarget config head = .ok lu.st.state.unrealizedJustifiedCheckpoint ∨
      ∃ state total target slot first last participants, ∃ voters : Finset ValidatorIndex,
        lu.st.state.getPulledUpHeadState config head = .ok state ∧
        getTotalActiveBalance state = .ok total ∧
        lu.st.state.getCurrentTarget config head = .ok target ∧
        lu.st.state.getCurrentSlot config = .ok slot ∧
        lu.st.state.getCurrentStoreEpoch config = .ok target.epoch ∧
        computeStartSlotAtEpoch preset (computeEpochAtSlot preset slot) = .ok first ∧
        subChecked slot 1 = .ok last ∧
        lu.st.state.getCommitteesBetweenSlots head first last = .ok participants ∧
        lu.st.state.getCheckpointBlock head target.epoch = .ok target.root ∧
        (∀ v ∈ voters, v ∈ UpHonest x windowFirst windowLast ∧ UpAtSlotStarts x v since windowLast ∧
          v ∈ (getActiveValidatorIndices state (getCurrentEpoch state)).toFinset ∧
          (SignsTarget x v target (x.stamp n) ∨ v ∉ participants)) ∧
        total.toNat + margin < 3 * stake (fun v => balanceAt state v.toNat) voters := by
  obtain ⟨target, targetOk, _⟩ := bind_ok_iff.mp checked
  rcases (Store.willNoConflictingCheckpointBeJustified_eq_ok_true_iff targetOk).mp checked with
    same | ⟨state, total, support, thrice, stateOk, totalOk, supportOk, productOk, lt⟩
  · exact .inl (same ▸ targetOk)
  · obtain ⟨target', slot, first, last, participants, voters, targetOk', slotOk, epochOk,
      firstOk, lastOk, participantsOk, checkpointOk, members, bound⟩ :=
      quorum_of_count_direct count callerKnown callerClock stateOk supportOk
    have productNat := (mulChecked_ok_iff.mp productOk).2
    have less := UInt64.lt_iff_toNat_lt.mp lt
    refine .inr ⟨state, total, target', slot, first, last, participants, voters,
      stateOk, totalOk, targetOk', slotOk, epochOk, firstOk, lastOk, participantsOk,
      checkpointOk, members, ?_⟩
    simp only [UInt64.toNat_ofNat] at productNat
    omega

/-- An accepted current-target test names the honest set of the count.

Honest count is assumed, not established by the Boolean test.

The count is read in the store of a validator known at a step, at its own clock's reading there.

Three times the voters' stake is at least twice the total active balance plus `margin`. -/
theorem quorum_of_current_target_direct
    {x : Framework.RealStsMulticastMultisetLog.Exec
      (honestNode config checks sources anchorState anchorBlock assignment genesisTimeMs anchor)}
    {u : ValidatorIndex} {n margin since windowFirst windowLast : ℕ}
    {head : Root} (count : HonestTargetVotes x since windowFirst windowLast margin u n head)
    {lu : Framework.RealStsMulticastMultisetLog.Local _ _ _}
    (callerKnown : (x.cfg n).nodes u = some lu) {tu : ℕ}
    (callerClock : (x.cfg n).clock u = some tu)
    (justified : lu.st.state.willCurrentTargetBeJustified config head = .ok true) :
    ∃ state total target slot first last participants, ∃ voters : Finset ValidatorIndex,
      lu.st.state.getPulledUpHeadState config head = .ok state ∧
      getTotalActiveBalance state = .ok total ∧
      lu.st.state.getCurrentTarget config head = .ok target ∧
      lu.st.state.getCurrentSlot config = .ok slot ∧
      lu.st.state.getCurrentStoreEpoch config = .ok target.epoch ∧
      computeStartSlotAtEpoch preset (computeEpochAtSlot preset slot) = .ok first ∧
      subChecked slot 1 = .ok last ∧
      lu.st.state.getCommitteesBetweenSlots head first last = .ok participants ∧
      lu.st.state.getCheckpointBlock head target.epoch = .ok target.root ∧
      (∀ v ∈ voters, v ∈ UpHonest x windowFirst windowLast ∧ UpAtSlotStarts x v since windowLast ∧
        v ∈ (getActiveValidatorIndices state (getCurrentEpoch state)).toFinset ∧
        (SignsTarget x v target (x.stamp n) ∨ v ∉ participants)) ∧
      2 * total.toNat + margin ≤ 3 * stake (fun v => balanceAt state v.toNat) voters := by
  obtain ⟨state, total, support, _, _, stateOk, totalOk, supportOk, -, -, -⟩ :=
    Store.willCurrentTargetBeJustified_eq_ok_true_iff.mp justified
  have twoThirds := Store.two_mul_le_three_mul_of_willCurrentTargetBeJustified stateOk totalOk
    supportOk justified
  obtain ⟨target, slot, first, last, participants, voters, targetOk, slotOk, epochOk, firstOk,
    lastOk, participantsOk, checkpointOk, members, bound⟩ :=
    quorum_of_count_direct count callerKnown callerClock stateOk supportOk
  exact ⟨state, total, target, slot, first, last, participants, voters, stateOk, totalOk, targetOk,
    slotOk, epochOk, firstOk, lastOk, participantsOk, checkpointOk, members, by omega⟩

end EthLib.Consensus.Models.Network.Direct
