module

public import EthLib.Consensus.Proofs.ForkChoice.RstsDirectTime
public import EthLib.Consensus.Proofs.ForkChoice.RstsDirectStore
public import EthLib.Consensus.Proofs.ForkChoice.CheckpointAncestry
public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.HistoricalReads
public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.HonestHeads
import Batteries.Data.UInt
import all EthLib.Consensus.Proofs.ForkChoice.CheckpointAncestry

/-!
# Proofs: the finality of honest stores up to a time, directly on the runs of the rsts framework

A store is up to a time at a step where its validator's own clock reads at most that time.

Honest stores read each other's finalized and justified checkpoints, or held states give evidence.

Each theorem holds on every run, with crashes, crashes during a reaction, restarts and corruptions.

No theorem takes a condition on runs, and any clocks are allowed.
-/

@[expose] public section

namespace EthLib.Consensus.Models.Network.Direct

open Base Uint64 Models Serialization.Ssz

variable {preset : Preset} {fork : Fork}

/-! ## Validators that run the fork choice -/

section ForkChoice

variable {ν κ : Type} [DecidableEq ν] {config : Config} {checks : SignatureChecks}
  {sources : BlockSources preset fork} {signed : Message preset fork → Set (ν × κ)}
  {sends : ν → ℕ → Set (Message preset fork) → Store preset fork → Message preset fork → Prop}
  {initial : ν → Store preset fork}

/-- The stake floors of the held states of two honest stores, read at an epoch up to the horizon.

The floors are assumed for every known store whose clock reads at most the time, at the horizon.

At an earlier epoch they are the same floors over fewer epoch calls. -/
private theorem held_floors_direct
    (x : Framework.RealStsMulticastMultisetLog.Exec
      ((forkChoice config checks sources signed sends).toRsts initial))
    {anchorState : BeaconState preset fork} {g : ForkedBeaconState preset} {time : ℕ}
    {horizon high : Epoch} {pre : Run config checks g ⟨fork, anchorState⟩}
    (enough : ∀ w k l t, (x.cfg k).nodes w = some l → (x.cfg k).clock w = some t → t ≤ time →
      ∀ (root : Root) (state : BeaconState preset fork),
      l.st.state.blockStates[root]? = some state →
      ∀ tail : Run config checks ⟨fork, anchorState⟩ ⟨fork, state⟩,
      DirectSafety.EnoughStake (pre.append tail) horizon.toNat)
    (heldEnough : ∀ w k l t, (x.cfg k).nodes w = some l → (x.cfg k).clock w = some t →
      t ≤ time → ∀ (root : Root) (state : BeaconState preset fork),
      l.st.state.blockStates[root]? = some state →
      (getCurrentEpoch state).toNat ≤ horizon.toNat + 1 →
      GENESIS_EPOCH + 1 < getCurrentEpoch state →
      3 * preset.EFFECTIVE_BALANCE_INCREMENT.toNat <
        2 * stake (DirectSafety.effectiveWeight state) (DirectSafety.activeKeys state))
    {a b : ν} {i j : ℕ} {la lb : Framework.RealStsMulticastMultisetLog.Local _ _ _}
    (knownA : (x.cfg i).nodes a = some la) (knownB : (x.cfg j).nodes b = some lb) {ta tb : ℕ}
    (clockA : (x.cfg i).clock a = some ta) (clockB : (x.cfg j).clock b = some tb)
    (timeA : ta ≤ time) (timeB : tb ≤ time) (le : high ≤ horizon) :
    (∀ ⦃root : Root⦄ ⦃state : BeaconState preset fork⦄,
      (la.st.state.blockStates[root]? = some state ∨ lb.st.state.blockStates[root]? = some state) →
      ∀ tail : Run config checks ⟨fork, anchorState⟩ ⟨fork, state⟩,
        DirectSafety.EnoughStake (pre.append tail) high.toNat) ∧
    (∀ ⦃root : Root⦄ ⦃state : BeaconState preset fork⦄,
      (la.st.state.blockStates[root]? = some state ∨ lb.st.state.blockStates[root]? = some state) →
      (getCurrentEpoch state).toNat ≤ high.toNat + 1 →
      GENESIS_EPOCH + 1 < getCurrentEpoch state →
      3 * preset.EFFECTIVE_BALANCE_INCREMENT.toNat <
        2 * stake (DirectSafety.effectiveWeight state) (DirectSafety.activeKeys state)) := by
  have below := UInt64.le_iff_toNat_le.mp le
  constructor
  · intro root state held tail call before
    have upper : (getCurrentEpoch call.cached).toNat ≤ horizon.toNat + 1 := by omega
    rcases held with held | held
    · exact enough a i la ta knownA clockA timeA root state held tail call upper
    · exact enough b j lb tb knownB clockB timeB root state held tail call upper
  · intro root state held before after
    have upper : (getCurrentEpoch state).toNat ≤ horizon.toNat + 1 := by omega
    rcases held with held | held
    · exact heldEnough a i la ta knownA clockA timeA root state held upper after
    · exact heldEnough b j lb tb knownB clockB timeB root state held upper after

/-- One honest node's finalized checkpoint is on another's justified chain, or there is evidence.

That chain is of the realized or the unrealized justified checkpoint.

Each node is at a step where its own clock reads at most the time. -/
theorem finalized_read_or_accountable_direct
    (x : Framework.RealStsMulticastMultisetLog.Exec
      ((forkChoice config checks sources signed sends).toRsts initial))
    {anchorState : BeaconState preset fork} {anchorBlock : BeaconBlock preset fork}
    {anchor : Store preset fork} {g : ForkedBeaconState preset} {time : ℕ} {horizon : Epoch}
    (anchored : getForkchoiceStore config anchorState anchorBlock = .ok anchor)
    (start : ∀ w, initial w = anchor)
    (parameters : DirectSafety.Parameters preset) (genesis : Genesis config checks g)
    (pre : Run config checks g ⟨fork, anchorState⟩)
    (anchorSlot : anchorBlock.slot = anchorState.slot)
    (boundary : isStartSlotAtEpoch preset anchorBlock.slot = .ok true)
    (nonzero : anchorBlock.stateRoot ≠ Vector.replicate 32 0)
    (unknown : ∀ w k l t, (x.cfg k).nodes w = some l → (x.cfg k).clock w = some t → t ≤ time →
      l.st.state.blocks[anchorBlock.parentRoot]? = none)
    (early : ∀ w k l t, (x.cfg k).nodes w = some l → (x.cfg k).clock w = some t → t ≤ time →
      ∀ next ∈ config.nextFork fork, ∀ (root : Root) (state : BeaconState preset fork),
      l.st.state.blockStates[root]? = some state →
      state.slot.toNat < next.2.toNat * preset.SLOTS_PER_EPOCH.toNat)
    (enough : ∀ w k l t, (x.cfg k).nodes w = some l → (x.cfg k).clock w = some t → t ≤ time →
      ∀ (root : Root) (state : BeaconState preset fork),
      l.st.state.blockStates[root]? = some state →
      ∀ tail : Run config checks ⟨fork, anchorState⟩ ⟨fork, state⟩,
      DirectSafety.EnoughStake (pre.append tail) horizon.toNat)
    (heldEnough : ∀ w k l t, (x.cfg k).nodes w = some l → (x.cfg k).clock w = some t →
      t ≤ time → ∀ (root : Root) (state : BeaconState preset fork),
      l.st.state.blockStates[root]? = some state →
      (getCurrentEpoch state).toNat ≤ horizon.toNat + 1 →
      GENESIS_EPOCH + 1 < getCurrentEpoch state →
      3 * preset.EFFECTIVE_BALANCE_INCREMENT.toNat <
        2 * stake (DirectSafety.effectiveWeight state) (DirectSafety.activeKeys state))
    {a b : ν} {i j : ℕ} {la lb : Framework.RealStsMulticastMultisetLog.Local _ _ _}
    (knownA : (x.cfg i).nodes a = some la) (knownB : (x.cfg j).nodes b = some lb) {ta tb : ℕ}
    (clockA : (x.cfg i).clock a = some ta) (clockB : (x.cfg j).clock b = some tb)
    -- Both nodes are at steps where their clocks read at most the time.
    (timeA : ta ≤ time) (timeB : tb ≤ time)
    -- The second checkpoint is the justified or unrealized justified one of the second node.
    {second : Checkpoint}
    (selected : second = lb.st.state.justifiedCheckpoint ∨
      second = lb.st.state.unrealizedJustifiedCheckpoint)
    -- Its epoch is at most the horizon.
    (inHorizon : second.epoch ≤ horizon)
    -- Its epoch is at or after the first node's finalized epoch.
    (ordered : la.st.state.finalizedCheckpoint.epoch ≤ second.epoch) :
    lb.st.state.getCheckpointBlock second.root la.st.state.finalizedCheckpoint.epoch =
      .ok la.st.state.finalizedCheckpoint.root ∨
    la.st.state.finalizedCheckpoint.epoch ≤ second.epoch ∧
      -- Otherwise the second root does not read the first finalized root at that epoch.
      lb.st.state.getCheckpointBlock second.root la.st.state.finalizedCheckpoint.epoch ≠
        .ok la.st.state.finalizedCheckpoint.root ∧
      -- The evidence gives runs from the anchor to held states of the two stores.
      --
      -- It also gives terminal views of those states.
      ∃ (stateA stateB : BeaconState preset fork)
        (left : Run config checks ⟨fork, anchorState⟩ ⟨fork, stateA⟩)
        (right : Run config checks ⟨fork, anchorState⟩ ⟨fork, stateB⟩)
        (va : DirectSafety.TerminalView ⟨fork, stateA⟩)
        (vb : DirectSafety.TerminalView ⟨fork, stateB⟩),
        (∃ rootA : Root, la.st.state.blockStates[rootA]? = some stateA) ∧
        (∃ rootB : Root, lb.st.state.blockStates[rootB]? = some stateB) ∧
        -- A view of the first store holds the finalized checkpoint.
        va.state.finalizedCheckpoint = la.st.state.finalizedCheckpoint ∧
        -- A view of the second store holds the second checkpoint.
        vb.state.currentJustifiedCheckpoint = second ∧
        -- The evidence is the direct-safety evidence on those runs.
        --
        -- Its drift counts from the anchor.
        DirectSafety.AccountableOrHashEvidence pre left right second.epoch.toNat := by
  by_cases readOk : lb.st.state.getCheckpointBlock second.root
      la.st.state.finalizedCheckpoint.epoch = .ok la.st.state.finalizedCheckpoint.root
  · exact .inl readOk
  have forward := forwardReachableWith_direct x
    (fun u => (start u) ▸ Store.ForwardReachableWith.anchor anchored)
  obtain ⟨forwardA, -⟩ := forward i a la knownA
  obtain ⟨forwardB, -⟩ := forward j b lb knownB
  obtain ⟨calls, terminal⟩ := held_floors_direct x enough heldEnough knownA knownB clockA clockB
    timeA timeB inHorizon
  rcases forwardB.reachable.finalized_prefix_or_accountable
      forwardA.reachable parameters genesis pre anchorSlot boundary nonzero
      (unknown b j lb tb knownB clockB timeB) (unknown a i la ta knownA clockA timeA)
      forwardB.blockStatesFromParents forwardA.blockStatesFromParents
      (early b j lb tb knownB clockB timeB) (early a i la ta knownA clockA timeA) selected ordered
      calls terminal with
    read | ⟨stateA, stateB, left, right, va, vb, heldA, heldB, fieldA, fieldB, evidence⟩
  · exact absurd read readOk
  · exact .inr ⟨ordered, readOk, stateA, stateB, left, right, va, vb, heldA, heldB, fieldA, fieldB,
      evidence⟩

/-- Justified checkpoints of one epoch agree at honest nodes, or two held states give evidence.

Each node is at a step where its own clock reads at most the time. -/
theorem justified_eq_or_accountable_direct
    (x : Framework.RealStsMulticastMultisetLog.Exec
      ((forkChoice config checks sources signed sends).toRsts initial))
    {anchorState : BeaconState preset fork} {anchorBlock : BeaconBlock preset fork}
    {anchor : Store preset fork} {g : ForkedBeaconState preset} {time : ℕ} {horizon : Epoch}
    (anchored : getForkchoiceStore config anchorState anchorBlock = .ok anchor)
    (start : ∀ w, initial w = anchor)
    (parameters : DirectSafety.Parameters preset) (genesis : Genesis config checks g)
    (pre : Run config checks g ⟨fork, anchorState⟩)
    (anchorSlot : anchorBlock.slot = anchorState.slot)
    (nonzero : anchorBlock.stateRoot ≠ Vector.replicate 32 0)
    (unknown : ∀ w k l t, (x.cfg k).nodes w = some l → (x.cfg k).clock w = some t → t ≤ time →
      l.st.state.blocks[anchorBlock.parentRoot]? = none)
    (early : ∀ w k l t, (x.cfg k).nodes w = some l → (x.cfg k).clock w = some t → t ≤ time →
      ∀ next ∈ config.nextFork fork, ∀ (root : Root) (state : BeaconState preset fork),
      l.st.state.blockStates[root]? = some state →
      state.slot.toNat < next.2.toNat * preset.SLOTS_PER_EPOCH.toNat)
    (enough : ∀ w k l t, (x.cfg k).nodes w = some l → (x.cfg k).clock w = some t → t ≤ time →
      ∀ (root : Root) (state : BeaconState preset fork),
      l.st.state.blockStates[root]? = some state →
      ∀ tail : Run config checks ⟨fork, anchorState⟩ ⟨fork, state⟩,
      DirectSafety.EnoughStake (pre.append tail) horizon.toNat)
    (heldEnough : ∀ w k l t, (x.cfg k).nodes w = some l → (x.cfg k).clock w = some t →
      t ≤ time → ∀ (root : Root) (state : BeaconState preset fork),
      l.st.state.blockStates[root]? = some state →
      (getCurrentEpoch state).toNat ≤ horizon.toNat + 1 →
      GENESIS_EPOCH + 1 < getCurrentEpoch state →
      3 * preset.EFFECTIVE_BALANCE_INCREMENT.toNat <
        2 * stake (DirectSafety.effectiveWeight state) (DirectSafety.activeKeys state))
    {a b : ν} {i j : ℕ} {la lb : Framework.RealStsMulticastMultisetLog.Local _ _ _}
    (knownA : (x.cfg i).nodes a = some la) (knownB : (x.cfg j).nodes b = some lb) {ta tb : ℕ}
    (clockA : (x.cfg i).clock a = some ta) (clockB : (x.cfg j).clock b = some tb)
    (timeA : ta ≤ time) (timeB : tb ≤ time)
    {first second : Checkpoint}
    -- Each checkpoint is the justified or unrealized justified one of an honest node's store.
    (selectedFirst : first = la.st.state.justifiedCheckpoint ∨
      first = la.st.state.unrealizedJustifiedCheckpoint)
    (selectedSecond : second = lb.st.state.justifiedCheckpoint ∨
      second = lb.st.state.unrealizedJustifiedCheckpoint)
    -- The common epoch is at most the horizon of the stake floors.
    (epoch : first.epoch = second.epoch) (inHorizon : first.epoch ≤ horizon) :
    first = second ∨
    ∃ (stateA stateB : BeaconState preset fork)
      (left : Run config checks ⟨fork, anchorState⟩ ⟨fork, stateA⟩)
      (right : Run config checks ⟨fork, anchorState⟩ ⟨fork, stateB⟩)
      (va : DirectSafety.TerminalView ⟨fork, stateA⟩)
      (vb : DirectSafety.TerminalView ⟨fork, stateB⟩),
      (∃ rootA : Root, la.st.state.blockStates[rootA]? = some stateA) ∧
      (∃ rootB : Root, lb.st.state.blockStates[rootB]? = some stateB) ∧
      va.state.currentJustifiedCheckpoint = first ∧
      vb.state.currentJustifiedCheckpoint = second ∧
      -- The evidence is relative to the anchor.
      --
      -- Three times the accountable stake plus twice the drift covers the unslashed stake.
      --
      -- That stake is the reference stake.
      --
      -- The drift counts from the anchor, up to one epoch past the common epoch.
      DirectSafety.AccountableOrHashEvidence pre left right first.epoch.toNat := by
  have forward := forwardReachableWith_direct x
    (fun u => (start u) ▸ Store.ForwardReachableWith.anchor anchored)
  obtain ⟨forwardA, -⟩ := forward i a la knownA
  obtain ⟨forwardB, -⟩ := forward j b lb knownB
  obtain ⟨calls, terminal⟩ := held_floors_direct x enough heldEnough knownA knownB clockA clockB
    timeA timeB inHorizon
  exact forwardA.reachable.justified_eq_or_accountable
    forwardB.reachable parameters genesis pre anchorSlot nonzero
    (unknown a i la ta knownA clockA timeA) (unknown b j lb tb knownB clockB timeB)
    forwardA.blockStatesFromParents forwardB.blockStatesFromParents
    (early a i la ta knownA clockA timeA) (early b j lb tb knownB clockB timeB) selectedFirst
    selectedSecond epoch calls terminal

/-- One honest node's finalized checkpoint is on the justified chain of another's held state.

Otherwise runs from the anchor to held states of the two stores give evidence.

Each node is at a step where its own clock reads at most the time. -/
theorem held_finalized_read_or_accountable_direct
    (x : Framework.RealStsMulticastMultisetLog.Exec
      ((forkChoice config checks sources signed sends).toRsts initial))
    {anchorState : BeaconState preset fork} {anchorBlock : BeaconBlock preset fork}
    {anchor : Store preset fork} {g : ForkedBeaconState preset} {time : ℕ} {horizon : Epoch}
    (anchored : getForkchoiceStore config anchorState anchorBlock = .ok anchor)
    (start : ∀ w, initial w = anchor)
    (parameters : DirectSafety.Parameters preset) (genesis : Genesis config checks g)
    (pre : Run config checks g ⟨fork, anchorState⟩)
    (anchorSlot : anchorBlock.slot = anchorState.slot)
    (boundary : isStartSlotAtEpoch preset anchorBlock.slot = .ok true)
    (nonzero : anchorBlock.stateRoot ≠ Vector.replicate 32 0)
    (unknown : ∀ w k l t, (x.cfg k).nodes w = some l → (x.cfg k).clock w = some t → t ≤ time →
      l.st.state.blocks[anchorBlock.parentRoot]? = none)
    (early : ∀ w k l t, (x.cfg k).nodes w = some l → (x.cfg k).clock w = some t → t ≤ time →
      ∀ next ∈ config.nextFork fork, ∀ (root : Root) (state : BeaconState preset fork),
      l.st.state.blockStates[root]? = some state →
      state.slot.toNat < next.2.toNat * preset.SLOTS_PER_EPOCH.toNat)
    (enough : ∀ w k l t, (x.cfg k).nodes w = some l → (x.cfg k).clock w = some t → t ≤ time →
      ∀ (root : Root) (state : BeaconState preset fork),
      l.st.state.blockStates[root]? = some state →
      ∀ tail : Run config checks ⟨fork, anchorState⟩ ⟨fork, state⟩,
      DirectSafety.EnoughStake (pre.append tail) horizon.toNat)
    (heldEnough : ∀ w k l t, (x.cfg k).nodes w = some l → (x.cfg k).clock w = some t →
      t ≤ time → ∀ (root : Root) (state : BeaconState preset fork),
      l.st.state.blockStates[root]? = some state →
      (getCurrentEpoch state).toNat ≤ horizon.toNat + 1 →
      GENESIS_EPOCH + 1 < getCurrentEpoch state →
      3 * preset.EFFECTIVE_BALANCE_INCREMENT.toNat <
        2 * stake (DirectSafety.effectiveWeight state) (DirectSafety.activeKeys state))
    {a b : ν} {i j : ℕ} {la lb : Framework.RealStsMulticastMultisetLog.Local _ _ _}
    (knownA : (x.cfg i).nodes a = some la) (knownB : (x.cfg j).nodes b = some lb) {ta tb : ℕ}
    (clockA : (x.cfg i).clock a = some ta) (clockB : (x.cfg j).clock b = some tb)
    -- Both nodes are at steps where their clocks read at most the time.
    (timeA : ta ≤ time) (timeB : tb ≤ time)
    {root : Root} {st : BeaconState preset fork}
    (held : lb.st.state.blockStates[root]? = some st)
    -- The held state's realized justified checkpoint is after the anchor epoch.
    (after : getCurrentEpoch anchorState < st.currentJustifiedCheckpoint.epoch)
    -- That checkpoint is at the finalized epoch or later.
    (ordered : la.st.state.finalizedCheckpoint.epoch ≤ st.currentJustifiedCheckpoint.epoch)
    -- That checkpoint is at most the horizon of the stake floors.
    (inHorizon : st.currentJustifiedCheckpoint.epoch ≤ horizon) :
    lb.st.state.getCheckpointBlock st.currentJustifiedCheckpoint.root
        la.st.state.finalizedCheckpoint.epoch = .ok la.st.state.finalizedCheckpoint.root ∨
    ∃ (stateA stateB : BeaconState preset fork)
      (left : Run config checks ⟨fork, anchorState⟩ ⟨fork, stateA⟩)
      (right : Run config checks ⟨fork, anchorState⟩ ⟨fork, stateB⟩)
      (va : DirectSafety.TerminalView ⟨fork, stateA⟩)
      (vb : DirectSafety.TerminalView ⟨fork, stateB⟩),
      (∃ rootA : Root, la.st.state.blockStates[rootA]? = some stateA) ∧
      (∃ rootB : Root, lb.st.state.blockStates[rootB]? = some stateB) ∧
      va.state.finalizedCheckpoint = la.st.state.finalizedCheckpoint ∧
      vb.state.currentJustifiedCheckpoint = stateB.currentJustifiedCheckpoint ∧
      la.st.state.finalizedCheckpoint.epoch ≤ stateB.currentJustifiedCheckpoint.epoch ∧
      lb.st.state.getCheckpointBlock stateB.currentJustifiedCheckpoint.root
        la.st.state.finalizedCheckpoint.epoch ≠ .ok la.st.state.finalizedCheckpoint.root ∧
      -- Three times the accountable stake plus twice the drift covers the unslashed stake.
      --
      -- That stake is the reference stake.
      --
      -- The drift counts from the anchor, up to one epoch past the held justified epoch.
      DirectSafety.AccountableOrHashEvidence pre left right
        stateB.currentJustifiedCheckpoint.epoch.toNat := by
  have forward := forwardReachableWith_direct x
    (fun u => (start u) ▸ Store.ForwardReachableWith.anchor anchored)
  obtain ⟨forwardA, -⟩ := forward i a la knownA
  obtain ⟨forwardB, -⟩ := forward j b lb knownB
  obtain ⟨calls, terminal⟩ := held_floors_direct x enough heldEnough knownA knownB clockA clockB
    timeA timeB inHorizon
  exact forwardB.reachable.held_finalized_read_or_accountable
    forwardA.reachable parameters genesis pre anchorSlot boundary nonzero
    (unknown b j lb tb knownB clockB timeB) (unknown a i la ta knownA clockA timeA)
    forwardB.blockStatesFromParents forwardA.blockStatesFromParents
    (early b j lb tb knownB clockB timeB) (early a i la ta knownA clockA timeA) held after ordered
    calls terminal

/-- The earlier finalized checkpoint is on the later justified chain at every honest node.

Otherwise a bounded pair of steps gives accountable stake or hash evidence from held states.

A node is read at two steps, and its own clock reads at most the time at the later one. -/
theorem finalized_prefix_or_accountable_direct
    (x : Framework.RealStsMulticastMultisetLog.Exec
      ((forkChoice config checks sources signed sends).toRsts initial))
    {anchorState : BeaconState preset fork} {anchorBlock : BeaconBlock preset fork}
    {anchor : Store preset fork} {g : ForkedBeaconState preset} {time : ℕ} {horizon : Epoch}
    (anchored : getForkchoiceStore config anchorState anchorBlock = .ok anchor)
    (start : ∀ w, initial w = anchor)
    (parameters : DirectSafety.Parameters preset) (genesis : Genesis config checks g)
    (pre : Run config checks g ⟨fork, anchorState⟩)
    (anchorSlot : anchorBlock.slot = anchorState.slot)
    (boundary : isStartSlotAtEpoch preset anchorBlock.slot = .ok true)
    (nonzero : anchorBlock.stateRoot ≠ Vector.replicate 32 0)
    (unknown : ∀ w k l t, (x.cfg k).nodes w = some l → (x.cfg k).clock w = some t → t ≤ time →
      l.st.state.blocks[anchorBlock.parentRoot]? = none)
    (bounded : ∀ w k l t, (x.cfg k).nodes w = some l → (x.cfg k).clock w = some t → t ≤ time →
      l.st.state.justifiedCheckpoint.epoch ≤ horizon)
    (early : ∀ w k l t, (x.cfg k).nodes w = some l → (x.cfg k).clock w = some t → t ≤ time →
      ∀ next ∈ config.nextFork fork, ∀ (root : Root) (state : BeaconState preset fork),
      l.st.state.blockStates[root]? = some state →
      state.slot.toNat < next.2.toNat * preset.SLOTS_PER_EPOCH.toNat)
    (enough : ∀ w k l t, (x.cfg k).nodes w = some l → (x.cfg k).clock w = some t → t ≤ time →
      ∀ (root : Root) (state : BeaconState preset fork),
      l.st.state.blockStates[root]? = some state →
      ∀ tail : Run config checks ⟨fork, anchorState⟩ ⟨fork, state⟩,
      DirectSafety.EnoughStake (pre.append tail) horizon.toNat)
    (heldEnough : ∀ w k l t, (x.cfg k).nodes w = some l → (x.cfg k).clock w = some t →
      t ≤ time → ∀ (root : Root) (state : BeaconState preset fork),
      l.st.state.blockStates[root]? = some state →
      (getCurrentEpoch state).toNat ≤ horizon.toNat + 1 →
      GENESIS_EPOCH + 1 < getCurrentEpoch state →
      3 * preset.EFFECTIVE_BALANCE_INCREMENT.toNat <
        2 * stake (DirectSafety.effectiveWeight state) (DirectSafety.activeKeys state)) :
    (∀ w i k li lk tk, i ≤ k → (x.cfg i).nodes w = some li → (x.cfg k).nodes w = some lk →
      (x.cfg k).clock w = some tk → tk ≤ time →
      lk.st.state.getCheckpointBlock lk.st.state.justifiedCheckpoint.root
        li.st.state.finalizedCheckpoint.epoch = .ok li.st.state.finalizedCheckpoint.root) ∨
    ∃ w i k li lk tk, i ≤ k ∧ (x.cfg i).nodes w = some li ∧ (x.cfg k).nodes w = some lk ∧
      (x.cfg k).clock w = some tk ∧ tk ≤ time ∧
      li.st.state.finalizedCheckpoint.epoch ≤ lk.st.state.justifiedCheckpoint.epoch ∧
      -- At those steps the later justified root does not read the earlier finalized root.
      lk.st.state.getCheckpointBlock lk.st.state.justifiedCheckpoint.root
        li.st.state.finalizedCheckpoint.epoch ≠ .ok li.st.state.finalizedCheckpoint.root ∧
      ∃ (stateA stateB : BeaconState preset fork)
        (left : Run config checks ⟨fork, anchorState⟩ ⟨fork, stateA⟩)
        (right : Run config checks ⟨fork, anchorState⟩ ⟨fork, stateB⟩)
        (va : DirectSafety.TerminalView ⟨fork, stateA⟩)
        (vb : DirectSafety.TerminalView ⟨fork, stateB⟩),
        (∃ rootA : Root, li.st.state.blockStates[rootA]? = some stateA) ∧
        (∃ rootB : Root, lk.st.state.blockStates[rootB]? = some stateB) ∧
        va.state.finalizedCheckpoint = li.st.state.finalizedCheckpoint ∧
        vb.state.currentJustifiedCheckpoint = lk.st.state.justifiedCheckpoint ∧
        -- The evidence is relative to the anchor.
        --
        -- Three times the accountable stake plus twice the drift covers the unslashed stake.
        --
        -- That stake is the reference stake.
        --
        -- The drift counts from the anchor.
        --
        -- With enough churn since the anchor, the evidence holds with no accountable key.
        DirectSafety.AccountableOrHashEvidence pre left right
          lk.st.state.justifiedCheckpoint.epoch.toNat := by
  classical
  by_cases family : ∀ w i k li lk tk, i ≤ k → (x.cfg i).nodes w = some li →
      (x.cfg k).nodes w = some lk → (x.cfg k).clock w = some tk → tk ≤ time →
      lk.st.state.getCheckpointBlock lk.st.state.justifiedCheckpoint.root
        li.st.state.finalizedCheckpoint.epoch = .ok li.st.state.finalizedCheckpoint.root
  · exact .inl family
  push Not at family
  obtain ⟨w, i, k, li, lk, tk, later, knownI, knownK, clockK, inTime, failed⟩ := family
  -- The validator's own clock at the earlier step reads no more than at the later one.
  obtain ⟨ti, clockI⟩ := clock_of_known x (i := i) (q := w) (by simp [knownI])
  have earlyTime : ti ≤ time := (own_clock_mono x clockI clockK later).trans inTime
  have forward := (forwardReachableWith_direct x
    (fun u => (start u) ▸ Store.ForwardReachableWith.anchor anchored) k w lk knownK).1
  have sound : Invariant anchorState := (DirectSafety.run_justified_separated pre genesis).1
  have ordered := UInt64.le_trans
    (checkpointsAdvance_of_le_direct x w later knownI knownK).2.epoch_le
    (forward.reachable.finalized_le_justified sound)
  rcases finalized_read_or_accountable_direct x anchored start parameters genesis pre anchorSlot
      boundary nonzero unknown early enough heldEnough knownI knownK clockI clockK earlyTime inTime
      (.inl rfl) (bounded w k lk tk knownK clockK inTime) ordered with
    read | ⟨-, -, evidence⟩
  · exact absurd read failed
  · exact .inr ⟨w, i, k, li, lk, tk, later, knownI, knownK, clockK, inTime, ordered, failed,
      evidence⟩

end ForkChoice

/-! ## Honest validators that run the fork choice and vote, from the anchor store -/

section Honest

variable {config : Config} {checks : SignatureChecks} {sources : BlockSources preset fork}
  {anchorState : BeaconState preset fork} {anchorBlock : BeaconBlock preset fork}
  {assignment : Assignment preset} {genesisTimeMs : UInt64} {anchor : Store preset fork}

/-- Honest justified epochs, realized and unrealized, stay within the horizon of store epochs.

A store is read at a step where its validator's own clock reads at most the time. -/
theorem justified_epoch_le_horizon_direct
    (x : Framework.RealStsMulticastMultisetLog.Exec
      (honestNode config checks sources anchorState anchorBlock assignment genesisTimeMs anchor))
    (anchorStore : getForkchoiceStore config anchorState anchorBlock = .ok anchor)
    (sound : Invariant anchorState) (anchorSlot : anchorBlock.slot = anchorState.slot)
    (slots : 0 < config.SLOT_DURATION_MS) {horizon : Epoch} {last : ℕ}
    (bounded : HonestStoreEpochsBounded x horizon last) :
    ∀ w k l t, (x.cfg k).nodes w = some l → (x.cfg k).clock w = some t → t ≤ last →
      l.st.state.justifiedCheckpoint.epoch ≤ horizon ∧
        l.st.state.unrealizedJustifiedCheckpoint.epoch ≤ horizon := by
  intro w k l t known clock time
  have forward := (forwardReachableWith_direct x
    (fun _ => Store.ForwardReachableWith.anchor anchorStore) k w l known).1
  obtain ⟨current, currentOk, _, _⟩ := forward.forwardReachable.slots_le_current
    slots (UInt64.le_of_eq anchorSlot)
  have epochOk : l.st.state.getCurrentStoreEpoch config =
      .ok (computeEpochAtSlot preset current) := by
    simp [Store.getCurrentStoreEpoch, currentOk, bind, Except.bind, pure, Except.pure]
  have current := forward.forwardReachable.justified_epoch_le_current sound slots
    (UInt64.le_of_eq anchorSlot) epochOk
  exact ⟨UInt64.le_trans current.1 (bounded w k l t known clock time _ epochOk),
    UInt64.le_trans current.2 (bounded w k l t known clock time _ epochOk)⟩

/-- Honest registries stay within the limit at every fork when they do from Gloas.

Before Gloas the type of the registry bounds it. -/
theorem honestRegistries_of_gated_direct
    {x : Framework.RealStsMulticastMultisetLog.Exec
      (honestNode config checks sources anchorState anchorBlock assignment genesisTimeMs anchor)}
    {last : ℕ}
    (registries : .glamsterdam ≤ fork → HonestRegistriesWithinLimit x last) :
    HonestRegistriesWithinLimit x last := by
  by_cases gloas : .glamsterdam ≤ fork
  · exact registries gloas
  have before : fork < .glamsterdam := Nat.lt_of_not_le gloas
  exact fun _ _ _ _ _ _ _ => ⟨fun _ state _ => BeaconState.registryWithinLimit_of_lt before state,
    fun state _ => BeaconState.registryWithinLimit_of_lt before state⟩

/-- From Gloas, honest registries stay within the limit while the stores' epochs stay bounded.

The anchor's registry must leave room up to that bound, and the anchor state must be sound. -/
theorem honestRegistries_of_room_direct
    (x : Framework.RealStsMulticastMultisetLog.Exec
      (honestNode config checks sources anchorState anchorBlock assignment genesisTimeMs anchor))
    (slots : 0 < config.SLOT_DURATION_MS) (gloas : .glamsterdam ≤ fork)
    (anchored : getForkchoiceStore config anchorState anchorBlock = .ok anchor)
    (anchorSlot : anchorBlock.slot ≤ anchorState.slot)
    (sound : Invariant anchorState) {horizon : Epoch} {last : ℕ}
    (bounded : HonestStoreEpochsBounded x horizon last)
    (room : AnchorRegistryRoom preset anchorState horizon) :
    HonestRegistriesWithinLimit x last := by
  intro w k l t known clock time
  have forward := (forwardReachable_direct x
    (fun _ => Store.ForwardReachable.anchor anchored) k w l known).1
  obtain ⟨current, currentOk, _, _⟩ := forward.slots_le_current slots anchorSlot
  have epochOk : l.st.state.getCurrentStoreEpoch config =
      .ok (computeEpochAtSlot preset current) := by
    simp [Store.getCurrentStoreEpoch, currentOk, bind, Except.bind, pure, Except.pure]
  exact forward.registriesWithinLimit_of_room gloas sound anchorSlot epochOk
    (bounded w k l t known clock time _ epochOk) room

/-- An honest held copy of the anchor block has a nonzero state root.

It needs one honest store whose own clock reads at most the time. -/
theorem anchor_stateRoot_nonzero_direct
    {x : Framework.RealStsMulticastMultisetLog.Exec
      (honestNode config checks sources anchorState anchorBlock assignment genesisTimeMs anchor)}
    (anchorStore : getForkchoiceStore config anchorState anchorBlock = .ok anchor) {last : ℕ}
    (roots : HeldBlockStateRootsNonzero x last)
    {u : ValidatorIndex} {n : ℕ} {l : Framework.RealStsMulticastMultisetLog.Local _ _ _}
    (known : (x.cfg n).nodes u = some l) {t : ℕ} (clock : (x.cfg n).clock u = some t)
    (inTime : t ≤ last) :
    anchorBlock.stateRoot ≠ Vector.replicate 32 0 := by
  obtain ⟨root, _, anchorFound⟩ := (forwardReachableWith_direct x
    (fun _ => Store.ForwardReachableWith.anchor anchorStore) n u l
      known).1.reachable.anchor_known
  exact roots u n l t known clock inTime root anchorBlock anchorFound

/-- The anchor state does not hash to the zero root, as no honest store holds a zero state root.

Held blocks have nonzero state roots through `last`.

An honest validator is known at a step where its own clock reads at most `last`. -/
theorem anchorState_hash_nonzero_direct
    {x : Framework.RealStsMulticastMultisetLog.Exec
      (honestNode config checks sources anchorState anchorBlock assignment genesisTimeMs anchor)}
    (anchored : getForkchoiceStore config anchorState anchorBlock = .ok anchor) {last : ℕ}
    (nonzero : HeldBlockStateRootsNonzero x last)
    {u : ValidatorIndex} {n : ℕ} {l : Framework.RealStsMulticastMultisetLog.Local _ _ _}
    (known : (x.cfg n).nodes u = some l) {t : ℕ} (clock : (x.cfg n).clock u = some t)
    (inTime : t ≤ last) :
    SszType.hashTreeRoot anchorState ≠ .ok (Vector.replicate 32 0) := by
  intro zero
  have reached := (reachable_direct x (fun _ => Store.Reachable.anchor anchored) n u l known).1
  rw [reached.anchorState_root, Except.ok.injEq] at zero
  exact anchor_stateRoot_nonzero_direct anchored nonzero known clock inTime zero

/-- Coverage over an interval covers every subinterval. -/
theorem honestHeadsCover_mono_direct
    {x : Framework.RealStsMulticastMultisetLog.Exec
      (honestNode config checks sources anchorState anchorBlock assignment genesisTimeMs anchor)}
    {GST ΔW : ℕ} {root : Root} {since first first' last last' : ℕ}
    (cover : HonestHeadsCover x GST ΔW root since first last) (lower : first ≤ first')
    (upper : last' ≤ last) : HonestHeadsCover x GST ΔW root since first' last' :=
  fun earlier low high => cover earlier (lower.trans low) (Nat.lt_of_lt_of_le high upper)

/-- Honest justified checkpoints agree at each epoch up to the horizon, or evidence holds. -/
theorem selectedCheckpointsAgree_or_evidence_direct
    (x : Framework.RealStsMulticastMultisetLog.Exec
      (honestNode config checks sources anchorState anchorBlock assignment genesisTimeMs anchor))
    (anchorStore : getForkchoiceStore config anchorState anchorBlock = .ok anchor)
    (anchorSlot : anchorBlock.slot = anchorState.slot)
    {horizon : Epoch} {last : ℕ}
    (roots : HeldBlockStateRootsNonzero x last)
    (absent : AnchorParentAbsent x last)
    (parameters : DirectSafety.Parameters preset) {g : ForkedBeaconState preset}
    (genesis : Genesis config checks g) (pre : Run config checks g ⟨fork, anchorState⟩)
    (early : HeldStatesBeforeUpgrade x last)
    (enough : HeldRunStakeFloor x pre horizon last)
    (terminal : HeldTerminalStakeFloor x horizon last) :
    SelectedCheckpointsAgree x horizon last ∨
      -- Otherwise two honest stores hold different justified checkpoints of one epoch.
      --
      -- Runs from the anchor to held states of both have views that hold the two checkpoints.
      --
      -- That evidence is relative to the anchor, and its drift counts from the anchor.
      --
      -- With enough churn since the anchor, it holds with no accountable key.
      CrossStoreJustifiedEvidence x pre last := by
  classical
  by_cases agree : SelectedCheckpointsAgree x horizon last
  · exact .inl agree
  simp only [SelectedCheckpointsAgree, not_forall] at agree
  obtain ⟨a, b, i, j, la, lb, ta, tb, knownA, clockA, timeA, knownB, clockB, timeB, first, second,
    selectedFirst, selectedSecond, epoch, inHorizon, different⟩ := agree
  have nonzero := anchor_stateRoot_nonzero_direct anchorStore roots knownA clockA timeA
  rcases justified_eq_or_accountable_direct x anchorStore (fun _ => rfl) parameters genesis pre
      anchorSlot nonzero absent early enough terminal knownA knownB clockA clockB timeA timeB
      selectedFirst selectedSecond epoch inHorizon with same | evidence
  · exact absurd same different
  · exact .inr ⟨a, b, i, j, la, lb, ta, tb, knownA, clockA, timeA, knownB, clockB, timeB, first,
      second, selectedFirst, selectedSecond, epoch, different, evidence⟩

/-- A held state's justified checkpoint reads every honest finalized checkpoint up to its epoch.

Otherwise runs from the anchor to held states of the two stores give direct-safety evidence. -/
theorem heldFinality_or_evidence_direct
    (x : Framework.RealStsMulticastMultisetLog.Exec
      (honestNode config checks sources anchorState anchorBlock assignment genesisTimeMs anchor))
    {horizon : Epoch} {last : ℕ} {g : ForkedBeaconState preset}
    (pre : Run config checks g ⟨fork, anchorState⟩)
    (anchorStore : getForkchoiceStore config anchorState anchorBlock = .ok anchor)
    (sound : Invariant anchorState) (anchorSlot : anchorBlock.slot = anchorState.slot)
    (boundary : isStartSlotAtEpoch preset anchorBlock.slot = .ok true)
    (slots : 0 < config.SLOT_DURATION_MS)
    (bounded : HonestStoreEpochsBounded x horizon last)
    (roots : HeldBlockStateRootsNonzero x last)
    (absent : AnchorParentAbsent x last)
    (parameters : DirectSafety.Parameters preset) (genesis : Genesis config checks g)
    (early : HeldStatesBeforeUpgrade x last)
    (enough : HeldRunStakeFloor x pre horizon last)
    (terminal : HeldTerminalStakeFloor x horizon last) :
    -- The held state is held by an honest store at a step where its clock reads at most the time.
    --
    -- The finalized checkpoint is that of an honest store at such a step.
    --
    -- That store is the same one or another.
    (∀ a b i j la lb ta tb, (x.cfg i).nodes a = some la → (x.cfg i).clock a = some ta →
      ta ≤ last → (x.cfg j).nodes b = some lb → (x.cfg j).clock b = some tb → tb ≤ last →
      ∀ (r : Root) (st : BeaconState preset fork),
      lb.st.state.blockStates[r]? = some st →
      -- The held state's realized justified checkpoint is after the anchor epoch.
      getCurrentEpoch anchorState < st.currentJustifiedCheckpoint.epoch →
      la.st.state.finalizedCheckpoint.epoch ≤ st.currentJustifiedCheckpoint.epoch →
      lb.st.state.getCheckpointBlock st.currentJustifiedCheckpoint.root
        la.st.state.finalizedCheckpoint.epoch = .ok la.st.state.finalizedCheckpoint.root) ∨
    -- Otherwise runs from the anchor to held states of the two stores give direct-safety evidence.
    --
    -- That evidence is relative to the anchor, and its drift counts from the anchor.
    --
    -- With enough churn since the anchor, it holds with no accountable key.
    HeldStateFinalityEvidence x pre last := by
  classical
  by_cases family : ∀ a b i j la lb ta tb, (x.cfg i).nodes a = some la →
      (x.cfg i).clock a = some ta → ta ≤ last → (x.cfg j).nodes b = some lb →
      (x.cfg j).clock b = some tb → tb ≤ last →
      ∀ (r : Root) (st : BeaconState preset fork),
      lb.st.state.blockStates[r]? = some st →
      getCurrentEpoch anchorState < st.currentJustifiedCheckpoint.epoch →
      la.st.state.finalizedCheckpoint.epoch ≤ st.currentJustifiedCheckpoint.epoch →
      lb.st.state.getCheckpointBlock st.currentJustifiedCheckpoint.root
        la.st.state.finalizedCheckpoint.epoch = .ok la.st.state.finalizedCheckpoint.root
  · exact .inl family
  push Not at family
  obtain ⟨a, b, i, j, la, lb, ta, tb, knownA, clockA, timeA, knownB, clockB, timeB, r, st, held,
    after, ordered, failed⟩ := family
  -- The held state's justified epoch is at most its previous epoch, so within the horizon.
  have inHorizon : st.currentJustifiedCheckpoint.epoch ≤ horizon := by
    have forward := (forwardReachableWith_direct x
      (fun _ => Store.ForwardReachableWith.anchor anchorStore) j b lb knownB).1
    obtain ⟨current, currentOk, _, _⟩ := forward.forwardReachable.slots_le_current
      slots (UInt64.le_of_eq anchorSlot)
    have epochOk : lb.st.state.getCurrentStoreEpoch config =
        .ok (computeEpochAtSlot preset current) := by
      simp [Store.getCurrentStoreEpoch, currentOk, bind, Except.bind, pure, Except.pure]
    exact UInt64.le_trans
      (UInt64.le_trans ((forward.reachable.ordered sound).2 held).settled
        (getPreviousEpoch_le _))
      (UInt64.le_trans (forward.forwardReachable.blockState_epoch_le_current slots
        (UInt64.le_of_eq anchorSlot) epochOk r st held)
        (bounded b j lb tb knownB clockB timeB _ epochOk))
  have result := held_finalized_read_or_accountable_direct x anchorStore (fun _ => rfl) parameters
    genesis pre anchorSlot boundary (anchor_stateRoot_nonzero_direct anchorStore roots knownA clockA
      timeA)
    absent early enough terminal knownA knownB clockA clockB timeA timeB held after ordered
    inHorizon
  exact .inr ⟨a, b, i, j, la, lb, ta, tb, knownA, clockA, timeA, knownB, clockB, timeB,
    result.resolve_left failed⟩

/-- One honest store's finalized checkpoint is on another's justified chain, or evidence holds.

That chain is of the realized or the unrealized justified checkpoint. -/
theorem crossStoreFinality_or_evidence_direct
    (x : Framework.RealStsMulticastMultisetLog.Exec
      (honestNode config checks sources anchorState anchorBlock assignment genesisTimeMs anchor))
    (anchorStore : getForkchoiceStore config anchorState anchorBlock = .ok anchor)
    (anchorSlot : anchorBlock.slot = anchorState.slot)
    (boundary : isStartSlotAtEpoch preset anchorBlock.slot = .ok true)
    (slots : 0 < config.SLOT_DURATION_MS)
    {horizon : Epoch} {last : ℕ}
    (bounded : HonestStoreEpochsBounded x horizon last)
    (roots : HeldBlockStateRootsNonzero x last)
    (absent : AnchorParentAbsent x last)
    (parameters : DirectSafety.Parameters preset) {g : ForkedBeaconState preset}
    (genesis : Genesis config checks g) (pre : Run config checks g ⟨fork, anchorState⟩)
    (early : HeldStatesBeforeUpgrade x last)
    (enough : HeldRunStakeFloor x pre horizon last)
    (terminal : HeldTerminalStakeFloor x horizon last) :
    -- The two stores may be the same or different.
    --
    -- Each is at a step where its own clock reads at most the time.
    (∀ a b i j la lb ta tb, (x.cfg i).nodes a = some la → (x.cfg i).clock a = some ta →
      ta ≤ last → (x.cfg j).nodes b = some lb → (x.cfg j).clock b = some tb → tb ≤ last →
      ∀ second : Checkpoint, (second = lb.st.state.justifiedCheckpoint ∨
        second = lb.st.state.unrealizedJustifiedCheckpoint) →
      la.st.state.finalizedCheckpoint.epoch ≤ second.epoch →
      lb.st.state.getCheckpointBlock second.root la.st.state.finalizedCheckpoint.epoch =
        .ok la.st.state.finalizedCheckpoint.root) ∨
    -- Otherwise two runs from the anchor give direct-safety evidence.
    --
    -- The runs end at held states of the two stores.
    --
    -- That evidence is relative to the anchor, and its drift counts from the anchor.
    --
    -- With enough churn since the anchor, it holds with no accountable key.
    CrossStoreDirectSafetyEvidence x pre last := by
  classical
  by_cases family : ∀ a b i j la lb ta tb, (x.cfg i).nodes a = some la →
      (x.cfg i).clock a = some ta → ta ≤ last → (x.cfg j).nodes b = some lb →
      (x.cfg j).clock b = some tb → tb ≤ last →
      ∀ second : Checkpoint, (second = lb.st.state.justifiedCheckpoint ∨
        second = lb.st.state.unrealizedJustifiedCheckpoint) →
      la.st.state.finalizedCheckpoint.epoch ≤ second.epoch →
      lb.st.state.getCheckpointBlock second.root la.st.state.finalizedCheckpoint.epoch =
        .ok la.st.state.finalizedCheckpoint.root
  · exact .inl family
  push Not at family
  obtain ⟨a, b, i, j, la, lb, ta, tb, knownA, clockA, timeA, knownB, clockB, timeB, second,
    selected, ordered, failed⟩ := family
  have sound : Invariant anchorState := (DirectSafety.run_justified_separated pre genesis).1
  -- Both justified epochs of the second store are within the horizon.
  have inHorizon : second.epoch ≤ horizon := by
    have within := justified_epoch_le_horizon_direct x anchorStore sound anchorSlot slots
      bounded b j lb tb knownB clockB timeB
    rcases selected with rfl | rfl
    · exact within.1
    · exact within.2
  have result := finalized_read_or_accountable_direct x anchorStore (fun _ => rfl) parameters
    genesis pre anchorSlot boundary (anchor_stateRoot_nonzero_direct anchorStore roots knownA clockA
      timeA)
    absent early enough terminal knownA knownB clockA clockB timeA timeB selected inHorizon ordered
  exact .inr ⟨a, b, i, j, la, lb, ta, tb, knownA, clockA, timeA, knownB, clockB, timeB, second,
    selected, result.resolve_left failed⟩

/-- Each honest store's justified checkpoint reads back its earlier finalized checkpoints.

Otherwise two runs from the anchor give direct-safety evidence, relative to the anchor.

One honest store is known at a step where its own clock reads at most the time. -/
theorem finalizedFamily_or_historical_evidence_direct
    (x : Framework.RealStsMulticastMultisetLog.Exec
      (honestNode config checks sources anchorState anchorBlock assignment genesisTimeMs anchor))
    (anchorStore : getForkchoiceStore config anchorState anchorBlock = .ok anchor)
    (sound : Invariant anchorState) (anchorSlot : anchorBlock.slot = anchorState.slot)
    (boundary : isStartSlotAtEpoch preset anchorBlock.slot = .ok true)
    (slots : 0 < config.SLOT_DURATION_MS)
    {horizon : Epoch} {last : ℕ}
    (bounded : HonestStoreEpochsBounded x horizon last)
    (roots : HeldBlockStateRootsNonzero x last)
    (absent : AnchorParentAbsent x last)
    (parameters : DirectSafety.Parameters preset) {g : ForkedBeaconState preset}
    (genesis : Genesis config checks g) (pre : Run config checks g ⟨fork, anchorState⟩)
    (early : HeldStatesBeforeUpgrade x last)
    (enough : HeldRunStakeFloor x pre horizon last)
    (terminal : HeldTerminalStakeFloor x horizon last)
    {u : ValidatorIndex} {n : ℕ} {l : Framework.RealStsMulticastMultisetLog.Local _ _ _}
    (known : (x.cfg n).nodes u = some l) {t : ℕ} (clock : (x.cfg n).clock u = some t)
    (inTime : t ≤ last) :
    (∀ w i k li lk tk, i ≤ k → (x.cfg i).nodes w = some li → (x.cfg k).nodes w = some lk →
      (x.cfg k).clock w = some tk → tk ≤ last →
      lk.st.state.getCheckpointBlock lk.st.state.justifiedCheckpoint.root
        li.st.state.finalizedCheckpoint.epoch = .ok li.st.state.finalizedCheckpoint.root) ∨
    HistoricalDirectSafetyEvidence x pre last :=
  finalized_prefix_or_accountable_direct x anchorStore (fun _ => rfl) parameters genesis pre
    anchorSlot boundary (anchor_stateRoot_nonzero_direct anchorStore roots known clock inTime)
    absent
    (fun w k l t known clock time =>
      (justified_epoch_le_horizon_direct x anchorStore sound anchorSlot slots bounded w k l t known
        clock time).1)
    early enough terminal

/-- Each honest store's justified state registers the active equivocators of its held blocks.

The store is at a step where its validator's own clock reads at most the time. -/
private def HonestActiveEquivocatorsRegistered
    (x : Framework.RealStsMulticastMultisetLog.Exec
      (honestNode config checks sources anchorState anchorBlock assignment genesisTimeMs anchor))
    (last : ℕ) : Prop :=
  ∀ w k l t (state : BeaconState preset fork), (x.cfg k).nodes w = some l →
    (x.cfg k).clock w = some t → t ≤ last →
    l.st.state.checkpointState l.st.state.justifiedCheckpoint = .ok state →
    ActiveEquivocatorsRegistered l.st.state state

/-- Honest justified states register the equivocators active in held blocks, or evidence holds.

The evidence is relative to the anchor. -/
private theorem activeEquivocatorsRegistered_or_evidence_direct
    (x : Framework.RealStsMulticastMultisetLog.Exec
      (honestNode config checks sources anchorState anchorBlock assignment genesisTimeMs anchor))
    (anchored : getForkchoiceStore config anchorState anchorBlock = .ok anchor)
    (anchorSlot : anchorBlock.slot = anchorState.slot)
    (anchorBoundary : isStartSlotAtEpoch preset anchorBlock.slot = .ok true)
    (slots : 0 < config.SLOT_DURATION_MS)
    {horizon : Epoch} {last : ℕ} (bounded : HonestStoreEpochsBounded x horizon last)
    (roots : HeldBlockStateRootsNonzero x last) (absent : AnchorParentAbsent x last)
    (parameters : DirectSafety.Parameters preset) {g : ForkedBeaconState preset}
    (genesis : Genesis config checks g) (pre : Run config checks g ⟨fork, anchorState⟩)
    (heldEarly : HeldStatesBeforeUpgrade x last)
    (enough : HeldRunStakeFloor x pre horizon last)
    (terminal : HeldTerminalStakeFloor x horizon last) :
    HonestActiveEquivocatorsRegistered x last ∨ HistoricalDirectSafetyEvidence x pre last := by
  -- With no honest store known at a step in time, every store claim is vacuous.
  by_cases some : ∃ u n l t, (x.cfg n).nodes u = some l ∧ (x.cfg n).clock u = some t ∧ t ≤ last
  swap
  · push Not at some
    exact .inl fun w k l t _ known clock inTime =>
      absurd inTime (Nat.not_le.mpr (some w k l t known clock))
  obtain ⟨u, n₀, l₀, t₀, known₀, clock₀, inTime₀⟩ := some
  have sound : Invariant anchorState := (DirectSafety.run_justified_separated pre genesis).1
  -- Each justified checkpoint reads every earlier finalized checkpoint of its store.
  rcases finalizedFamily_or_historical_evidence_direct x anchored sound anchorSlot anchorBoundary
      slots bounded roots absent parameters genesis pre heldEarly enough terminal known₀ clock₀
      inTime₀ with chain | evidence
  swap
  · exact .inr evidence
  left
  intro w k l t state known clock time stateOk root block held blockFound heldFound index _
    validator registered active
  have positive : 0 < preset.SLOTS_PER_EPOCH.toNat := parameters.slots
  have window : 2 * preset.SLOTS_PER_EPOCH.toNat ≤ preset.SLOTS_PER_HISTORICAL_ROOT.toNat := by
    have := parameters.roots
    omega
  have forward := (forwardReachableWith_direct x
    (fun _ => Store.ForwardReachableWith.anchor anchored) k w l known).1
  have nonzero : Serialization.Ssz.SszType.hashTreeRoot anchorState ≠
      .ok (Vector.replicate 32 0) := by
    rw [forward.reachable.anchorState_root]
    exact fun same => anchor_stateRoot_nonzero_direct anchored roots known₀ clock₀ inTime₀
      (Except.ok.inj same)
  -- The parent of the anchor is unknown at every earlier step, whose clock reads no more.
  have unknown : ∀ j ≤ k, ∀ lj, (x.cfg j).nodes w = some lj →
      lj.st.state.blocks[anchorBlock.parentRoot]? = none := by
    intro j le lj knownJ
    obtain ⟨tj, clockJ⟩ := clock_of_known x (i := j) (q := w) (by simp [knownJ])
    exact absent w j lj tj knownJ clockJ ((own_clock_mono x clockJ clock le).trans time)
  -- The held block reads a finalized checkpoint of an earlier store, at or past its finality.
  obtain ⟨j, jLe, lj, knownJ, read, finalLe⟩ := heldFinalized_read_direct x anchored sound
    anchorSlot anchorBoundary positive window nonzero
    (fun i li knownI => (reachable_direct x (fun _ => Store.Reachable.anchor anchored) i w li
      knownI).1) k known unknown heldFound
  have sourceWalk := Store.getCheckpointBlock_of_blocks
    (fun found => blocks_of_le_direct x jLe knownJ known found) read
  -- The justified checkpoint reads the same checkpoint.
  have walk := chain w j k lj l t jLe knownJ known clock time
  obtain ⟨base, target, baseFound, targetOk, advanced⟩ := checkpointStates_fixedChecks_direct x
    anchored known (Store.checkpointState_ok_iff.mp stateOk)
  obtain ⟨justifiedBlock, justifiedFound⟩ := forward.reachable.known_of_blockState baseFound
  obtain ⟨startSlot, -, startOk, -, -, -⟩ := Store.isAncestor_of_getCheckpointBlock read
  have epochLe : lj.st.state.finalizedCheckpoint.epoch ≤ l.st.state.justifiedCheckpoint.epoch :=
    UInt64.le_trans (checkpointsAdvance_of_le_direct x w jLe knownJ known).2.epoch_le
      (forward.reachable.finalized_le_justified sound)
  have bound : startSlot ≤ max justifiedBlock.slot target := by
    have one := (computeStartSlotAtEpoch_ok_iff.mp startOk).2
    have two := (computeStartSlotAtEpoch_ok_iff.mp targetOk).2
    have le := Nat.mul_le_mul_right preset.SLOTS_PER_EPOCH.toNat (UInt64.le_iff_toNat_le.mp epochLe)
    rw [UInt64.le_iff_toNat_le, UInt64.toNat_max]
    omega
  exact forward.registered_of_shared_checkpoint (UInt64.le_of_eq anchorSlot) sound
    (UInt64.lt_iff_toNat_lt.mpr positive) walk justifiedFound startOk bound baseFound advanced
    sourceWalk blockFound heldFound finalLe registered active

end Honest

end EthLib.Consensus.Models.Network.Direct
