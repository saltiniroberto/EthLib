module

public import EthLib.Consensus.Proofs.ForkChoice.RstsDirectPins

/-!
# Proofs: a root viable at one time in up-to-date honest stores, on rsts runs

Each store is read right after a tick of its own, where it meets the receiver condition.

The condition holds since `since`, the time from which the call that needs it reads the receivers.
-/

@[expose] public section

namespace EthLib.Consensus.Models.Network.Direct

open Base Uint64 Models Serialization.Ssz

variable {preset : Preset} {fork : Fork}

variable {config : Config} {checks : SignatureChecks} {sources : BlockSources preset fork}
  {anchorState : BeaconState preset fork} {anchorBlock : BeaconBlock preset fork}
  {assignment : Assignment preset} {genesisTimeMs : UInt64} {anchor : Store preset fork}

/-! ## The root at one reading of each honest store -/

/-- The root is viable in every up-to-date honest store read at one time.

It is below the store's justified block, or in its filtered tree with its justified epoch bounded.

Each store is read right after its own tick, where it meets the receiver condition since `since`.

Only head reads that succeed count. -/
def RootViableAt
    (x : Framework.RealStsMulticastMultisetLog.Exec
      (honestNode config checks sources anchorState anchorBlock assignment genesisTimeMs anchor))
    (GST ΔW : ℕ) (root : Root) (since T : ℕ) (bound : Epoch) : Prop :=
  ∀ w k l (nodes : List ForkChoiceNode) (hd : ForkChoiceNode), x.lbl k = .tick w →
    (x.cfg (k + 1)).nodes w = some l → (x.cfg (k + 1)).clock w = some T →
    ReceiverCondition x GST ΔW w since k T →
    UpToDate config checks sources T l.st.view l.st.state →
    l.st.state.getHead config = .ok hd →
    l.st.state.getFilteredNodeTree config = .ok nodes →
    l.st.state.isAncestor ⟨l.st.state.justifiedCheckpoint.root, .pending⟩ ⟨root, .pending⟩ =
        .ok true ∨
      ((⟨root, .pending⟩ : ForkChoiceNode) ∈ nodes ∧ l.st.state.justifiedCheckpoint.epoch ≤ bound)

/-- The root is viable in every up-to-date honest store read from the first time to the last.

It is below the store's justified block, or in its filtered tree.

Each store is read right after its own tick, where it meets the receiver condition since `since`.

Only head reads that succeed count. -/
def RootViableFrom
    (x : Framework.RealStsMulticastMultisetLog.Exec
      (honestNode config checks sources anchorState anchorBlock assignment genesisTimeMs anchor))
    (GST ΔW : ℕ) (root : Root) (since first last : ℕ) : Prop :=
  ∀ w k l T (nodes : List ForkChoiceNode) (hd : ForkChoiceNode), x.lbl k = .tick w →
    (x.cfg (k + 1)).nodes w = some l → (x.cfg (k + 1)).clock w = some T → first ≤ T → T ≤ last →
    ReceiverCondition x GST ΔW w since k T →
    UpToDate config checks sources T l.st.view l.st.state →
    l.st.state.getHead config = .ok hd →
    l.st.state.getFilteredNodeTree config = .ok nodes →
    l.st.state.isAncestor ⟨l.st.state.justifiedCheckpoint.root, .pending⟩ ⟨root, .pending⟩ =
        .ok true ∨
      (⟨root, .pending⟩ : ForkChoiceNode) ∈ nodes

/-- Each near honest head of the interval omits at most the exit reserve per full window epoch.

A receiver is near when its store epoch is at most two epochs after `parentEpoch`.

The window starts at the given slot and ends at the slot before the store's current slot.

Each receiver meets the receiver condition since `since` at the last tick before its step. -/
def ReceiverWindowExitsNear
    (x : Framework.RealStsMulticastMultisetLog.Exec
      (honestNode config checks sources anchorState anchorBlock assignment genesisTimeMs anchor))
    (ΔW : ℕ) (parentEpoch : Epoch) (source : BeaconState preset fork) (firstSlot : Slot)
    (since first last : ℕ) : Prop :=
  ReceiverWindowExitsNearWith x ΔW parentEpoch source firstSlot since first last
    (exitReserve config source)

/-- Each up-to-date honest store with an early justified checkpoint has it comparable with the root.

This is the checkpoint-consistency half of the root's viability, for early checkpoints only.

Each store is read right after its own tick, where it meets the receiver condition since `since`.

Its time is its clock's reading there, from the first time to the last. -/
def EarlyJustifiedConsistent
    (x : Framework.RealStsMulticastMultisetLog.Exec
      (honestNode config checks sources anchorState anchorBlock assignment genesisTimeMs anchor))
    (GST ΔW : ℕ) (root : Root) (epoch : Epoch) (since first last : ℕ) : Prop :=
  ∀ w k l T, x.lbl k = .tick w →
    (x.cfg (k + 1)).nodes w = some l → (x.cfg (k + 1)).clock w = some T → first ≤ T → T ≤ last →
    ReceiverCondition x GST ΔW w since k T →
    UpToDate config checks sources T l.st.view l.st.state →
    -- An early checkpoint has an epoch at most the given one.
    l.st.state.justifiedCheckpoint.epoch ≤ epoch →
    -- The justified block descends from the root, or the root descends from the justified block.
    l.st.state.isAncestor ⟨l.st.state.justifiedCheckpoint.root, .pending⟩ ⟨root, .pending⟩ =
        .ok true ∨
      l.st.state.isAncestor ⟨root, .pending⟩ ⟨l.st.state.justifiedCheckpoint.root, .pending⟩ =
        .ok true

/-- Each up-to-date honest store keeps a root that strictly descends from its justified block.

This says that the root keeps a viable leaf, the other half of the root's viability.

Each store is read right after its own tick, where it meets the receiver condition since `since`.

Its time is its clock's reading there, from the first time to the last. -/
def RootKeepsViableLeaf
    (x : Framework.RealStsMulticastMultisetLog.Exec
      (honestNode config checks sources anchorState anchorBlock assignment genesisTimeMs anchor))
    (GST ΔW : ℕ) (root : Root) (since first last : ℕ) : Prop :=
  ∀ w k l T (nodes : List ForkChoiceNode), x.lbl k = .tick w →
    (x.cfg (k + 1)).nodes w = some l → (x.cfg (k + 1)).clock w = some T → first ≤ T → T ≤ last →
    ReceiverCondition x GST ΔW w since k T →
    UpToDate config checks sources T l.st.view l.st.state →
    l.st.state.getFilteredNodeTree config = .ok nodes →
    l.st.state.isAncestor ⟨root, .pending⟩ ⟨l.st.state.justifiedCheckpoint.root, .pending⟩ =
      .ok true →
    root ≠ l.st.state.justifiedCheckpoint.root →
    -- The root stays in the store's filtered tree.
    --
    -- The filtered tree keeps such a block when a viable leaf descends from it.
    (⟨root, .pending⟩ : ForkChoiceNode) ∈ nodes

end EthLib.Consensus.Models.Network.Direct
