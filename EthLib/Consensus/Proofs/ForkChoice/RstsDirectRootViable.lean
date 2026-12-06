module

public import EthLib.Consensus.Proofs.ForkChoice.RstsDirectPins

/-!
# Proofs: a root viable at one time in up-to-date honest stores, on rsts runs

Each store is read right after a tick of its own, restarted long enough before it.

It is also restarted long enough before its ticks at slot starts up to its reading.

It is up at a step where its clock reads the first time, the reading of the call that needs it.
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

Each store is read right after a tick of its own, restarted long enough before it and slot starts.

It is up at a step where its clock reads the first time, and only head reads that succeed count. -/
def RootViableAt
    (x : Framework.RealStsMulticastMultisetLog.Exec
      (honestNode config checks sources anchorState anchorBlock assignment genesisTimeMs anchor))
    (GST ΔW : ℕ) (root : Root) (first T : ℕ) (bound : Epoch) : Prop :=
  ∀ w k l (nodes : List ForkChoiceNode) (hd : ForkChoiceNode), x.lbl k = .tick w →
    RestartsBefore x GST ΔW k w →
    (x.cfg (k + 1)).nodes w = some l → (x.cfg (k + 1)).clock w = some T →
    RestartsFromSlots x GST ΔW w T →
    (∃ i, (x.cfg i).clock w = some first ∧ (x.cfg i).nodes w ≠ none ∧ w ∉ (x.cfg i).crashed) →
    UpToDate config checks sources T l.st.view l.st.state →
    l.st.state.getHead config = .ok hd →
    l.st.state.getFilteredNodeTree config = .ok nodes →
    l.st.state.isAncestor ⟨l.st.state.justifiedCheckpoint.root, .pending⟩ ⟨root, .pending⟩ =
        .ok true ∨
      ((⟨root, .pending⟩ : ForkChoiceNode) ∈ nodes ∧ l.st.state.justifiedCheckpoint.epoch ≤ bound)

end EthLib.Consensus.Models.Network.Direct
