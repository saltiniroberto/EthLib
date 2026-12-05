module

public import EthLib.Consensus.Proofs.ForkChoice.RstsNodes
public import EthLib.Consensus.Proofs.Models.Network.RstsMap

/-!
# Proofs: the confirmed block of an honest validator across a restart, on runs of the rsts framework

An honest validator that runs the fast confirmation rule keeps its whole state on disk.

A restart from disk runs the specification's rule for the confirmed block after a restart.

At such a restart, the confirmed block is the finalized one, or the one confirmed on disk.

The block on disk is then in the chain of the head, not yet due for finality, and has an origin.
-/

@[expose] public section

namespace EthLib.Consensus.Models.Network

open Base

variable {preset : Preset} {fork : Fork}

/-! ## The node -/

/-- The store of the fast confirmation rule after a restart, from a store and an earlier block.

It starts from the finalized checkpoint of the store.

Its confirmed block is the one that the rule after a restart gives, from the head of the store.

When the store finds no head, or that rule fails, its confirmed block is the finalized one. -/
def restartedFcr (config : Config) (store : Store preset fork) (rootBeforeRestart : Root) :
    FastConfirmationStore :=
  -- The store of the rule that starts from the finalized checkpoint of the store.
  let fresh := getFastConfirmationStore store
  match store.getHead config with
  | .ok head =>
    match store.getRestartResilientConfirmedRoot config fresh head.root rootBeforeRestart with
    | .ok root => { fresh with confirmedRoot := root }
    -- The rule fails.
    | .error _ => fresh
  -- The store finds no head.
  | .error _ => fresh

/-- The state of an honest validator that runs the rule, rebuilt from the state on its disk.

The store of the fork choice, the slot of the last run and the record of the view stay.

The store of the rule starts again from that store, after the block confirmed on disk. -/
def restartFromDisk (config : Config)
    (disk : RstsState (ConfirmingState preset fork) (Message preset fork)) :
    RstsState (ConfirmingState preset fork) (Message preset fork) :=
  ⟨⟨disk.state.store, restartedFcr config disk.state.store disk.state.fcr.confirmedRoot,
    disk.state.lastSlot⟩, disk.view⟩

/-- Honest validators that run the fast confirmation rule, with its restart, in the framework.

The disk holds the whole state, so a restart with memory intact changes nothing.

A restart from disk keeps the state on disk, but starts the store of the rule again from its store.

The block that the rule after a restart gives, from the block confirmed on disk, is then confirmed.
-/
abbrev confirmingRestartNode (config : Config) (checks : SignatureChecks)
    (sources : BlockSources preset fork) (genesisTimeMs : UInt64)
    (anchorState : BeaconState preset fork) (anchorBlock : BeaconBlock preset fork)
    (assignment : Assignment preset) (start : ValidatorIndex → ConfirmingState preset fork) :
    Framework.RealStsMulticastMultisetLog.Protocol ValidatorIndex (Message preset fork)
      (RstsState (ConfirmingState preset fork) (Message preset fork)) Empty :=
  { confirmingNode config checks sources genesisTimeMs anchorState anchorBlock assignment start with
    -- The disk holds the whole state.
    --
    -- It is both stores, the slot of the last run and the record of the view.
    persist := fun s => s
    -- With memory intact the state stays.
    --
    -- From disk, only the store of the rule changes.
    --
    -- No reaction runs at a restart, so the store is not ticked.
    --
    -- The rule then reads the slot of the store on disk.
    restart := fun _ keep s => if keep then s else restartFromDisk config s }

variable {config : Config} {checks : SignatureChecks} {sources : BlockSources preset fork}
  {genesisTimeMs : UInt64} {anchorState : BeaconState preset fork}
  {anchorBlock : BeaconBlock preset fork} {assignment : Assignment preset}
  {start : ValidatorIndex → ConfirmingState preset fork}

end EthLib.Consensus.Models.Network
