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

/-! ## The stores of the fork choice on every run -/

/-- On every run, a property of stores holds of each known validator's store, in memory and on disk.

The stores of the start states have it, and every move of a store of the fork choice keeps it. -/
theorem restartNode_store {I : Store preset fork → Prop} (hstart : ∀ v, I (start v).store)
    (handles : ∀ time view s after, I s → Handles config checks sources time view s after → I after)
    (x : Framework.RealStsMulticastMultisetLog.Exec
      (confirmingRestartNode config checks sources genesisTimeMs anchorState anchorBlock assignment
        start)) (i : ℕ) (v : ValidatorIndex)
    (l : Framework.RealStsMulticastMultisetLog.Local ValidatorIndex (Message preset fork)
      (RstsState (ConfirmingState preset fork) (Message preset fork)))
    (hl : (x.cfg i).nodes v = some l) : I l.st.state.store ∧ I l.disk.state.store :=
  state_invariant_of (I := fun _ s => I s.state.store) (fun _ p => ⟨hstart p, hstart p⟩)
    (fun p t s e res hs hres => by
      cases e with
      | tick =>
        rcases hres with rfl | ⟨s', hm, rfl⟩ | ⟨m, -, rfl⟩
        · exact ⟨hs, hs, by simp⟩
        · -- A move of the store keeps the property, and a run of the rule keeps the store.
          have kept : I s'.store := by
            cases hm with
            | handles moved => exact handles _ _ _ _ hs moved
            | confirms => exact hs
          exact ⟨kept, kept, by simp⟩
        · exact ⟨hs, hs, by simp⟩
      | recv m =>
        subst hres
        exact ⟨hs, hs, by simp⟩
      | custom ev => exact ev.elim)
    -- A restart keeps the store of the fork choice.
    (fun _ _ keep _ hs => by cases keep <;> exact hs) x i v l hl

/-- Directly on the framework's runs, with no condition, for the restart of the rule.

On every run, the store of every validator whose state is known is reachable, in memory and on disk.

The stores of the start states must be reachable. -/
theorem reachable_direct
    (reach : ∀ v, Store.Reachable config anchorState anchorBlock (start v).store)
    (x : Framework.RealStsMulticastMultisetLog.Exec
      (confirmingRestartNode config checks sources genesisTimeMs anchorState anchorBlock assignment
        start)) (i : ℕ) (v : ValidatorIndex)
    (l : Framework.RealStsMulticastMultisetLog.Local ValidatorIndex (Message preset fork)
      (RstsState (ConfirmingState preset fork) (Message preset fork)))
    (hl : (x.cfg i).nodes v = some l) :
    Store.Reachable config anchorState anchorBlock l.st.state.store ∧
      Store.Reachable config anchorState anchorBlock l.disk.state.store :=
  restartNode_store reach (fun _ _ _ _ hs moved => moved.reachable hs) x i v l hl

/-- On every run, the store of every known validator is reachable with a forward clock.

It holds in memory and on disk, when the stores of the start states are so reachable. -/
theorem forwardReachable_direct
    (reach : ∀ v, Store.ForwardReachable config anchorState anchorBlock (start v).store)
    (x : Framework.RealStsMulticastMultisetLog.Exec
      (confirmingRestartNode config checks sources genesisTimeMs anchorState anchorBlock assignment
        start)) (i : ℕ) (v : ValidatorIndex)
    (l : Framework.RealStsMulticastMultisetLog.Local ValidatorIndex (Message preset fork)
      (RstsState (ConfirmingState preset fork) (Message preset fork)))
    (hl : (x.cfg i).nodes v = some l) :
    Store.ForwardReachable config anchorState anchorBlock l.st.state.store ∧
      Store.ForwardReachable config anchorState anchorBlock l.disk.state.store :=
  restartNode_store reach (fun _ _ _ _ hs moved => moved.forwardReachable hs) x i v l hl

/-- On every run, every known store is built with the setting of the checks, with a forward clock.

It holds in memory and on disk, when the stores of the start states are so built. -/
theorem forwardReachableWith_direct
    (reach : ∀ v, Store.ForwardReachableWith config checks anchorState anchorBlock (start v).store)
    (x : Framework.RealStsMulticastMultisetLog.Exec
      (confirmingRestartNode config checks sources genesisTimeMs anchorState anchorBlock assignment
        start)) (i : ℕ) (v : ValidatorIndex)
    (l : Framework.RealStsMulticastMultisetLog.Local ValidatorIndex (Message preset fork)
      (RstsState (ConfirmingState preset fork) (Message preset fork)))
    (hl : (x.cfg i).nodes v = some l) :
    Store.ForwardReachableWith config checks anchorState anchorBlock l.st.state.store ∧
      Store.ForwardReachableWith config checks anchorState anchorBlock l.disk.state.store :=
  restartNode_store reach (fun _ _ _ _ hs moved => moved.forwardReachableWith hs) x i v l hl

end EthLib.Consensus.Models.Network
