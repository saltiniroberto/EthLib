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

/-! ## The rule after a restart, at a result -/

/-- At a result, the confirmed block after a restart is the one of the store of the rule.

Or it is the block confirmed before, not yet due for finality and in the chain of the head. -/
theorem restartRoot_of_eq_ok {store : Store preset fork} {fcr : FastConfirmationStore}
    {head rootBeforeRestart root : Root}
    (h : store.getRestartResilientConfirmedRoot config fcr head rootBeforeRestart = .ok root) :
    root = fcr.confirmedRoot ∨ root = rootBeforeRestart ∧
      store.blockShouldBeFinalized config rootBeforeRestart = .ok false ∧
      store.isAncestor ⟨head, .pending⟩ ⟨rootBeforeRestart, .pending⟩ = .ok true := by
  unfold Store.getRestartResilientConfirmedRoot at h
  simp only [bind, Except.bind, pure, Except.pure] at h
  cases before : store.block rootBeforeRestart with
  | error e => simp [before] at h
  | ok beforeBlock =>
  cases confirmed : store.block fcr.confirmedRoot with
  | error e => simp [before, confirmed] at h
  | ok confirmedBlock =>
  simp only [before, confirmed] at h
  -- The block before is at most as recent as the confirmed block, which stays.
  by_cases older : beforeBlock.slot ≤ confirmedBlock.slot
  · simp only [older, ↓reduceIte, Except.ok.injEq] at h
    exact .inl h.symm
  simp only [older, ↓reduceIte] at h
  cases due : store.blockShouldBeFinalized config rootBeforeRestart with
  | error e => simp [due] at h
  | ok due' =>
  -- A block due for finality leaves the confirmed block.
  cases due' with
  | true =>
    simp only [due, ↓reduceIte, Except.ok.injEq] at h
    exact .inl h.symm
  | false =>
  simp only [due, Bool.false_eq_true, ↓reduceIte] at h
  cases onChain : store.isAncestor ⟨head, .pending⟩ ⟨rootBeforeRestart, .pending⟩ with
  | error e => simp [onChain] at h
  | ok onChain' =>
  -- A block off the chain of the head leaves the confirmed block.
  cases onChain' with
  | false =>
    simp only [onChain, Bool.not_false, ↓reduceIte, Except.ok.injEq] at h
    exact .inl h.symm
  | true =>
    simp only [onChain, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Except.ok.injEq] at h
    exact .inr ⟨h.symm, rfl, rfl⟩

/-- After a restart, the confirmed block of the rule is the finalized block of the store.

Or the store finds a head, and the rule after a restart gives the block confirmed before.

That block is then not yet due for finality, and in the chain of the head. -/
theorem restartedFcr_confirmedRoot (store : Store preset fork) (rootBeforeRestart : Root) :
    (restartedFcr config store rootBeforeRestart).confirmedRoot =
        (getFastConfirmationStore store).confirmedRoot ∨
      ∃ head, store.getHead config = .ok head ∧
        (restartedFcr config store rootBeforeRestart).confirmedRoot = rootBeforeRestart ∧
        store.getRestartResilientConfirmedRoot config (getFastConfirmationStore store) head.root
          rootBeforeRestart = .ok rootBeforeRestart ∧
        store.isAncestor ⟨head.root, .pending⟩ ⟨rootBeforeRestart, .pending⟩ = .ok true ∧
        store.blockShouldBeFinalized config rootBeforeRestart = .ok false := by
  cases found : store.getHead config with
  | error e =>
    left
    simp only [restartedFcr, found]
  | ok head =>
  cases ruled : store.getRestartResilientConfirmedRoot config (getFastConfirmationStore store)
      head.root rootBeforeRestart with
  | error e =>
    left
    simp only [restartedFcr, found, ruled]
  | ok root =>
  have value : (restartedFcr config store rootBeforeRestart).confirmedRoot = root := by
    simp only [restartedFcr, found, ruled]
  rw [value]
  rcases restartRoot_of_eq_ok ruled with fresh | ⟨rfl, notDue, ancestor⟩
  · exact .inl fresh
  · exact .inr ⟨head, rfl, rfl, ruled, ancestor, notDue⟩

/-! ## Where a confirmed block comes from -/

/-- A block is a confirmed block of the validator `p` from before step `i` of a run.

It is the confirmed block of the start state of `p`, or a run of the rule at a tick of `p` gave it.

Or a restart of `p` from its disk set it, as the finalized block of the store on disk. -/
def ConfirmedBefore
    (x : Framework.RealStsMulticastMultisetLog.Exec
      (confirmingRestartNode config checks sources genesisTimeMs anchorState anchorBlock assignment
        start)) (p : ValidatorIndex) (i : ℕ) (root : Root) : Prop :=
  root = (start p).fcr.confirmedRoot ∨
    -- A run of the rule at a tick, at the start of a slot, with the clock of the store in it.
    (∃ j < i, x.lbl j = .tick p ∧ ∃ l l' t, (x.cfg j).nodes p = some l ∧
      (x.cfg (j + 1)).nodes p = some l' ∧ (x.cfg j).clock p = some t ∧
      ∃ slot, IsSlotStart config genesisTimeMs slot t ∧
        l.st.state.store.getCurrentSlot config = .ok slot ∧
        (∃ optimistic, l.st.state.store.onFastConfirmation config optimistic l.st.state.fcr =
          .ok l'.st.state.fcr) ∧
        root = l'.st.state.fcr.confirmedRoot) ∨
    -- A restart from disk that left the finalized block of the store on disk as confirmed.
    ∃ j < i, x.lbl j = .restart p false ∧ ∃ l l', (x.cfg j).nodes p = some l ∧
      (x.cfg (j + 1)).nodes p = some l' ∧ root = l.disk.state.store.finalizedCheckpoint.root ∧
      l'.st.state.fcr.confirmedRoot = root

/-- A confirmed block from before a step is a confirmed block from before every later step. -/
theorem ConfirmedBefore.mono
    {x : Framework.RealStsMulticastMultisetLog.Exec
      (confirmingRestartNode config checks sources genesisTimeMs anchorState anchorBlock assignment
        start)} {p : ValidatorIndex} {i k : ℕ} {root : Root} (le : i ≤ k)
    (h : ConfirmedBefore x p i root) : ConfirmedBefore x p k root := by
  rcases h with h | ⟨j, lt, rest⟩ | ⟨j, lt, rest⟩
  · exact .inl h
  · exact .inr (.inl ⟨j, Nat.lt_of_lt_of_le lt le, rest⟩)
  · exact .inr (.inr ⟨j, Nat.lt_of_lt_of_le lt le, rest⟩)

/-- Directly on the framework's runs, with no condition: the origin of every confirmed block.

At each step of every run, take a validator whose state is known.

Its confirmed block is one of its confirmed blocks from before that step, in memory and on disk. -/
theorem confirmedBefore_of_nodes
    (x : Framework.RealStsMulticastMultisetLog.Exec
      (confirmingRestartNode config checks sources genesisTimeMs anchorState anchorBlock assignment
        start)) :
    ∀ i p l, (x.cfg i).nodes p = some l →
      ConfirmedBefore x p i l.st.state.fcr.confirmedRoot ∧
        ConfirmedBefore x p i l.disk.state.fcr.confirmedRoot
  | 0 => by
    intro p l hp
    have := x.init.1 p
    rw [getElem_eq_nodes, hp] at this
    cases this
  | i + 1 => by
    intro p l' hp
    have before := confirmedBefore_of_nodes x i
    have later : ∀ {root}, ConfirmedBefore x p i root → ConfirmedBefore x p (i + 1) root :=
      ConfirmedBefore.mono (Nat.le_succ i)
    rcases step_local (x.step i) hp with same | ⟨na, l, t, res, acted, hl, ht, hres, hst, hdisk⟩ |
        ⟨na, k, l, t, res, -, hl, -, hres, hst, hdisk⟩ | ⟨keep, t, -, -, -, rfl⟩ |
        ⟨keep, l, t, restarted, -, hl, hst, hdisk⟩
    · exact ⟨later (before p l' same).1, later (before p l' same).2⟩
    · -- A completed reaction: the memory and the disk hold its new state.
      have hdisk : l'.disk = l'.st := by rw [hdisk, hst]
      rw [hdisk]
      suffices ConfirmedBefore x p (i + 1) l'.st.state.fcr.confirmedRoot from ⟨this, this⟩
      cases na with
      | tick =>
        have ticked : x.lbl i = .tick p := by
          rcases acted with ⟨ticked, -⟩ | ⟨e, -, wrong⟩ | ⟨ev, -, wrong⟩
          · exact ticked
          · cases wrong
          · cases wrong
        rcases hres with rfl | ⟨s', hm, rfl⟩ | ⟨m, -, rfl⟩
        · rw [hst]
          exact later (before p l hl).1
        · rcases hm.fcr_eq_or with ⟨same, -⟩ | ⟨slot, slotStart, -, -, -, current, -, ran, -⟩
          · rw [hst]
            show ConfirmedBefore x p (i + 1) s'.fcr.confirmedRoot
            rw [same]
            exact later (before p l hl).1
          · -- A run of the rule at this tick.
            refine .inr (.inl ⟨i, Nat.lt_succ_self i, ticked, l, l', t, hl, hp, ht, slot,
              slotStart, current, ?_, rfl⟩)
            rw [hst]
            exact ran
        · rw [hst]
          exact later (before p l hl).1
      | deliver e =>
        subst hres
        rw [hst]
        exact later (before p l hl).1
      | custom ev => exact ev.elim
    · -- A crash during a reaction: the memory stays, and the node writes nothing to its disk.
      have kept : l'.disk = l.disk := by
        rcases hdisk with kept | ⟨d, written, -⟩
        · exact kept
        · cases na with
          | tick => rcases hres with rfl | ⟨s', -, rfl⟩ | ⟨m, -, rfl⟩ <;> simp at written
          | deliver e =>
            subst hres
            simp at written
          | custom ev => exact ev.elim
      rw [hst, kept]
      exact ⟨later (before p l hl).1, later (before p l hl).2⟩
    · -- The validator comes online with its start state.
      exact ⟨.inl rfl, .inl rfl⟩
    · -- A restart.
      rw [hdisk]
      refine ⟨?_, later (before p l hl).2⟩
      cases keep with
      | true =>
        rw [hst]
        exact later (before p l hl).1
      | false =>
        rw [hst]
        show ConfirmedBefore x p (i + 1)
          (restartedFcr config l.disk.state.store l.disk.state.fcr.confirmedRoot).confirmedRoot
        rcases restartedFcr_confirmedRoot (config := config) l.disk.state.store
            l.disk.state.fcr.confirmedRoot with fresh | ⟨-, -, kept, -⟩
        · -- The finalized block of the store on disk, which this restart left.
          have left :
              l'.st.state.fcr.confirmedRoot = l.disk.state.store.finalizedCheckpoint.root := by
            rw [hst]
            exact fresh
          rw [fresh]
          exact .inr (.inr ⟨i, Nat.lt_succ_self i, restarted, l, l', hl, hp, rfl, left⟩)
        · rw [kept]
          exact later (before p l hl).2

/-! ## The confirmed block after a restart from disk -/

/-- At a restart from disk of a validator whose state was known, on every run with no condition.

The store is the one on disk, and the confirmed block is its finalized one or the one on disk.

In the second case the store finds a head, and the rule after a restart gives that block.

That block is in the chain of the head, not yet due for finality, and a confirmed block from before.
-/
theorem restart_confirmedRoot
    (x : Framework.RealStsMulticastMultisetLog.Exec
      (confirmingRestartNode config checks sources genesisTimeMs anchorState anchorBlock assignment
        start)) {i : ℕ} {p : ValidatorIndex} (restarts : x.lbl i = .restart p false)
    {l l' : Framework.RealStsMulticastMultisetLog.Local ValidatorIndex (Message preset fork)
      (RstsState (ConfirmingState preset fork) (Message preset fork))}
    (before : (x.cfg i).nodes p = some l) (after : (x.cfg (i + 1)).nodes p = some l') :
    l'.st.state.store = l.disk.state.store ∧
      (l'.st.state.fcr.confirmedRoot = (getFastConfirmationStore l'.st.state.store).confirmedRoot ∨
        ∃ head, l'.st.state.store.getHead config = .ok head ∧
          l'.st.state.fcr.confirmedRoot = l.disk.state.fcr.confirmedRoot ∧
          l'.st.state.store.getRestartResilientConfirmedRoot config
            (getFastConfirmationStore l'.st.state.store) head.root l.disk.state.fcr.confirmedRoot =
            .ok l.disk.state.fcr.confirmedRoot ∧
          l'.st.state.store.isAncestor ⟨head.root, .pending⟩
            ⟨l.disk.state.fcr.confirmedRoot, .pending⟩ = .ok true ∧
          l'.st.state.store.blockShouldBeFinalized config l.disk.state.fcr.confirmedRoot =
            .ok false ∧
          ConfirmedBefore x p i l.disk.state.fcr.confirmedRoot) := by
  -- The step is a restart from disk of the validator, whose state was known.
  have stepped := x.step i
  rw [restarts] at stepped
  obtain ⟨-, t, -, moved⟩ := stepped
  have hl : (x.cfg i)[p] = some l := before
  rw [moved] at after
  have after : some ({ l with st := restartFromDisk config l.disk } :
      Framework.RealStsMulticastMultisetLog.Local ValidatorIndex (Message preset fork)
        (RstsState (ConfirmingState preset fork) (Message preset fork))) = some l' := by
    rw [← after]
    simp [Framework.RealStsMulticastMultisetLog.Config.setNode, hl]
  cases after
  refine ⟨rfl, ?_⟩
  rcases restartedFcr_confirmedRoot (config := config) l.disk.state.store
      l.disk.state.fcr.confirmedRoot with fresh | ⟨head, found, kept, ruled, ancestor, notDue⟩
  · exact .inl fresh
  · exact .inr ⟨head, found, kept, ruled, ancestor, notDue,
      (confirmedBefore_of_nodes x i p l before).2⟩

end EthLib.Consensus.Models.Network
