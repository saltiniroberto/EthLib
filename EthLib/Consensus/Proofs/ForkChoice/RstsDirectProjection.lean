module

public import EthLib.Consensus.Proofs.Models.Network.RstsProjection
public import EthLib.Consensus.Proofs.Models.Network.RstsMap
public import EthLib.Consensus.Proofs.ForkChoice.RstsRestart
public import EthLib.Consensus.Proofs.ForkChoice.RstsDirectTime
public import EthLib.Consensus.Proofs.ForkChoice.RstsDirectObligations

/-!
# Proofs: the runs of the fast confirmation rule's validators, read as runs of the fork choice

A state of a validator that also runs the rule is read as its store and its record of the view.

Every run of either node of the rule then reads as a run of the node of the fork choice.

The labels, stamps, clocks, views and wire stay, and a tick that runs the rule does nothing.

This needs every validator to start from the store from which the node of the fork choice starts.

The delivery and the relay of gossip hold on the run read so exactly when they hold on the run.
-/

@[expose] public section

namespace EthLib.Consensus.Models.Network.Direct

open Framework.RealStsMulticastMultisetLog
open Base

variable {preset : Preset} {fork : Fork}

/-! ## A state of the rule read as a state of the fork choice -/

/-- A state of a validator that runs the rule, read as a state of the fork choice.

It is the store of the fork choice and the record of the view. -/
def projectState (s : RstsState (ConfirmingState preset fork) (Message preset fork)) :
    RstsState (Store preset fork) (Message preset fork) :=
  ⟨s.state.store, s.view⟩

variable {config : Config} {checks : SignatureChecks} {sources : BlockSources preset fork}
  {genesisTimeMs : UInt64} {anchorState : BeaconState preset fork}
  {anchorBlock : BeaconBlock preset fork} {assignment : Assignment preset}
  {start : ValidatorIndex → ConfirmingState preset fork} {anchor : Store preset fork}

/-- The node of the rule reads as the node of the fork choice, when every start store is `anchor`.

A tick that runs the rule, or does nothing, reads as a tick that does nothing.

A tick that handles messages, or sends one, reads as the same tick of the fork choice. -/
theorem simulates_confirming (hstart : ∀ v, (start v).store = anchor) :
    Simulates (confirmingNode config checks sources genesisTimeMs anchorState anchorBlock
      assignment start)
      (honestNode config checks sources anchorState anchorBlock assignment genesisTimeMs anchor)
      projectState where
  init t p := by simp [projectState, Protocol.toRsts, hstart]
  persist s := rfl
  restart t keep s := rfl
  enabled t s ev := ev.elim
  step p t s e res h := by
    cases e with
    | tick =>
      rcases h with rfl | ⟨s', hm, rfl⟩ | ⟨m, hs, rfl⟩
      · exact .inl rfl
      · cases hm with
        | handles handled => exact .inr (.inl ⟨_, handled, rfl⟩)
        | confirms => exact .inl rfl
      · exact .inr (.inr ⟨m, hs, rfl⟩)
    | recv m => subst h; rfl
    | custom ev => exact ev.elim

/-- The node of the rule with its restart reads as the node of the fork choice, likewise.

A restart from disk keeps the store of the fork choice and the record of the view. -/
theorem simulates_restart (hstart : ∀ v, (start v).store = anchor) :
    Simulates (confirmingRestartNode config checks sources genesisTimeMs anchorState anchorBlock
      assignment start)
      (honestNode config checks sources anchorState anchorBlock assignment genesisTimeMs anchor)
      projectState where
  init := (simulates_confirming hstart).init
  persist s := rfl
  restart t keep s := by cases keep <;> rfl
  enabled t s ev := ev.elim
  step := (simulates_confirming hstart).step

/-! ## The runs read as runs of the fork choice -/

/-- A run of the node of the rule, read as a run of the node of the fork choice.

Every validator starts from the store `anchor`. -/
noncomputable def honestRun (hstart : ∀ v, (start v).store = anchor)
    (x : Exec (confirmingNode config checks sources genesisTimeMs anchorState anchorBlock
      assignment start)) :
    Exec (honestNode config checks sources anchorState anchorBlock assignment genesisTimeMs
      anchor) :=
  mapRun (simulates_confirming hstart) x

/-- A run of the node of the rule with its restart, read as a run of the node of the fork choice.

Every validator starts from the store `anchor`. -/
noncomputable def restartHonestRun (hstart : ∀ v, (start v).store = anchor)
    (x : Exec (confirmingRestartNode config checks sources genesisTimeMs anchorState anchorBlock
      assignment start)) :
    Exec (honestNode config checks sources anchorState anchorBlock assignment genesisTimeMs
      anchor) :=
  mapRun (simulates_restart hstart) x

/-- The run read as a run of the fork choice has the run's observed readings, each state read. -/
theorem honestRun_toObservedRun (hstart : ∀ v, (start v).store = anchor)
    (x : Exec (confirmingNode config checks sources genesisTimeMs anchorState anchorBlock
      assignment start)) :
    (honestRun hstart x).toObservedRun = x.toObservedRun.map (mapLocal projectState) :=
  rfl

/-- Each configuration of the run read as a run of the fork choice is the run's, each state read. -/
theorem honestRun_cfg (hstart : ∀ v, (start v).store = anchor)
    (x : Exec (confirmingNode config checks sources genesisTimeMs anchorState anchorBlock
      assignment start)) (i : ℕ) :
    (honestRun hstart x).cfg i = mapCfg projectState (x.cfg i) :=
  rfl

/-- A validator's local state in the run read as a run of the fork choice is its state read. -/
theorem honestRun_nodes (hstart : ∀ v, (start v).store = anchor)
    (x : Exec (confirmingNode config checks sources genesisTimeMs anchorState anchorBlock
      assignment start)) (i : ℕ) (v : ValidatorIndex) :
    ((honestRun hstart x).cfg i).nodes v = ((x.cfg i).nodes v).map (mapLocal projectState) :=
  rfl

/-- The run with restarts read as a run of the fork choice has the run's readings, each state read.
-/
theorem restartHonestRun_toObservedRun (hstart : ∀ v, (start v).store = anchor)
    (x : Exec (confirmingRestartNode config checks sources genesisTimeMs anchorState anchorBlock
      assignment start)) :
    (restartHonestRun hstart x).toObservedRun = x.toObservedRun.map (mapLocal projectState) :=
  rfl

/-- A validator's local state in the run with restarts read so is its state read. -/
theorem restartHonestRun_nodes (hstart : ∀ v, (start v).store = anchor)
    (x : Exec (confirmingRestartNode config checks sources genesisTimeMs anchorState anchorBlock
      assignment start)) (i : ℕ) (v : ValidatorIndex) :
    ((restartHonestRun hstart x).cfg i).nodes v =
      ((x.cfg i).nodes v).map (mapLocal projectState) :=
  rfl

/-! ## The delivery and the relay of gossip on a run read as a run of the fork choice -/

/-- The delivery holds on a run of the fork choice read off a run of the rule, exactly when on it.

The run of the fork choice is any whose observed run is the run's, each state read.

The ticks that the delivery reads are labels, which the reading keeps. -/
theorem delivery_iff_of_observed
    {x : Exec (confirmingNode config checks sources genesisTimeMs anchorState anchorBlock assignment
      start)}
    {y : Exec (honestNode config checks sources anchorState anchorBlock assignment genesisTimeMs
      anchor)}
    (hy : y.toObservedRun = x.toObservedRun.map (mapLocal projectState)) (GST Δ ΔW : ℕ) :
    Delivery y GST Δ ΔW ↔ Delivery x GST Δ ΔW := by
  unfold Delivery
  rw [hy]
  exact and_congr
    (networkSynchrony_map _ _ TickStep TickStep (fun _ _ => Iff.rfl) _)
    (catchUpAfterRestart_map _ _ TickStep TickStep (fun _ _ => Iff.rfl) _ _)

/-- The relay of gossip holds on a run of the fork choice read off a run of the rule, as on the run.

The run of the fork choice is any whose observed run is the run's, each state read.

The relay reads the record of the view, which the reading keeps, and the labels, clocks and wire. -/
theorem relaysWithin_iff_of_observed
    {x : Exec (confirmingNode config checks sources genesisTimeMs anchorState anchorBlock assignment
      start)}
    {y : Exec (honestNode config checks sources anchorState anchorBlock assignment genesisTimeMs
      anchor)}
    (hy : y.toObservedRun = x.toObservedRun.map (mapLocal projectState))
    (gossiped : Message preset fork → Prop) (ΔR : ℕ) :
    RelaysWithin gossiped ΔR y ↔ RelaysWithin gossiped ΔR x := by
  have hcfg : ∀ i, y.cfg i = (x.toObservedRun.map (mapLocal projectState)).cfg i :=
    fun i => by rw [← hy]
  have hlbl : ∀ j, y.lbl j = x.lbl j := fun j => by
    have := congrArg ObservedRun.lbl hy
    exact congrFun this j
  unfold RelaysWithin
  simp only [hcfg, hlbl, ObservedRun.map, Option.map_eq_some_iff]
  constructor
  · intro h i v l t m hl ht hm hg
    exact h i v (mapLocal projectState l) t m ⟨l, hl, rfl⟩ ht hm hg
  · rintro h i v _ t m ⟨l, hl, rfl⟩ ht hm hg
    exact h i v l t m hl ht hm hg

/-- The clock conditions, the restarts and the coming online read the same on both runs.

The run of the fork choice is any whose observed run is the run's, each state read. -/
theorem readings_iff_of_observed
    {x : Exec (confirmingNode config checks sources genesisTimeMs anchorState anchorBlock assignment
      start)}
    {y : Exec (honestNode config checks sources anchorState anchorBlock assignment genesisTimeMs
      anchor)}
    (hy : y.toObservedRun = x.toObservedRun.map (mapLocal projectState)) :
    (ClockAtTime y.toObservedRun ↔ ClockAtTime x.toObservedRun) ∧
    (ActsWithinSkew 0 y.toObservedRun ↔ ActsWithinSkew 0 x.toObservedRun) ∧
    (NoCrashDuring y.toObservedRun ↔ NoCrashDuring x.toObservedRun) ∧
    (∀ GST ΔW k u, RestartsBefore y GST ΔW k u ↔ RestartsBefore x GST ΔW k u) ∧
    (∀ u n t, ComesOnlineAt y u n t ↔ ComesOnlineAt x u n t) := by
  have hcfg : ∀ i, y.cfg i = (x.toObservedRun.map (mapLocal projectState)).cfg i :=
    fun i => by rw [← hy]
  have hlbl : ∀ j, y.lbl j = x.lbl j := fun j => congrFun (congrArg ObservedRun.lbl hy) j
  have hst : ∀ j, y.stamp j = x.stamp j := fun j => congrFun (congrArg ObservedRun.stamp hy) j
  refine ⟨by rw [hy]; exact clockWithinSkew_map _ _ _ _, by rw [hy]; exact actsWithinSkew_map _ _ _,
    by rw [hy]; exact noCrashDuring_map _ _, fun GST ΔW k u => ?_, fun u n t => ?_⟩
  · unfold RestartsBefore
    simp only [hlbl, hst]
  · unfold ComesOnlineAt
    simp only [hcfg, ObservedRun.map, Option.map_eq_none_iff, ne_eq]

/-- The delivery holds on a run of the fork choice read off a run with restarts, as its parts on it.

Its two parts are the delivery at ticks and the delivery again after restarts.

The delivery itself is stated over the runs of a node of the form `P.toRsts start`.

The node with restarts is not of that form, so its two conditions are stated on its observed run. -/
theorem delivery_iff_of_restart_observed
    {x : Exec (confirmingRestartNode config checks sources genesisTimeMs anchorState anchorBlock
      assignment start)}
    {y : Exec (honestNode config checks sources anchorState anchorBlock assignment genesisTimeMs
      anchor)}
    (hy : y.toObservedRun = x.toObservedRun.map (mapLocal projectState)) (GST Δ ΔW : ℕ) :
    Delivery y GST Δ ΔW ↔
      (NetworkSynchrony TickStep (syncDeadline (GST : ℝ) (fun _ => (Δ : ℝ))) x.toObservedRun ∧
        CatchUpAfterRestart TickStep (syncDeadline (GST : ℝ) (fun _ => (Δ : ℝ)))
          (syncDeadline (GST : ℝ) (fun _ => (ΔW : ℝ))) x.toObservedRun) := by
  unfold Delivery
  rw [hy]
  exact and_congr
    (networkSynchrony_map _ _ TickStep TickStep (fun _ _ => Iff.rfl) _)
    (catchUpAfterRestart_map _ _ TickStep TickStep (fun _ _ => Iff.rfl) _ _)

/-! ## The same on the runs read by `honestRun` and `restartHonestRun` -/

/-- The delivery holds on the run read as a run of the fork choice exactly when on the run. -/
theorem delivery_honestRun (hstart : ∀ v, (start v).store = anchor)
    (x : Exec (confirmingNode config checks sources genesisTimeMs anchorState anchorBlock
      assignment start)) (GST Δ ΔW : ℕ) :
    Delivery (honestRun hstart x) GST Δ ΔW ↔ Delivery x GST Δ ΔW :=
  delivery_iff_of_observed (honestRun_toObservedRun hstart x) GST Δ ΔW

/-- The relay of gossip holds on the run read as a run of the fork choice exactly when on the run.
-/
theorem relaysWithin_honestRun (hstart : ∀ v, (start v).store = anchor)
    (x : Exec (confirmingNode config checks sources genesisTimeMs anchorState anchorBlock
      assignment start)) (gossiped : Message preset fork → Prop) (ΔR : ℕ) :
    RelaysWithin gossiped ΔR (honestRun hstart x) ↔ RelaysWithin gossiped ΔR x :=
  relaysWithin_iff_of_observed (honestRun_toObservedRun hstart x) gossiped ΔR

/-- The clock conditions, the restarts and the coming online read the same on the run read so. -/
theorem readings_honestRun (hstart : ∀ v, (start v).store = anchor)
    (x : Exec (confirmingNode config checks sources genesisTimeMs anchorState anchorBlock
      assignment start)) :
    (ClockAtTime (honestRun hstart x).toObservedRun ↔ ClockAtTime x.toObservedRun) ∧
    (ActsWithinSkew 0 (honestRun hstart x).toObservedRun ↔ ActsWithinSkew 0 x.toObservedRun) ∧
    (NoCrashDuring (honestRun hstart x).toObservedRun ↔ NoCrashDuring x.toObservedRun) ∧
    (∀ GST ΔW k u, RestartsBefore (honestRun hstart x) GST ΔW k u ↔ RestartsBefore x GST ΔW k u) ∧
    (∀ u n t, ComesOnlineAt (honestRun hstart x) u n t ↔ ComesOnlineAt x u n t) :=
  readings_iff_of_observed (honestRun_toObservedRun hstart x)

/-- The delivery holds on the run with restarts read so exactly when its two conditions hold on it.
-/
theorem delivery_restartHonestRun (hstart : ∀ v, (start v).store = anchor)
    (x : Exec (confirmingRestartNode config checks sources genesisTimeMs anchorState anchorBlock
      assignment start)) (GST Δ ΔW : ℕ) :
    Delivery (restartHonestRun hstart x) GST Δ ΔW ↔
      (NetworkSynchrony TickStep (syncDeadline (GST : ℝ) (fun _ => (Δ : ℝ))) x.toObservedRun ∧
        CatchUpAfterRestart TickStep (syncDeadline (GST : ℝ) (fun _ => (Δ : ℝ)))
          (syncDeadline (GST : ℝ) (fun _ => (ΔW : ℝ))) x.toObservedRun) :=
  delivery_iff_of_restart_observed (restartHonestRun_toObservedRun hstart x) GST Δ ΔW

end EthLib.Consensus.Models.Network.Direct
