module

public import RealStsMulticastMultisetLog.Analysis.Observable

/-!
# Proofs: the runs of one protocol of the rsts framework read as runs of another

A map of local states can take every run of one protocol of the framework to a run of another.

It must keep the start states, the state put on disk, the restarts, every reaction and every event.

The run read through the map has the same labels, stamps, clocks, views, wire and sets of nodes.

Only each known local state is read through the map, in memory and on disk.
-/

@[expose] public section

namespace EthLib.Consensus.Models.Network

open Framework.RealStsMulticastMultisetLog

section Generic

variable {Node Msg S T Ev : Type} [DecidableEq Node] [DecidableEq Msg]

/-! ## A map of states, and the configurations read through it -/

/-- A node's effect read through a map of states.

A send stays, and a write writes the image of the state. -/
def mapEffect (g : S → T) : NodeEffect Node Msg S → NodeEffect Node Msg T
  | .send a => .send a
  | .write d => .write (g d)

/-- A reaction read through a map of states: its new state and its effects. -/
def mapResult (g : S → T) (res : NodeStepResult Node S Msg) : NodeStepResult Node T Msg :=
  ⟨g res.state, res.effects.map (mapEffect g)⟩

/-- A local state read through a map of states: the state in memory and the state on disk. -/
def mapLocal (g : S → T) (l : Local Node Msg S) : Local Node Msg T := ⟨g l.st, g l.disk⟩

/-- What a map of states must meet for every run of `Pr₁` to read as a run of `Pr₂`.

It keeps the start states, the state put on disk and the restarts.

Every reaction of `Pr₁` reads as one of `Pr₂`.

Every event enabled in `Pr₁` is enabled in `Pr₂`. -/
structure Simulates (Pr₁ : Protocol Node Msg S Ev) (Pr₂ : Protocol Node Msg T Ev) (g : S → T) :
    Prop where
  init : ∀ t p, g (Pr₁.init t p) = Pr₂.init t p
  persist : ∀ s, g (Pr₁.persist s) = Pr₂.persist (g s)
  restart : ∀ t keep s, g (Pr₁.restart t keep s) = Pr₂.restart t keep (g s)
  step : ∀ p t s e res, Pr₁.step p t s e res → Pr₂.step p t (g s) e (mapResult g res)
  enabled : ∀ t s ev, Pr₁.enabled t s ev → Pr₂.enabled t (g s) ev

/-- A configuration read through a map of states.

Each known local state is read through the map.

The clocks, the views, the wire and the corrupted and crashed nodes stay. -/
def mapCfg (g : S → T) (c : Config Node Msg S) : Config Node Msg T :=
  { nodes := fun p => (c.nodes p).map (mapLocal g), clock := c.clock, view := c.view,
    sent := c.sent, adv := c.adv, crashed := c.crashed }

omit [DecidableEq Node] [DecidableEq Msg] in
@[simp] theorem getElem_cfg (c : Config Node Msg S) (p : Node) : c[p] = c.nodes p := rfl

omit [DecidableEq Node] [DecidableEq Msg] in
theorem getElem_mapCfg (g : S → T) (c : Config Node Msg S) (p : Node) :
    (mapCfg g c)[p] = c[p].map (mapLocal g) := rfl

omit [DecidableEq Msg] in
theorem mapCfg_setNode (g : S → T) (c : Config Node Msg S) (p : Node)
    (r : Option (Local Node Msg S)) :
    mapCfg g (c.setNode p r) = (mapCfg g c).setNode p (r.map (mapLocal g)) := by
  simp only [mapCfg, Config.setNode]
  congr 1
  funext q
  split_ifs <;> rfl

omit [DecidableEq Msg] in
theorem mapCfg_applyEffect (g : S → T) (p : Node) (ef : NodeEffect Node Msg S)
    (c : Config Node Msg S) :
    mapCfg g (applyEffect p ef c) = applyEffect p (mapEffect g ef) (mapCfg g c) := by
  cases ef with
  | send a => rfl
  | write d =>
    simp only [applyEffect, mapEffect, mapCfg_setNode, getElem_mapCfg]
    congr 1
    cases c[p] <;> rfl

omit [DecidableEq Msg] in
theorem mapCfg_applyEffects (g : S → T) (p : Node) (effs : List (NodeEffect Node Msg S))
    (c : Config Node Msg S) :
    mapCfg g (applyEffects p effs c) = applyEffects p (effs.map (mapEffect g)) (mapCfg g c) := by
  induction effs generalizing c with
  | nil => rfl
  | cons ef effs ih =>
    simp only [applyEffects, List.foldl_cons, List.map_cons] at ih ⊢
    rw [ih, mapCfg_applyEffect]

omit [DecidableEq Msg] in
theorem mapCfg_applyNodeStepResult {Pr₁ : Protocol Node Msg S Ev} {Pr₂ : Protocol Node Msg T Ev}
    {g : S → T} (sim : Simulates Pr₁ Pr₂ g) (p : Node) (res : NodeStepResult Node S Msg)
    (c : Config Node Msg S) :
    mapCfg g (applyNodeStepResult Pr₁ p res c) =
      applyNodeStepResult Pr₂ p (mapResult g res) (mapCfg g c) := by
  have h := mapCfg_applyEffects g p res.effects c
  simp only [applyNodeStepResult, mapResult, ← h, mapCfg_setNode, getElem_mapCfg]
  congr 1
  cases (applyEffects p res.effects c)[p] <;> simp [mapLocal, sim.persist]

omit [DecidableEq Msg] in
theorem mapCfg_applyCrashDuring (g : S → T) (p : Node) (res : NodeStepResult Node S Msg) (k : Nat)
    (c : Config Node Msg S) :
    mapCfg g (applyCrashDuring p res k c) =
      applyCrashDuring p (mapResult g res) k (mapCfg g c) := by
  simp only [applyCrashDuring, mapResult, ← List.map_take]
  rw [← mapCfg_applyEffects]
  rfl

theorem mapCfg_prepare (g : S → T) (p : Node) (a : NodeAction Node Msg Ev) (c : Config Node Msg S) :
    mapCfg g (a.prepare p c) = a.prepare p (mapCfg g c) := by
  cases a <;> rfl

/-! ## Every step read through the map -/

omit [DecidableEq Msg] in
/-- A reaction of a node read through a map that meets `Simulates` is a reaction of `Pr₂`. -/
theorem nodeStep_map {Pr₁ : Protocol Node Msg S Ev} {Pr₂ : Protocol Node Msg T Ev} {g : S → T}
    (sim : Simulates Pr₁ Pr₂ g) {p : Node} {e : Event Node Msg Ev} {c c' : Config Node Msg S}
    (h : NodeStep Pr₁ p e c c') : NodeStep Pr₂ p e (mapCfg g c) (mapCfg g c') := by
  obtain ⟨l, t, res, hl, ht, hs, rfl⟩ := h
  exact ⟨mapLocal g l, t, mapResult g res, by rw [getElem_mapCfg, hl]; rfl, ht,
    sim.step p t l.st e res hs, mapCfg_applyNodeStepResult sim p res c⟩

/-- A node action enabled in `Pr₁` is enabled in `Pr₂` on the configuration read through the map. -/
theorem nodeEnabled_map {Pr₁ : Protocol Node Msg S Ev} {Pr₂ : Protocol Node Msg T Ev} {g : S → T}
    (sim : Simulates Pr₁ Pr₂ g) {p : Node} {a : NodeAction Node Msg Ev} {c : Config Node Msg S}
    (h : (nodeSpec Pr₁ p a).Enabled c) : (nodeSpec Pr₂ p a).Enabled (mapCfg g c) := by
  obtain ⟨hadv, hcr, l, t, hl, ht, hrest⟩ := h
  refine ⟨hadv, hcr, mapLocal g l, t, by rw [getElem_mapCfg, hl]; rfl, ht, ?_⟩
  cases a with
  | tick => trivial
  | deliver e => exact hrest
  | custom ev => exact sim.enabled t l.st ev hrest

/-- A node action of `Pr₁`, enabled and taken, reads as one of `Pr₂` through the map. -/
theorem nodeSpec_map {Pr₁ : Protocol Node Msg S Ev} {Pr₂ : Protocol Node Msg T Ev} {g : S → T}
    (sim : Simulates Pr₁ Pr₂ g) {p : Node} {a : NodeAction Node Msg Ev} {c c' : Config Node Msg S}
    (en : (nodeSpec Pr₁ p a).Enabled c) (ef : (nodeSpec Pr₁ p a).Effect c c') :
    (nodeSpec Pr₂ p a).Enabled (mapCfg g c) ∧
      (nodeSpec Pr₂ p a).Effect (mapCfg g c) (mapCfg g c') :=
  ⟨nodeEnabled_map sim en, by
    have := nodeStep_map sim ef
    rwa [mapCfg_prepare] at this⟩

/-- Every step of `Pr₁` reads as a step of `Pr₂` with the same action, through the map. -/
theorem step_map {Pr₁ : Protocol Node Msg S Ev} {Pr₂ : Protocol Node Msg T Ev} {g : S → T}
    (sim : Simulates Pr₁ Pr₂ g) {a : Action Node Msg Ev} {c c' : Config Node Msg S}
    (h : Step Pr₁ a c c') : Step Pr₂ a (mapCfg g c) (mapCfg g c') := by
  obtain ⟨en, ef⟩ := h
  cases a with
  | setClock p t => exact ⟨en, by subst ef; rfl⟩
  | tick p => exact nodeSpec_map (a := .tick) sim en ef
  | deliver p e =>
    refine ⟨?_, ?_⟩
    · rcases en with en | en
      · exact .inl en
      · exact .inr (nodeEnabled_map (a := .deliver e) sim en)
    · rcases ef with ⟨hp, rfl⟩ | ⟨hp, ef⟩
      · exact .inl ⟨hp, rfl⟩
      · refine .inr ⟨hp, ?_⟩
        have := nodeStep_map sim ef
        rwa [mapCfg_prepare] at this
  | corrupt p =>
    refine ⟨en, ?_⟩
    subst ef
    show mapCfg g _ = _
    simp only [mapCfg, Config.setNode]
    congr 1
    funext q
    split_ifs <;> rfl
  | crash p => exact ⟨en, by subst ef; rfl⟩
  | crashDuring p na k =>
    refine ⟨nodeEnabled_map (a := na) sim en, ?_⟩
    obtain ⟨l, t, res, hl, ht, hs, rfl⟩ := ef
    refine ⟨mapLocal g l, t, mapResult g res, ?_, by cases na <;> exact ht,
      sim.step p t l.st _ res hs, ?_⟩
    · rw [← mapCfg_prepare, getElem_mapCfg, hl]; rfl
    · rw [mapCfg_applyCrashDuring, mapCfg_prepare]
  | restart p keep =>
    obtain ⟨hadv, hcr, hclk⟩ := en
    refine ⟨⟨hadv, ?_, hclk⟩, ?_⟩
    · rcases hcr with hcr | hcr
      · exact .inl hcr
      · exact .inr (by rw [getElem_mapCfg, hcr]; rfl)
    · obtain ⟨t, ht, rfl⟩ := ef
      refine ⟨t, ht, ?_⟩
      show mapCfg g _ = _
      simp only [mapCfg, Config.setNode, getElem_cfg]
      congr 1
      funext q
      by_cases hpq : p = q
      · subst hpq
        cases hc : c.nodes p with
        | none => simp [Protocol.initialLocal, mapLocal, sim.init, sim.persist]
        | some l => cases keep <;> simp [mapLocal, sim.restart]
      · simp [hpq]
  | custom p ev => exact nodeSpec_map (a := .custom ev) sim en ef
  | adversarial p m r => exact ⟨en, by subst ef; rfl⟩

/-! ## The run read through the map -/

/-- Every run of `Pr₁` read as a run of `Pr₂`, through a map that meets `Simulates`.

Its observed run is the run's, each known local state read through the map. -/
def mapRun {Pr₁ : Protocol Node Msg S Ev} {Pr₂ : Protocol Node Msg T Ev} {g : S → T}
    (sim : Simulates Pr₁ Pr₂ g) (x : Exec Pr₁) : Exec Pr₂ where
  toObservedRun := x.toObservedRun.map (mapLocal g)
  init := by
    obtain ⟨hn, hc, hv, hs⟩ := x.init
    exact ⟨fun p => by simp only [getElem_cfg] at hn; simp [ObservedRun.map, hn p], hc, hv, hs⟩
  step i := step_map sim (x.step i)

/-- The run read through the map has the run's observed readings, each local state mapped. -/
theorem mapRun_toObservedRun {Pr₁ : Protocol Node Msg S Ev} {Pr₂ : Protocol Node Msg T Ev}
    {g : S → T} (sim : Simulates Pr₁ Pr₂ g) (x : Exec Pr₁) :
    (mapRun sim x).toObservedRun = x.toObservedRun.map (mapLocal g) :=
  rfl

end Generic

end EthLib.Consensus.Models.Network
