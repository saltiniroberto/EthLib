module

public import EthLib.Consensus.Proofs.Models.Network.Rsts
public import RealStsMulticastMultisetLog.Spec.Conditions
public import RealStsMulticastMultisetLog.Analysis.Lemmas

/-!
# The map from runs of the rsts framework to executions of the network model

A run of a protocol of the network model in the framework is an execution, under four conditions.

Each step of the run is one event of the execution, and the worlds are read off the configurations.

The map relates two models, and says nothing about the specification.
-/

@[expose] public section

namespace EthLib.Consensus.Models.Network

variable {ν μ σ κ : Type} [DecidableEq ν] [DecidableEq μ]

/-- The messages on the wire. -/
def sentOf (c : Framework.RealStsMulticastMultisetLog.Config ν μ (RstsState σ μ)) : Set μ :=
    {m | ∃ e ∈ c.sent, e.msg = m}

/-- The view of `v` in the network model: what was delivered to `v`, and what `v` sent. -/
def viewOf (c : Framework.RealStsMulticastMultisetLog.Config ν μ (RstsState σ μ)) (v : ν) : Set μ :=
  {m | (∃ sm ∈ c.view v, sm.msg = m) ∨ ∃ e ∈ c.sent, e.sender = v ∧ e.msg = m}

/-- The state of `v` in the network model: its state when it is known, its start state otherwise. -/
def stateOf (start : ν → σ) (c : Framework.RealStsMulticastMultisetLog.Config ν μ (RstsState σ μ))
    (v : ν) : σ :=
  match c.nodes v with
  | some l => l.st.state
  | none => start v

/-- The world of the network model read off a configuration, at the time `T`. -/
def worldOfConfig (start : ν → σ) (T : ℕ)
    (c : Framework.RealStsMulticastMultisetLog.Config ν μ (RstsState σ μ)) : World ν μ σ :=
  ⟨T, sentOf c, viewOf c, stateOf start c⟩

/-- The time after an action: a clock change moves it to the greater reading. -/
def nextTime (T : ℕ) : Framework.RealStsMulticastMultisetLog.Action ν μ Empty → ℕ
  | .setClock _ t => max T t
  | _ => T

/-- What holds of every configuration of a run under the map's conditions. -/
structure Inv (start : ν → σ) (J : Set ν)
    (c : Framework.RealStsMulticastMultisetLog.Config ν μ (RstsState σ μ)) : Prop where
  adv : ∀ p, p ∈ c.adv ↔ p ∉ J
  known : ∀ p l, c.nodes p = some l → p ∈ J ∧ l.disk = l.st ∧ l.st.view = viewOf c p
  fresh : ∀ p, p ∈ J → c.nodes p = none → viewOf c p = ∅

omit [DecidableEq ν] [DecidableEq μ] in
theorem getElem_config_eq_nodes
    (c : Framework.RealStsMulticastMultisetLog.Config ν μ (RstsState σ μ)) (p : ν) :
    c[p] = c.nodes p :=
  rfl

/-! ### One event changes the world as one step changes the configuration -/

omit [DecidableEq μ] in
theorem worldOfConfig_apply_wait (start : ν → σ) (T T' : ℕ)
    {c c' : Framework.RealStsMulticastMultisetLog.Config ν μ (RstsState σ μ)}
    (hs : sentOf c' = sentOf c) (hv : viewOf c' = viewOf c)
    (hst : stateOf start c' = stateOf start c) :
    (worldOfConfig start T c).apply (.wait T') = worldOfConfig start T' c' := by
  simp [worldOfConfig, World.apply, hs, hv, hst]

omit [DecidableEq μ] in
theorem worldOfConfig_apply_send (start : ν → σ) (T : ℕ)
    {c c' : Framework.RealStsMulticastMultisetLog.Config ν μ (RstsState σ μ)} (p : ν) (m : μ)
    (hs : sentOf c' = insert m (sentOf c))
    (hv : viewOf c' = Function.update (viewOf c) p (insert m (viewOf c p)))
    (hst : stateOf start c' = stateOf start c) :
    (worldOfConfig start T c).apply (.send p m) = worldOfConfig start T c' := by
  simp [worldOfConfig, World.apply, hs, hv, hst]

omit [DecidableEq μ] in
theorem worldOfConfig_apply_deliver (start : ν → σ) (T : ℕ)
    {c c' : Framework.RealStsMulticastMultisetLog.Config ν μ (RstsState σ μ)}
    (received : ν → Set μ)
    (hs : sentOf c' = sentOf c) (hv : viewOf c' = fun v => viewOf c v ∪ received v)
    (hst : stateOf start c' = stateOf start c) :
    (worldOfConfig start T c).apply (.deliver received) = worldOfConfig start T c' := by
  simp [worldOfConfig, World.apply, hs, hv, hst]

omit [DecidableEq μ] in
theorem worldOfConfig_apply_move (start : ν → σ) (T : ℕ)
    {c c' : Framework.RealStsMulticastMultisetLog.Config ν μ (RstsState σ μ)} (p : ν) (s' : σ)
    (hs : sentOf c' = sentOf c) (hv : viewOf c' = viewOf c)
    (hst : stateOf start c' = Function.update (stateOf start c) p s') :
    (worldOfConfig start T c).apply (.move p s') = worldOfConfig start T c' := by
  simp [worldOfConfig, World.apply, hs, hv, hst]

/-! ### What a completed reaction leaves -/

omit [DecidableEq μ] in
theorem applyNodeStepResult_nil
    (Pr : Framework.RealStsMulticastMultisetLog.Protocol ν μ (RstsState σ μ) Empty) (p : ν)
    (s' : RstsState σ μ)
    (c : Framework.RealStsMulticastMultisetLog.Config ν μ (RstsState σ μ))
    (l : Framework.RealStsMulticastMultisetLog.Local ν μ (RstsState σ μ))
    (hl : c.nodes p = some l) :
    Framework.RealStsMulticastMultisetLog.applyNodeStepResult Pr p ⟨s', []⟩ c =
      { c with nodes := fun q => if p = q then some ⟨s', Pr.persist s'⟩ else c.nodes q } := by
  simp [Framework.RealStsMulticastMultisetLog.applyNodeStepResult,
      Framework.RealStsMulticastMultisetLog.applyEffects,
      Framework.RealStsMulticastMultisetLog.Config.setNode, getElem_config_eq_nodes, hl]

omit [DecidableEq μ] in
theorem applyNodeStepResult_send
    (Pr : Framework.RealStsMulticastMultisetLog.Protocol ν μ (RstsState σ μ) Empty) (p : ν)
    (s' : RstsState σ μ)
    (a : Framework.RealStsMulticastMultisetLog.Addressed ν μ)
    (c : Framework.RealStsMulticastMultisetLog.Config ν μ (RstsState σ μ))
    (l : Framework.RealStsMulticastMultisetLog.Local ν μ (RstsState σ μ))
    (hl : c.nodes p = some l) :
    Framework.RealStsMulticastMultisetLog.applyNodeStepResult Pr p ⟨s', [.send a]⟩ c =
      { c with
        sent := a.sign p ::ₘ c.sent
        nodes := fun q => if p = q then some ⟨s', Pr.persist s'⟩ else c.nodes q } := by
  simp [Framework.RealStsMulticastMultisetLog.applyNodeStepResult,
      Framework.RealStsMulticastMultisetLog.applyEffects,
      Framework.RealStsMulticastMultisetLog.applyEffect,
      Framework.RealStsMulticastMultisetLog.Config.setNode, getElem_config_eq_nodes, hl]

/-! ### Readings after a change of the configuration -/

omit [DecidableEq ν] [DecidableEq μ] in
theorem sentOf_cons {c c' : Framework.RealStsMulticastMultisetLog.Config ν μ (RstsState σ μ)}
    (e : Framework.RealStsMulticastMultisetLog.Envelope ν μ)
    (hsent : c'.sent = e ::ₘ c.sent) : sentOf c' = insert e.msg (sentOf c) := by
  ext m
  simp only [sentOf, hsent, Multiset.mem_cons, Set.mem_ofPred_eq, Set.mem_insert_iff]
  constructor
  · rintro ⟨e', rfl | he', rfl⟩
    · exact .inl rfl
    · exact .inr ⟨e', he', rfl⟩
  · rintro (rfl | ⟨e', he', rfl⟩)
    · exact ⟨e, .inl rfl, rfl⟩
    · exact ⟨e', .inr he', rfl⟩

omit [DecidableEq μ] in
theorem viewOf_cons {c c' : Framework.RealStsMulticastMultisetLog.Config ν μ (RstsState σ μ)}
    (e : Framework.RealStsMulticastMultisetLog.Envelope ν μ)
    (hsent : c'.sent = e ::ₘ c.sent) (hview : c'.view = c.view) :
    viewOf c' = Function.update (viewOf c) e.sender (insert e.msg (viewOf c e.sender)) := by
  funext v
  ext m
  by_cases h : v = e.sender
  · subst h
    simp only [viewOf, hsent, hview, Multiset.mem_cons, Set.mem_ofPred_eq, Function.update_self,
      Set.mem_insert_iff]
    constructor
    · rintro (h | ⟨e', rfl | he', hs, rfl⟩)
      · exact .inr (.inl h)
      · exact .inl rfl
      · exact .inr (.inr ⟨e', he', hs, rfl⟩)
    · rintro (rfl | h | ⟨e', he', hs, rfl⟩)
      · exact .inr ⟨e, .inl rfl, rfl, rfl⟩
      · exact .inl h
      · exact .inr ⟨e', .inr he', hs, rfl⟩
  · simp only [viewOf, hsent, hview, Multiset.mem_cons, Set.mem_ofPred_eq,
      Function.update_of_ne h]
    constructor
    · rintro (h' | ⟨e', rfl | he', hs, rfl⟩)
      · exact .inl h'
      · exact absurd hs.symm h
      · exact .inr ⟨e', he', hs, rfl⟩
    · rintro (h' | ⟨e', he', hs, rfl⟩)
      · exact .inl h'
      · exact .inr ⟨e', .inr he', hs, rfl⟩

theorem viewOf_receive (c : Framework.RealStsMulticastMultisetLog.Config ν μ (RstsState σ μ))
    (p : ν) (sm : Framework.RealStsMulticastMultisetLog.SignedMsg ν μ) :
    viewOf (Framework.RealStsMulticastMultisetLog.receive p sm c) = fun v => viewOf c v ∪
        (if v = p then {sm.msg} else ∅) := by
  funext v
  ext m
  by_cases h : p = v
  · subst h
    simp only [viewOf, Framework.RealStsMulticastMultisetLog.receive, ite_true, Finset.mem_insert,
        Set.mem_ofPred_eq, Set.mem_union,
      Set.mem_singleton_iff]
    constructor
    · rintro (⟨sm', rfl | h', rfl⟩ | h')
      · exact .inr rfl
      · exact .inl (.inl ⟨sm', h', rfl⟩)
      · exact .inl (.inr h')
    · rintro ((⟨sm', h', rfl⟩ | h') | rfl)
      · exact .inl ⟨sm', .inr h', rfl⟩
      · exact .inr h'
      · exact .inl ⟨sm, .inl rfl, rfl⟩
  · have h' : ¬ v = p := fun e => h e.symm
    simp [viewOf, Framework.RealStsMulticastMultisetLog.receive, h, h']

omit [DecidableEq μ] in
theorem stateOf_of_nodes (start : ν → σ)
    {c c' : Framework.RealStsMulticastMultisetLog.Config ν μ (RstsState σ μ)} (p : ν)
    (s₂ : RstsState σ μ)
    (hn : c'.nodes = fun q => if p = q then some ⟨s₂, s₂⟩ else c.nodes q) :
    stateOf start c' = Function.update (stateOf start c) p s₂.state := by
  funext v
  by_cases h : p = v
  · subst h
    simp [stateOf, hn]
  · have h' : v ≠ p := fun e => h e.symm
    simp [stateOf, hn, h, Function.update_of_ne h']

omit [DecidableEq μ] in
theorem inv_of_nodes {start : ν → σ} {J : Set ν}
    {c c' : Framework.RealStsMulticastMultisetLog.Config ν μ (RstsState σ μ)}
    (inv : Inv start J c) (p : ν) (s₂ : RstsState σ μ) (hp : p ∈ J) (hadv : c'.adv = c.adv)
    (hn : c'.nodes = fun q => if p = q then some ⟨s₂, s₂⟩ else c.nodes q)
    (hvq : ∀ q, q ≠ p → viewOf c' q = viewOf c q) (hvp : s₂.view = viewOf c' p) :
    Inv start J c' := by
  refine ⟨fun q => hadv ▸ inv.adv q, fun q l hq => ?_, fun q hqJ hq => ?_⟩
  · by_cases h : p = q
    · subst h
      simp only [hn, ite_true, Option.some.injEq] at hq
      subst hq
      exact ⟨hp, rfl, hvp⟩
    · simp only [hn, h, ite_false] at hq
      have h' : q ≠ p := fun e => h e.symm
      rw [hvq q h']
      exact inv.known q l hq
  · by_cases h : p = q
    · subst h
      simp [hn] at hq
    · simp only [hn, h, ite_false] at hq
      have h' : q ≠ p := fun e => h e.symm
      rw [hvq q h']
      exact inv.fresh q hqJ hq

omit [DecidableEq ν] [DecidableEq μ] in
theorem inv_of_same_nodes {start : ν → σ} {J : Set ν}
    {c c' : Framework.RealStsMulticastMultisetLog.Config ν μ (RstsState σ μ)}
    (inv : Inv start J c) (hadv : c'.adv = c.adv) (hn : c'.nodes = c.nodes)
    (hv : ∀ q ∈ J, viewOf c' q = viewOf c q) : Inv start J c' := by
  refine ⟨fun q => hadv ▸ inv.adv q, fun q l hq => ?_, fun q hqJ hq => ?_⟩
  · rw [hn] at hq
    have := inv.known q l hq
    rw [hv q this.1]
    exact this
  · rw [hn] at hq
    rw [hv q hqJ]
    exact inv.fresh q hqJ hq

theorem envelope_mem_cons_sub (e : Framework.RealStsMulticastMultisetLog.Envelope ν μ)
    (s : Multiset (Framework.RealStsMulticastMultisetLog.Envelope ν μ)) : e ∈ (e ::ₘ s) - s := by
  rw [← Multiset.singleton_add, Multiset.add_sub_cancel_right]
  exact Multiset.mem_singleton_self e

/-! ### One step of the framework is one event of the network model -/

open Classical in
/-- The event of the network model that a step from `c` to `c'` labelled `a` is, at the time `T`.

A clock change waits to the greater reading, and a tick is its send, its move or a wait.

A delivery gives the message to its recipient alone, and an adversarial send is a send.

Any other step is a wait at the current time. -/
noncomputable def stepEvent (start : ν → σ) (T : ℕ)
    (a : Framework.RealStsMulticastMultisetLog.Action ν μ Empty)
    (c c' : Framework.RealStsMulticastMultisetLog.Config ν μ (RstsState σ μ)) : Event ν μ σ :=
  match a with
  | .setClock _ t => .wait (max T t)
  | .tick p =>
    if h : ∃ m, c'.sent = (⟨m, .all⟩ : Framework.RealStsMulticastMultisetLog.Addressed ν μ).sign p
        ::ₘ c.sent then .send p h.choose
    else if stateOf start c' p = stateOf start c p then .wait T
    else .move p (stateOf start c' p)
  | .deliver p e => .deliver fun v => if v = p then {e.msg} else ∅
  | .adversarial p m _ => .send p m
  | _ => .wait T

omit [DecidableEq ν] [DecidableEq μ] in
theorem not_exists_sign_cons (p : ν)
    (s : Multiset (Framework.RealStsMulticastMultisetLog.Envelope ν μ)) :
    ¬ ∃ m, s = (⟨m, .all⟩ : Framework.RealStsMulticastMultisetLog.Addressed ν μ).sign p ::ₘ s := by
  rintro ⟨m, hm⟩
  have := congrArg Multiset.card hm
  simp at this

omit [DecidableEq μ] in
/-- A tick that puts one envelope on the wire is the send of its message. -/
theorem stepEvent_tick_send (start : ν → σ) (T : ℕ) (p : ν) (m : μ)
    {c c' : Framework.RealStsMulticastMultisetLog.Config ν μ (RstsState σ μ)}
    (hsent : c'.sent = (⟨m, .all⟩ : Framework.RealStsMulticastMultisetLog.Addressed ν μ).sign p ::ₘ
    c.sent) :
    stepEvent start T (.tick p) c c' = .send p m := by
  have hex : ∃ m, c'.sent = (⟨m, .all⟩ : Framework.RealStsMulticastMultisetLog.Addressed ν μ).sign p
      ::ₘ c.sent := ⟨m, hsent⟩
  have hch : hex.choose = m := by
    have h : (⟨m, .all⟩ : Framework.RealStsMulticastMultisetLog.Addressed ν μ).sign p ::ₘ c.sent =
        (⟨hex.choose, .all⟩ : Framework.RealStsMulticastMultisetLog.Addressed ν μ).sign p ::ₘ
        c.sent := hsent.symm.trans hex.choose_spec
    have := (Multiset.cons_inj_left _).mp h
    simpa [Framework.RealStsMulticastMultisetLog.Addressed.sign] using this.symm
  simp only [stepEvent, hex, ↓reduceDIte, hch]

omit [DecidableEq μ] in
/-- A tick that puts nothing on the wire and keeps the state of `P` is a wait. -/
theorem stepEvent_tick_same (start : ν → σ) (T : ℕ) (p : ν)
    {c c' : Framework.RealStsMulticastMultisetLog.Config ν μ (RstsState σ μ)}
    (hsent : c'.sent = c.sent) (hst : stateOf start c' p = stateOf start c p) :
    stepEvent start T (.tick p) c c' = .wait T := by
  have hex : ¬ ∃ m, c'.sent = (⟨m, .all⟩ : Framework.RealStsMulticastMultisetLog.Addressed ν μ).sign
      p ::ₘ c.sent := by
    rw [hsent]
    exact not_exists_sign_cons p c.sent
  simp only [stepEvent, hex, ↓reduceDIte, hst, ↓reduceIte]

omit [DecidableEq μ] in
/-- A tick that puts nothing on the wire and changes the state of `P` is a move. -/
theorem stepEvent_tick_move (start : ν → σ) (T : ℕ) (p : ν)
    {c c' : Framework.RealStsMulticastMultisetLog.Config ν μ (RstsState σ μ)}
    (hsent : c'.sent = c.sent) (hst : stateOf start c' p ≠ stateOf start c p) :
    stepEvent start T (.tick p) c c' = .move p (stateOf start c' p) := by
  have hex : ¬ ∃ m, c'.sent = (⟨m, .all⟩ : Framework.RealStsMulticastMultisetLog.Addressed ν μ).sign
      p ::ₘ c.sent := by
    rw [hsent]
    exact not_exists_sign_cons p c.sent
  simp only [stepEvent, hex, ↓reduceDIte, hst, ↓reduceIte]

omit [DecidableEq μ] in
/-- A step is the event `send p m` exactly when it is a tick of `p` that puts `m` on the wire.

The message is addressed to every validator; otherwise the step is an adversarial send by `p`. -/
theorem stepEvent_eq_send_iff (start : ν → σ) (T : ℕ)
    (a : Framework.RealStsMulticastMultisetLog.Action ν μ Empty)
    (c c' : Framework.RealStsMulticastMultisetLog.Config ν μ (RstsState σ μ)) (p : ν) (m : μ) :
    stepEvent start T a c c' = .send p m ↔
      (a = .tick p ∧ c'.sent =
      (⟨m, .all⟩ : Framework.RealStsMulticastMultisetLog.Addressed ν μ).sign p ::ₘ c.sent) ∨
        ∃ recipients, a = .adversarial p m recipients := by
  constructor
  · intro h
    cases a with
    | tick q =>
      by_cases hex : ∃ m, c'.sent =
          (⟨m, .all⟩ : Framework.RealStsMulticastMultisetLog.Addressed ν μ).sign q ::ₘ c.sent
      · simp only [stepEvent, hex, ↓reduceDIte, Event.send.injEq] at h
        obtain ⟨rfl, hm⟩ := h
        have := hex.choose_spec
        rw [hm] at this
        exact .inl ⟨rfl, this⟩
      · by_cases hst : stateOf start c' q = stateOf start c q
        · simp [stepEvent, hex, hst] at h
        · simp [stepEvent, hex, hst] at h
    | adversarial q m' recipients =>
      simp only [stepEvent, Event.send.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact .inr ⟨recipients, rfl⟩
    | _ => simp [stepEvent] at h
  · rintro (⟨rfl, hsent⟩ | ⟨recipients, rfl⟩)
    · exact stepEvent_tick_send start T p m hsent
    · rfl

/-- Under the map's conditions on one step, the step keeps the invariant and is one allowed event.

The conditions: no corruption, no crash during a reaction, a tick at the latest reading, no forgery.

The event takes the world read off the first configuration to the world read off the second. -/
theorem step_sim (P : Protocol ν μ σ κ) (start : ν → σ) (J : Set ν) (T : ℕ)
    {a : Framework.RealStsMulticastMultisetLog.Action ν μ Empty}
    {c c' : Framework.RealStsMulticastMultisetLog.Config ν μ (RstsState σ μ)}
    (hstep : Framework.RealStsMulticastMultisetLog.Step (P.toRsts start) a c c')
    (inv : Inv start J c)
    (hnc : ∀ p, a ≠ .corrupt p) (hncd : ∀ p na k, a ≠ .crashDuring p na k)
    (htick : ∀ p r, a = .tick p → c.clock p = some r → r = T)
    (hunf : ∀ e, e ∈ c'.sent - c.sent → ∀ s ∈ P.signed e.msg, s.1 ∈ J → s.1 ≠ e.sender →
      ∃ m ∈ sentOf c, s ∈ P.signed m) :
    Inv start J c' ∧ Allowed P J (worldOfConfig start T c) (stepEvent start T a c c') ∧
      (worldOfConfig start T c).apply (stepEvent start T a c c') =
        worldOfConfig start (nextTime T a) c' := by
  obtain ⟨hen, heff⟩ := hstep
  cases a with
  | setClock p t =>
    have hc' : c' = Framework.RealStsMulticastMultisetLog.setClock p t c := heff
    subst hc'
    exact ⟨⟨inv.adv, inv.known, inv.fresh⟩, Nat.le_max_left _ _, worldOfConfig_apply_wait start T _
        rfl rfl rfl⟩
  | tick p =>
    obtain ⟨l, t, res, hl, ht, hres, hc'⟩ := heff
    have hl : c.nodes p = some l := hl
    have ht : c.clock p = some t := ht
    have hc' : c' = Framework.RealStsMulticastMultisetLog.applyNodeStepResult (P.toRsts start) p res
        c := hc'
    have hT : t = T := htick p t rfl ht
    obtain ⟨hpJ, hdisk, hseen⟩ := inv.known p l hl
    have hst : stateOf start c p = l.st.state := by simp [stateOf, hl]
    rcases hres with h | ⟨s', hm, h⟩ | ⟨m, hsnd, h⟩
    · -- the tick does nothing
      subst h
      rw [applyNodeStepResult_nil _ _ _ _ l hl] at hc'
      have hsent : c'.sent = c.sent := by rw [hc']
      have hadv : c'.adv = c.adv := by rw [hc']
      have hn : c'.nodes = fun q => if p = q then some ⟨l.st, l.st⟩ else c.nodes q := by
        rw [hc']
        rfl
      have hvw : viewOf c' = viewOf c := by rw [hc']; rfl
      have hso : sentOf c' = sentOf c := by rw [hc']; rfl
      have hstate : stateOf start c' = stateOf start c :=
        (stateOf_of_nodes start p l.st hn).trans (by rw [← hst, Function.update_eq_self])
      rw [stepEvent_tick_same start T p hsent (congrFun hstate p)]
      exact ⟨inv_of_nodes inv p l.st hpJ hadv hn (fun q _ => congrFun hvw q)
        (hseen.trans (congrFun hvw p).symm), Nat.le_refl _, worldOfConfig_apply_wait start T _ hso
        hvw hstate⟩
    · -- the tick makes a move of `P`
      subst h
      rw [applyNodeStepResult_nil _ _ _ _ l hl] at hc'
      have hsent : c'.sent = c.sent := by rw [hc']
      have hadv : c'.adv = c.adv := by rw [hc']
      have hn : c'.nodes = fun q => if p = q then
          some ⟨⟨s', l.st.view⟩, ⟨s', l.st.view⟩⟩ else c.nodes q := by
        rw [hc']
        rfl
      have hvw : viewOf c' = viewOf c := by rw [hc']; rfl
      have hso : sentOf c' = sentOf c := by rw [hc']; rfl
      have hstate := stateOf_of_nodes start p ⟨s', l.st.view⟩ hn
      have hinv := inv_of_nodes inv p ⟨s', l.st.view⟩ hpJ hadv hn (fun q _ => congrFun hvw q)
        (hseen.trans (congrFun hvw p).symm)
      have hp' : stateOf start c' p = s' := by rw [hstate, Function.update_self]
      by_cases hsame : s' = stateOf start c p
      · -- a move to the same state is a wait
        rw [stepEvent_tick_same start T p hsent (hp'.trans hsame)]
        refine ⟨hinv, Nat.le_refl _, worldOfConfig_apply_wait start T _ hso hvw ?_⟩
        rw [hstate, hsame, Function.update_eq_self]
      · rw [stepEvent_tick_move start T p hsent (by rw [hp']; exact hsame), hp']
        refine ⟨hinv, ⟨hpJ, ?_⟩, worldOfConfig_apply_move start T p s' hso hvw hstate⟩
        show P.Moves p T (viewOf c p) (stateOf start c p) s'
        rw [← hseen, hst, ← hT]
        exact hm
    · -- the tick sends a message `P` allows
      subst h
      rw [applyNodeStepResult_send _ _ _ _ _ l hl] at hc'
      have hsent : c'.sent = (⟨m, .all⟩ : Framework.RealStsMulticastMultisetLog.Addressed ν μ).sign
          p ::ₘ c.sent := by rw [hc']
      have hview : c'.view = c.view := by rw [hc']
      have hadv : c'.adv = c.adv := by rw [hc']
      have hn : c'.nodes = fun q => if p = q then
          some ⟨⟨l.st.state, insert m l.st.view⟩, ⟨l.st.state, insert m l.st.view⟩⟩ else c.nodes
              q := by
        rw [hc']
        rfl
      have hv := viewOf_cons
          ((⟨m, .all⟩ : Framework.RealStsMulticastMultisetLog.Addressed ν μ).sign p) hsent hview
      have hs := sentOf_cons
          ((⟨m, .all⟩ : Framework.RealStsMulticastMultisetLog.Addressed ν μ).sign p) hsent
      rw [stepEvent_tick_send start T p m hsent]
      refine ⟨inv_of_nodes inv p ⟨l.st.state, insert m l.st.view⟩ hpJ hadv hn (fun q hq => ?_) ?_,
        ⟨fun s hsig hsJ hne => ?_, fun _ => ?_⟩, worldOfConfig_apply_send start T p m hs hv ?_⟩
      · exact (congrFun hv q).trans (Function.update_of_ne hq _ _)
      · show insert m l.st.view = _
        rw [congrFun hv p, hseen]
        simp [Framework.RealStsMulticastMultisetLog.Addressed.sign]
      · exact hunf ((⟨m, .all⟩ : Framework.RealStsMulticastMultisetLog.Addressed ν μ).sign p)
          (by rw [hsent]; exact envelope_mem_cons_sub _ _)
          s hsig hsJ hne
      · show P.Sends p T (viewOf c p) (stateOf start c p) m
        rw [← hseen, hst, ← hT]
        exact hsnd
      · rw [stateOf_of_nodes start p ⟨l.st.state, insert m l.st.view⟩ hn]
        show Function.update (stateOf start c) p l.st.state = stateOf start c
        rw [← hst, Function.update_eq_self]
  | deliver p e =>
    have he : e ∈ c.sent := by
      rcases hen with ⟨-, he, -⟩ | ⟨-, -, l, t, -, -, he, -⟩ <;> exact he
    have hallowed : Allowed P J (worldOfConfig start T c)
        (.deliver fun v => if v = p then {e.msg} else ∅) := by
      intro v
      by_cases h : v = p
      · simp only [h, ite_true, Set.singleton_subset_iff]
        exact ⟨e, he, rfl⟩
      · simp [h]
    rcases heff with ⟨hpadv, hc'⟩ | ⟨hpadv, l, t, res, hl, ht, hres, hc'⟩
    · -- a delivery to a corrupted validator: filed into its view
      subst hc'
      have hpJ : p ∉ J := (inv.adv p).mp hpadv
      refine ⟨inv_of_same_nodes inv rfl rfl (fun q hq => ?_), hallowed,
        worldOfConfig_apply_deliver start T _ rfl (viewOf_receive c p e.toSignedMsg) rfl⟩
      have hqp : ¬ q = p := fun h => hpJ (h ▸ hq)
      rw [viewOf_receive]
      simp [hqp]
    · -- a delivery to an honest validator: filed, and recorded by its reaction
      have hl : c.nodes p = some l := hl
      have hres : res = ⟨⟨l.st.state, insert e.msg l.st.view⟩, []⟩ := hres
      have hc' : c' = Framework.RealStsMulticastMultisetLog.applyNodeStepResult (P.toRsts start) p
          res (Framework.RealStsMulticastMultisetLog.receive p e.toSignedMsg c) := hc'
      subst hres
      rw [applyNodeStepResult_nil _ _ _
          (Framework.RealStsMulticastMultisetLog.receive p e.toSignedMsg c) l hl] at hc'
      subst hc'
      obtain ⟨hpJ, hdisk, hseen⟩ := inv.known p l hl
      have hst : stateOf start c p = l.st.state := by simp [stateOf, hl]
      have hv : viewOf (Framework.RealStsMulticastMultisetLog.receive p e.toSignedMsg c) =
          fun v => viewOf c v ∪ (if v = p then {e.msg} else ∅) := viewOf_receive c p e.toSignedMsg
      refine ⟨inv_of_nodes inv p ⟨l.st.state, insert e.msg l.st.view⟩ hpJ rfl rfl (fun q hq => ?_)
          ?_,
        hallowed, worldOfConfig_apply_deliver start T _ rfl hv ?_⟩
      · show viewOf (Framework.RealStsMulticastMultisetLog.receive p e.toSignedMsg c) q = _
        rw [hv]
        simp [hq]
      · show insert e.msg l.st.view = viewOf
          (Framework.RealStsMulticastMultisetLog.receive p e.toSignedMsg c) p
        rw [hv, hseen]
        simp only [ite_true, Set.union_singleton]
      · rw [stateOf_of_nodes start p ⟨l.st.state, insert e.msg l.st.view⟩ rfl]
        show Function.update (stateOf start c) p l.st.state = stateOf start c
        rw [← hst, Function.update_eq_self]
  | corrupt p => exact absurd rfl (hnc p)
  | crash p =>
    have hc' : c' = { c with crashed := insert p c.crashed } := heff
    subst hc'
    exact ⟨⟨inv.adv, inv.known, inv.fresh⟩, Nat.le_refl _, worldOfConfig_apply_wait start T _ rfl
        rfl rfl⟩
  | crashDuring p na k => exact absurd rfl (hncd p na k)
  | restart p keep =>
    obtain ⟨hpadv, -, -⟩ := hen
    obtain ⟨t, ht, hc'⟩ := heff
    have hpJ : p ∈ J := by
      by_contra h
      exact hpadv ((inv.adv p).mpr h)
    cases hl : c.nodes p with
    | some l =>
      obtain ⟨-, hdisk, hseen⟩ := inv.known p l hl
      have hst : stateOf start c p = l.st.state := by simp [stateOf, hl]
      have hc' : c' = { c with
          nodes := fun q => if p = q then some ⟨l.st, l.st⟩ else c.nodes q
          crashed := c.crashed.erase p } := by
        rw [hc']
        cases keep <;>
            simp [Framework.RealStsMulticastMultisetLog.Config.setNode, getElem_config_eq_nodes, hl,
            Protocol.toRsts, hdisk]
      subst hc'
      refine ⟨inv_of_nodes inv p l.st hpJ rfl rfl (fun _ _ => rfl) hseen, Nat.le_refl _,
        worldOfConfig_apply_wait start T _ rfl rfl ?_⟩
      rw [stateOf_of_nodes start p l.st rfl, ← hst, Function.update_eq_self]
    | none =>
      have hst : stateOf start c p = start p := by simp [stateOf, hl]
      have hc' : c' = { c with
          nodes := fun q => if p = q then some ⟨⟨start p, ∅⟩, ⟨start p, ∅⟩⟩ else c.nodes q
          crashed := c.crashed.erase p } := by
        rw [hc']
        simp [Framework.RealStsMulticastMultisetLog.Config.setNode, getElem_config_eq_nodes, hl,
            Protocol.toRsts, Framework.RealStsMulticastMultisetLog.Protocol.initialLocal]
      subst hc'
      refine ⟨inv_of_nodes inv p ⟨start p, ∅⟩ hpJ rfl rfl (fun _ _ => rfl)
          (inv.fresh p hpJ hl).symm, Nat.le_refl _, worldOfConfig_apply_wait start T _ rfl rfl ?_⟩
      rw [stateOf_of_nodes start p ⟨start p, ∅⟩ rfl]
      show Function.update (stateOf start c) p (start p) = stateOf start c
      rw [← hst, Function.update_eq_self]
  | custom p ev => exact ev.elim
  | adversarial p m recipients =>
    have hpadv : p ∈ c.adv := hen
    have hc' : c' = { c with
        sent := ({ sender := p, msg := m, recipients :=
            recipients } : Framework.RealStsMulticastMultisetLog.Envelope ν μ) ::ₘ c.sent } :=
      heff
    have hpJ : p ∉ J := (inv.adv p).mp hpadv
    have hsent : c'.sent =
        ({ sender := p, msg := m, recipients :=
        recipients } : Framework.RealStsMulticastMultisetLog.Envelope ν μ) ::ₘ c.sent := by
      rw [hc']
    have hview : c'.view = c.view := by rw [hc']
    have hadv : c'.adv = c.adv := by rw [hc']
    have hn : c'.nodes = c.nodes := by rw [hc']
    have hv := viewOf_cons _ hsent hview
    have hs := sentOf_cons _ hsent
    refine ⟨inv_of_same_nodes inv hadv hn (fun q hq => ?_),
      ⟨fun s hsig hsJ hne => ?_, fun h => absurd h hpJ⟩, worldOfConfig_apply_send start T p m hs hv
          ?_⟩
    · have hqp : q ≠ p := fun h => hpJ (h ▸ hq)
      exact (congrFun hv q).trans (Function.update_of_ne hqp _ _)
    · exact hunf _ (hsent ▸ envelope_mem_cons_sub _ _) s hsig hsJ hne
    · funext v
      simp [stateOf, hn]

/-! ### A run of the framework under the map's conditions is an execution -/

/-- The time of the world after `i` steps: the greatest reading any clock was set to. -/
def timeOf (lbl : ℕ → Framework.RealStsMulticastMultisetLog.Action ν μ Empty) : ℕ → ℕ
  | 0 => 0
  | i + 1 => nextTime (timeOf lbl i) (lbl i)

variable {P : Protocol ν μ σ κ} {start : ν → σ}

/-- The honest validators of a run: those not corrupted at its start. -/
def honestOf (x : Framework.RealStsMulticastMultisetLog.Exec (P.toRsts start)) : Set ν :=
    {v | v ∉ (x.cfg 0).adv}

/-- The map's conditions on a run of a protocol of the network model. -/
structure Simulable (x : Framework.RealStsMulticastMultisetLog.Exec (P.toRsts start)) : Prop where
  /-- No validator is corrupted during the run. -/
  noCorrupt : ∀ i p, x.lbl i ≠ .corrupt p
  /-- No crash interrupts a reaction. -/
  noCrashDuring : Framework.RealStsMulticastMultisetLog.NoCrashDuring x.toObservedRun
  /-- A node ticks only while its clock shows the greatest reading any clock was set to. -/
  tickAtLatest : ∀ i p r, x.lbl i = .tick p → (x.cfg i).clock p = some r → r = timeOf x.lbl i
  /-- No envelope carries a statement of another honest validator that was not sent before. -/
  unforgeable : ∀ i e, e ∈ (x.cfg (i + 1)).sent - (x.cfg i).sent → ∀ s ∈ P.signed e.msg,
    s.1 ∈ honestOf x → s.1 ≠ e.sender → ∃ m ∈ sentOf (x.cfg i), s ∈ P.signed m

/-- The world of the network model after `i` steps of the run. -/
def worldOf (x : Framework.RealStsMulticastMultisetLog.Exec (P.toRsts start)) (i : ℕ) : World ν μ
    σ :=
  worldOfConfig start (timeOf x.lbl i) (x.cfg i)

/-- The time of the world after `i` steps is the greatest clock reading so far. -/
theorem worldOf_time (x : Framework.RealStsMulticastMultisetLog.Exec (P.toRsts start)) (i : ℕ) :
    (worldOf x i).time = timeOf x.lbl i :=
  rfl

/-- The messages sent after `i` steps are those on the wire. -/
theorem worldOf_sent (x : Framework.RealStsMulticastMultisetLog.Exec (P.toRsts start)) (i : ℕ) :
    (worldOf x i).sent = sentOf (x.cfg i) :=
  rfl

/-- The views after `i` steps are read off the configuration. -/
theorem worldOf_view (x : Framework.RealStsMulticastMultisetLog.Exec (P.toRsts start)) (i : ℕ) :
    (worldOf x i).view = viewOf (x.cfg i) :=
  rfl

/-- The states after `i` steps are read off the configuration. -/
theorem worldOf_state (x : Framework.RealStsMulticastMultisetLog.Exec (P.toRsts start)) (i : ℕ) :
    (worldOf x i).state = stateOf start (x.cfg i) :=
  rfl

theorem inv_of_simulable {x : Framework.RealStsMulticastMultisetLog.Exec (P.toRsts start)}
    (h : Simulable x) :
    ∀ i, Inv start (honestOf x) (x.cfg i)
  | 0 => by
    obtain ⟨hnodes, -, hview, hsent⟩ := x.init
    refine ⟨fun p => by simp [honestOf], fun p l hl => ?_, fun p _ _ => ?_⟩
    · have := hnodes p
      rw [getElem_config_eq_nodes, hl] at this
      cases this
    · ext m
      simp [viewOf, hview p, hsent]
  | i + 1 =>
    (step_sim P start _ (timeOf x.lbl i) (x.step i) (inv_of_simulable h i) (h.noCorrupt i)
      (fun p na k => h.noCrashDuring i p na k) (h.tickAtLatest i) (h.unforgeable i)).1

/-- The event of the network model that step `i` of the run is. -/
noncomputable def eventOf (x : Framework.RealStsMulticastMultisetLog.Exec (P.toRsts start))
    (i : ℕ) : Event ν μ σ :=
  stepEvent start (timeOf x.lbl i) (x.lbl i) (x.cfg i) (x.cfg (i + 1))

theorem event_spec {x : Framework.RealStsMulticastMultisetLog.Exec (P.toRsts start)}
    (h : Simulable x) (i : ℕ) :
    Allowed P (honestOf x) (worldOf x i) (eventOf x i) ∧
      (worldOf x i).apply (eventOf x i) = worldOf x (i + 1) :=
  (step_sim P start _ (timeOf x.lbl i) (x.step i) (inv_of_simulable h i) (h.noCorrupt i)
    (fun p na k => h.noCrashDuring i p na k) (h.tickAtLatest i) (h.unforgeable i)).2

theorem worldAt_eventOf {x : Framework.RealStsMulticastMultisetLog.Exec (P.toRsts start)}
    (h : Simulable x) :
    ∀ n, worldAt (World.initial 0 start) (eventOf x) n = worldOf x n
  | 0 => by
    obtain ⟨hnodes, -, hview, hsent⟩ := x.init
    show World.initial 0 start = worldOfConfig start 0 (x.cfg 0)
    simp only [World.initial, worldOfConfig, World.mk.injEq, true_and]
    refine ⟨?_, ?_, ?_⟩
    · ext m
      simp [sentOf, hsent]
    · funext v
      ext m
      simp [viewOf, hview v, hsent]
    · funext v
      have := hnodes v
      rw [getElem_config_eq_nodes] at this
      simp [stateOf, this]
  | n + 1 => by
    rw [worldAt, worldAt_eventOf h n]
    exact (event_spec h n).2

/-- The map: a run under the map's conditions, as an execution of the protocol in the network model.

Its honest validators are the run's, and it has one event per step. -/
noncomputable def toExecution {x : Framework.RealStsMulticastMultisetLog.Exec (P.toRsts start)}
    (h : Simulable x) :
    Execution P (honestOf x) where
  startTime := 0
  start := start
  events := eventOf x
  allowed n := by
    rw [worldAt_eventOf h n]
    exact (event_spec h n).1

/-- After each number of steps, the execution's world is the world read off the run. -/
theorem toExecution_world {x : Framework.RealStsMulticastMultisetLog.Exec (P.toRsts start)}
    (h : Simulable x) (n : ℕ) :
    (toExecution h).world n = worldOf x n :=
  worldAt_eventOf h n

/-- The events of the execution are the run's steps, read by `stepEvent`. -/
theorem toExecution_events {x : Framework.RealStsMulticastMultisetLog.Exec (P.toRsts start)}
    (h : Simulable x) (n : ℕ) :
    (toExecution h).events n = eventOf x n :=
  rfl

/-- A tick of `p` that puts the message `m` on the wire is the event `send p m`. -/
theorem toExecution_events_send {x : Framework.RealStsMulticastMultisetLog.Exec (P.toRsts start)}
    (h : Simulable x) (n : ℕ) (p : ν)
    (m : μ) (htick : x.lbl n = .tick p)
    (hsent : (x.cfg (n + 1)).sent =
    (⟨m, .all⟩ : Framework.RealStsMulticastMultisetLog.Addressed ν μ).sign p ::ₘ (x.cfg n).sent) :
    (toExecution h).events n = .send p m := by
  rw [toExecution_events, eventOf, htick]
  exact stepEvent_tick_send start _ p m hsent

/-- An event of the execution is `send p m` exactly when the step is a tick of `p` that sends `m`.

The message is put on the wire to every validator; otherwise the step is an adversarial send. -/
theorem toExecution_events_send_iff
    {x : Framework.RealStsMulticastMultisetLog.Exec (P.toRsts start)} (h : Simulable x) (n : ℕ)
    (p : ν)
    (m : μ) :
    (toExecution h).events n = .send p m ↔
      (x.lbl n = .tick p ∧
        (x.cfg (n + 1)).sent =
        (⟨m, .all⟩ : Framework.RealStsMulticastMultisetLog.Addressed ν μ).sign p ::ₘ (x.cfg n).sent)
        ∨
        ∃ recipients, x.lbl n = .adversarial p m recipients :=
  stepEvent_eq_send_iff start _ _ _ _ p m

/-- The execution starts at time zero. -/
theorem toExecution_startTime {x : Framework.RealStsMulticastMultisetLog.Exec (P.toRsts start)}
    (h : Simulable x) : (toExecution h).startTime = 0 :=
  rfl

/-- The execution starts from the start states of the run's protocol. -/
theorem toExecution_start {x : Framework.RealStsMulticastMultisetLog.Exec (P.toRsts start)}
    (h : Simulable x) : (toExecution h).start = start :=
  rfl

/-- A tick of `p` either leaves the wire as it was or puts one message of `p` on it, to all. -/
theorem sent_of_tick {a : Framework.RealStsMulticastMultisetLog.Action ν μ Empty}
    {c c' : Framework.RealStsMulticastMultisetLog.Config ν μ (RstsState σ μ)} {p : ν}
    (hstep : Framework.RealStsMulticastMultisetLog.Step (P.toRsts start) a c c')
    (htick : a = .tick p) :
    c'.sent = c.sent ∨
      ∃ m, c'.sent = (⟨m, .all⟩ : Framework.RealStsMulticastMultisetLog.Addressed ν μ).sign p ::ₘ
        c.sent := by
  subst htick
  obtain ⟨-, l, t, res, hl, -, hres, hc'⟩ := hstep
  have hl : c.nodes p = some l := hl
  have hc' : c' = Framework.RealStsMulticastMultisetLog.applyNodeStepResult (P.toRsts start) p
    res c := hc'
  rcases hres with h | ⟨s', -, h⟩ | ⟨m, -, h⟩
  · subst h
    rw [applyNodeStepResult_nil _ _ _ _ l hl] at hc'
    exact .inl (by rw [hc'])
  · subst h
    rw [applyNodeStepResult_nil _ _ _ _ l hl] at hc'
    exact .inl (by rw [hc'])
  · subst h
    rw [applyNodeStepResult_send _ _ _ _ _ l hl] at hc'
    exact .inr ⟨m, by rw [hc']⟩

/-- An event of the execution is `move p s` exactly when the step is a tick of `p` that moves.

The tick puts nothing on the wire, and changes the state of `p` to `s`. -/
theorem toExecution_events_move_iff
    {x : Framework.RealStsMulticastMultisetLog.Exec (P.toRsts start)}
    (h : Simulable x) (n : ℕ) (p : ν) (s : σ) :
    (toExecution h).events n = .move p s ↔
      x.lbl n = .tick p ∧ (x.cfg (n + 1)).sent = (x.cfg n).sent ∧
        stateOf start (x.cfg (n + 1)) p ≠ stateOf start (x.cfg n) p ∧
          stateOf start (x.cfg (n + 1)) p = s := by
  rw [toExecution_events, eventOf]
  constructor
  · intro hev
    cases hl : x.lbl n with
    | tick q =>
      rw [hl] at hev
      have hstep := x.step n
      rw [hl] at hstep
      by_cases hex : ∃ m, (x.cfg (n + 1)).sent =
          (⟨m, .all⟩ : Framework.RealStsMulticastMultisetLog.Addressed ν μ).sign q ::ₘ
          (x.cfg n).sent
      · simp [stepEvent, hex] at hev
      · have hsent : (x.cfg (n + 1)).sent = (x.cfg n).sent :=
          (sent_of_tick hstep rfl).resolve_right hex
        by_cases hst : stateOf start (x.cfg (n + 1)) q = stateOf start (x.cfg n) q
        · simp [stepEvent, hex, hst] at hev
        · simp only [stepEvent, hex, ↓reduceDIte, hst, ↓reduceIte, Event.move.injEq] at hev
          obtain ⟨rfl, rfl⟩ := hev
          exact ⟨rfl, hsent, hst, rfl⟩
    | _ => rw [hl] at hev; simp [stepEvent] at hev
  · rintro ⟨htick, hsent, hst, rfl⟩
    rw [htick]
    exact stepEvent_tick_move start _ p hsent hst

/-! ### A premise carried across: partial synchrony -/

/-- The partial synchrony of the network model, read on the run. -/
def ViewSynchrony (x : Framework.RealStsMulticastMultisetLog.Exec (P.toRsts start))
    (GST Δ : ℕ) : Prop :=
  0 < Δ ∧ (∀ T, ∃ n, T ≤ timeOf x.lbl n) ∧
    ∀ n k, n ≤ k → ∀ v ∈ honestOf x, ∀ u ∈ honestOf x, ∀ m ∈ viewOf (x.cfg n) v,
      max (timeOf x.lbl n) GST + Δ ≤ timeOf x.lbl k → m ∈ viewOf (x.cfg k) u

theorem partiallySynchronous_iff {x : Framework.RealStsMulticastMultisetLog.Exec (P.toRsts start)}
    (h : Simulable x) (GST Δ : ℕ) :
    (toExecution h).PartiallySynchronous GST Δ ↔ ViewSynchrony x GST Δ := by
  simp only [Execution.PartiallySynchronous, toExecution_world]
  rfl

/-- Synchrony of the execution is the run's view synchrony from time zero. -/
theorem synchronous_iff {x : Framework.RealStsMulticastMultisetLog.Exec (P.toRsts start)}
    (h : Simulable x) (Δ : ℕ) : (toExecution h).Synchronous Δ ↔ ViewSynchrony x 0 Δ :=
  partiallySynchronous_iff h 0 Δ

/-! ### A theorem of the network model, over runs of the framework, through the map -/

/-- Through the map: a statement of an honest validator in a sent message is in its own view.

It is the network model's theorem at the execution that the map gives. -/
theorem signed_mem_viewOf {x : Framework.RealStsMulticastMultisetLog.Exec (P.toRsts start)}
    (h : Simulable x) (n : ℕ) {v : ν}
    (honest : v ∈ honestOf x) {m : μ} (sent : m ∈ sentOf (x.cfg n)) {s : ν × κ}
    (signs : s ∈ P.signed m) (signer : s.1 = v) :
    ∃ m' ∈ viewOf (x.cfg n) v, s ∈ P.signed m' := by
  have key := (toExecution h).signed_mem_view n honest (m := m)
    (by rw [toExecution_world]; exact sent) signs signer
  rwa [toExecution_world] at key

/-! ### A theorem proved directly on runs of the framework, with no condition

Crashes, crashes during a reaction, restarts from disk, corruptions and any clocks are allowed.
-/

omit [DecidableEq μ] in
theorem applyCrashDuring_nodes_nil (p : ν) (s : RstsState σ μ) (k : ℕ)
    (d : Framework.RealStsMulticastMultisetLog.Config ν μ (RstsState σ μ)) :
    (Framework.RealStsMulticastMultisetLog.applyCrashDuring p ⟨s, []⟩ k d).nodes = d.nodes := by
  simp [Framework.RealStsMulticastMultisetLog.applyCrashDuring,
      Framework.RealStsMulticastMultisetLog.applyEffects]

omit [DecidableEq μ] in
theorem applyCrashDuring_nodes_send (p : ν) (s : RstsState σ μ)
    (a : Framework.RealStsMulticastMultisetLog.Addressed ν μ) (k : ℕ)
    (d : Framework.RealStsMulticastMultisetLog.Config ν μ (RstsState σ μ)) :
    (Framework.RealStsMulticastMultisetLog.applyCrashDuring p ⟨s, [.send a]⟩ k d).nodes = d.nodes :=
    by
  cases k <;>
      simp [Framework.RealStsMulticastMultisetLog.applyCrashDuring,
      Framework.RealStsMulticastMultisetLog.applyEffects,
      Framework.RealStsMulticastMultisetLog.applyEffect]

omit [DecidableEq μ] in
theorem keeps_of_nodes {I : ν → σ → Prop}
    {c c' : Framework.RealStsMulticastMultisetLog.Config ν μ (RstsState σ μ)} (p : ν)
    (s₂ : RstsState σ μ)
    (hn : c'.nodes = fun q => if p = q then some ⟨s₂, s₂⟩ else c.nodes q) (hI : I p s₂.state)
    (hc : ∀ q l, c.nodes q = some l → I q l.st.state ∧ I q l.disk.state) :
    ∀ q l, c'.nodes q = some l → I q l.st.state ∧ I q l.disk.state := by
  intro q l hq
  by_cases h : p = q
  · subst h
    simp only [hn, ite_true, Option.some.injEq] at hq
    subst hq
    exact ⟨hI, hI⟩
  · simp only [hn, h, ite_false] at hq
    exact hc q l hq

section AnyProtocol

variable {τ Ev : Type}

omit [DecidableEq ν] [DecidableEq μ] in
theorem getElem_eq_nodes (c : Framework.RealStsMulticastMultisetLog.Config ν μ τ) (p : ν) :
    c[p] = c.nodes p :=
  rfl

omit [DecidableEq μ] in
/-- The disk writes of a reaction of one validator leave the local state of every other one. -/
theorem applyEffects_nodes_of_ne {p q : ν} (ne : p ≠ q)
    (effs : List (Framework.RealStsMulticastMultisetLog.NodeEffect ν μ τ))
    (c : Framework.RealStsMulticastMultisetLog.Config ν μ τ) :
    (Framework.RealStsMulticastMultisetLog.applyEffects p effs c).nodes q = c.nodes q := by
  induction effs generalizing c with
  | nil => rfl
  | cons ef effs ih =>
    show (Framework.RealStsMulticastMultisetLog.applyEffects p effs
      (Framework.RealStsMulticastMultisetLog.applyEffect p ef c)).nodes q = c.nodes q
    rw [ih]
    cases ef with
    | send a => rfl
    | write d =>
      simp [Framework.RealStsMulticastMultisetLog.applyEffect,
        Framework.RealStsMulticastMultisetLog.Config.setNode, getElem_eq_nodes, ne]

omit [DecidableEq μ] in
/-- After the disk writes of a reaction of a validator, its memory is as it was.

Its disk is as it was, or the state of one of the writes. -/
theorem applyEffects_nodes_self (p : ν)
    (effs : List (Framework.RealStsMulticastMultisetLog.NodeEffect ν μ τ))
    (c : Framework.RealStsMulticastMultisetLog.Config ν μ τ)
    {l₁ : Framework.RealStsMulticastMultisetLog.Local ν μ τ}
    (h : (Framework.RealStsMulticastMultisetLog.applyEffects p effs c).nodes p = some l₁) :
    ∃ l, c.nodes p = some l ∧ l₁.st = l.st ∧
      (l₁.disk = l.disk ∨ ∃ d, .write d ∈ effs ∧ l₁.disk = d) := by
  induction effs generalizing c with
  | nil => exact ⟨l₁, h, rfl, .inl rfl⟩
  | cons ef effs ih =>
    obtain ⟨l, hl, hst, hdisk⟩ := ih (Framework.RealStsMulticastMultisetLog.applyEffect p ef c) h
    cases ef with
    | send a =>
      exact ⟨l, hl, hst,
        hdisk.imp_right fun ⟨d, hd, e⟩ => ⟨d, List.mem_cons_of_mem _ hd, e⟩⟩
    | write d =>
      have hl : (c.nodes p).map (fun l => { l with disk := d }) = some l := by
        simpa [Framework.RealStsMulticastMultisetLog.applyEffect,
          Framework.RealStsMulticastMultisetLog.Config.setNode, getElem_eq_nodes] using hl
      obtain ⟨l₀, hl₀, rfl⟩ := Option.map_eq_some_iff.mp hl
      refine ⟨l₀, hl₀, hst, .inr ?_⟩
      rcases hdisk with e | ⟨d', hd', e⟩
      · exact ⟨d, List.mem_cons_self .., e⟩
      · exact ⟨d', List.mem_cons_of_mem _ hd', e⟩

omit [DecidableEq μ] in
/-- After a completed reaction of a validator, its memory is the reaction's new state.

Its disk is the persistent part of that state.

The local state of every other validator is as it was. -/
theorem applyNodeStepResult_nodes
    {Pr : Framework.RealStsMulticastMultisetLog.Protocol ν μ τ Ev} {p q : ν}
    {res : Framework.RealStsMulticastMultisetLog.NodeStepResult ν τ μ}
    {c : Framework.RealStsMulticastMultisetLog.Config ν μ τ}
    {l' : Framework.RealStsMulticastMultisetLog.Local ν μ τ}
    (h : (Framework.RealStsMulticastMultisetLog.applyNodeStepResult Pr p res c).nodes q = some l') :
    p = q ∧ l'.st = res.state ∧ l'.disk = Pr.persist res.state ∨ p ≠ q ∧ c.nodes q = some l' := by
  by_cases e : p = q
  · subst e
    have h : ((Framework.RealStsMulticastMultisetLog.applyEffects p res.effects c).nodes p).map
        (fun l => { l with st := res.state, disk := Pr.persist res.state }) = some l' := by
      simpa [Framework.RealStsMulticastMultisetLog.applyNodeStepResult,
        Framework.RealStsMulticastMultisetLog.Config.setNode, getElem_eq_nodes] using h
    obtain ⟨l₁, -, rfl⟩ := Option.map_eq_some_iff.mp h
    exact .inl ⟨rfl, rfl, rfl⟩
  · have h : (Framework.RealStsMulticastMultisetLog.applyEffects p res.effects c).nodes q =
        some l' := by
      simpa [Framework.RealStsMulticastMultisetLog.applyNodeStepResult,
        Framework.RealStsMulticastMultisetLog.Config.setNode, getElem_eq_nodes, e] using h
    exact .inr ⟨e, by rwa [applyEffects_nodes_of_ne e] at h⟩

omit [DecidableEq μ] in
/-- After a reaction of a validator that a crash interrupts, its memory is as it was.

Its disk is as it was, or the state of one of the reaction's writes.

Every other validator's local state is as it was. -/
theorem applyCrashDuring_nodes {p q : ν}
    {res : Framework.RealStsMulticastMultisetLog.NodeStepResult ν τ μ} {k : ℕ}
    {c : Framework.RealStsMulticastMultisetLog.Config ν μ τ}
    {l' : Framework.RealStsMulticastMultisetLog.Local ν μ τ}
    (h : (Framework.RealStsMulticastMultisetLog.applyCrashDuring p res k c).nodes q = some l') :
    p = q ∧ (∃ l, c.nodes q = some l ∧ l'.st = l.st ∧
      (l'.disk = l.disk ∨ ∃ d, .write d ∈ res.effects ∧ l'.disk = d)) ∨
      p ≠ q ∧ c.nodes q = some l' := by
  have h : (Framework.RealStsMulticastMultisetLog.applyEffects p (res.effects.take k) c).nodes q =
      some l' := h
  by_cases e : p = q
  · subst e
    obtain ⟨l, hl, hst, hdisk⟩ := applyEffects_nodes_self p _ c h
    exact .inl ⟨rfl, l, hl, hst,
      hdisk.imp_right fun ⟨d, hd, e⟩ => ⟨d, List.mem_of_mem_take hd, e⟩⟩
  · exact .inr ⟨e, by rwa [applyEffects_nodes_of_ne e] at h⟩

/-- What one step of a run does to the local state of a validator, for any protocol.

The state is as it was, or a completed reaction of the validator set it.

Or a crash during a reaction of the validator, a coming online, or a restart set it. -/
theorem step_local {Pr : Framework.RealStsMulticastMultisetLog.Protocol ν μ τ Ev}
    {a : Framework.RealStsMulticastMultisetLog.Action ν μ Ev}
    {c c' : Framework.RealStsMulticastMultisetLog.Config ν μ τ}
    (hstep : Framework.RealStsMulticastMultisetLog.Step Pr a c c') {q : ν}
    {l' : Framework.RealStsMulticastMultisetLog.Local ν μ τ} (hq : c'.nodes q = some l') :
    c.nodes q = some l' ∨
    -- A completed reaction of the validator, to a tick, a delivery or an event of its own.
    (∃ (na : Framework.RealStsMulticastMultisetLog.NodeAction ν μ Ev)
      (l : Framework.RealStsMulticastMultisetLog.Local ν μ τ) (t : ℕ)
      (res : Framework.RealStsMulticastMultisetLog.NodeStepResult ν τ μ),
      (a = .tick q ∧ na = .tick ∨ (∃ e, a = .deliver q e ∧ na = .deliver e) ∨
        ∃ ev, a = .custom q ev ∧ na = .custom ev) ∧
      c.nodes q = some l ∧ c.clock q = some t ∧ Pr.step q t l.st na.event res ∧
      l'.st = res.state ∧ l'.disk = Pr.persist res.state) ∨
    -- A crash during a reaction of the validator.
    (∃ (na : Framework.RealStsMulticastMultisetLog.NodeAction ν μ Ev) (k : ℕ)
      (l : Framework.RealStsMulticastMultisetLog.Local ν μ τ) (t : ℕ)
      (res : Framework.RealStsMulticastMultisetLog.NodeStepResult ν τ μ),
      a = .crashDuring q na k ∧ c.nodes q = some l ∧ c.clock q = some t ∧
      Pr.step q t l.st na.event res ∧ l'.st = l.st ∧
      (l'.disk = l.disk ∨ ∃ d, .write d ∈ res.effects ∧ l'.disk = d)) ∨
    -- The validator comes online.
    (∃ keep t, a = .restart q keep ∧ c.clock q = some t ∧ c.nodes q = none ∧
      l' = Pr.initialLocal q t) ∨
    -- A restart of the validator, from its memory or from its disk.
    (∃ (keep : Bool) (l : Framework.RealStsMulticastMultisetLog.Local ν μ τ) (t : ℕ),
      a = .restart q keep ∧ c.clock q = some t ∧ c.nodes q = some l ∧
      l'.st = Pr.restart t keep (if keep then l.st else l.disk) ∧ l'.disk = l.disk) := by
  obtain ⟨-, heff⟩ := hstep
  cases a with
  | setClock p t => exact .inl (by rw [← hq, heff]; rfl)
  | tick p =>
    obtain ⟨l, t, res, hl, ht, hres, rfl⟩ := heff
    rcases applyNodeStepResult_nodes hq with ⟨rfl, hst, hdisk⟩ | ⟨-, h⟩
    · exact .inr (.inl ⟨.tick, l, t, res, .inl ⟨rfl, rfl⟩, hl, ht, hres, hst, hdisk⟩)
    · exact .inl h
  | deliver p e =>
    rcases heff with ⟨-, rfl⟩ | ⟨-, l, t, res, hl, ht, hres, rfl⟩
    · exact .inl hq
    · rcases applyNodeStepResult_nodes hq with ⟨rfl, hst, hdisk⟩ | ⟨-, h⟩
      · exact .inr (.inl ⟨.deliver e, l, t, res, .inr (.inl ⟨e, rfl, rfl⟩), hl, ht, hres, hst,
          hdisk⟩)
      · exact .inl h
  | corrupt p =>
    subst heff
    by_cases h : p = q
    · subst h
      simp [Framework.RealStsMulticastMultisetLog.Config.setNode] at hq
    · have hq : (if p = q then none else c.nodes q) = some l' := hq
      simp only [h, ↓reduceIte] at hq
      exact .inl hq
  | crash p =>
    subst heff
    exact .inl hq
  | crashDuring p na k =>
    obtain ⟨l, t, res, hl, ht, hres, rfl⟩ := heff
    have hl : c.nodes p = some l := by cases na <;> exact hl
    have ht : c.clock p = some t := by cases na <;> exact ht
    rcases applyCrashDuring_nodes hq with ⟨rfl, l₀, hl₀, hst, hdisk⟩ | ⟨-, h⟩
    · have hl₀ : c.nodes p = some l₀ := by cases na <;> exact hl₀
      rw [hl] at hl₀
      cases hl₀
      exact .inr (.inr (.inl ⟨na, k, l, t, res, rfl, hl, ht, hres, hst, hdisk⟩))
    · have h : c.nodes q = some l' := by cases na <;> exact h
      exact .inl h
  | restart p keep =>
    obtain ⟨t, ht, rfl⟩ := heff
    by_cases h : p = q
    · subst h
      cases hl : c.nodes p with
      | none =>
        have hq : some (Pr.initialLocal p t) = some l' := by
          simpa [Framework.RealStsMulticastMultisetLog.Config.setNode, getElem_eq_nodes, hl]
            using hq
        cases hq
        exact .inr (.inr (.inr (.inl ⟨keep, t, rfl, ht, rfl, rfl⟩)))
      | some l =>
        have hq : some ({ l with st := Pr.restart t keep (if keep then l.st else l.disk) } :
            Framework.RealStsMulticastMultisetLog.Local ν μ τ) = some l' := by
          simpa [Framework.RealStsMulticastMultisetLog.Config.setNode, getElem_eq_nodes, hl]
            using hq
        cases hq
        exact .inr (.inr (.inr (.inr ⟨keep, l, t, rfl, ht, rfl, rfl, rfl⟩)))
    · have hq : (if p = q then _ else c.nodes q) = some l' := hq
      simp only [h, ↓reduceIte] at hq
      exact .inl hq
  | custom p ev =>
    obtain ⟨l, t, res, hl, ht, hres, rfl⟩ := heff
    rcases applyNodeStepResult_nodes hq with ⟨rfl, hst, hdisk⟩ | ⟨-, h⟩
    · exact .inr (.inl ⟨.custom ev, l, t, res, .inr (.inr ⟨ev, rfl, rfl⟩), hl, ht, hres, hst,
        hdisk⟩)
    · exact .inl h
  | adversarial p m recipients =>
    subst heff
    exact .inl hq

/-- One step of a run keeps a property of the states of each validator, for any protocol.

The property holds of each known validator's memory and disk before the step, and of the start.

Every reaction, with its writes, and every restart keep it. -/
theorem step_keeps_of {Pr : Framework.RealStsMulticastMultisetLog.Protocol ν μ τ Ev}
    {I : ν → τ → Prop} (init : ∀ t p, I p (Pr.init t p) ∧ I p (Pr.persist (Pr.init t p)))
    (step : ∀ p t s e res, I p s → Pr.step p t s e res →
      I p res.state ∧ I p (Pr.persist res.state) ∧ ∀ d, .write d ∈ res.effects → I p d)
    (restart : ∀ p t keep s, I p s → I p (Pr.restart t keep s))
    {a : Framework.RealStsMulticastMultisetLog.Action ν μ Ev}
    {c c' : Framework.RealStsMulticastMultisetLog.Config ν μ τ}
    (hstep : Framework.RealStsMulticastMultisetLog.Step Pr a c c')
    (hc : ∀ q l, c.nodes q = some l → I q l.st ∧ I q l.disk) :
    ∀ q l, c'.nodes q = some l → I q l.st ∧ I q l.disk := by
  intro q l' hq
  rcases step_local hstep hq with h | ⟨na, l, t, res, -, hl, -, hres, hst, hdisk⟩ |
      ⟨na, k, l, t, res, -, hl, -, hres, hst, hdisk⟩ | ⟨keep, t, -, -, -, rfl⟩ |
      ⟨keep, l, t, -, -, hl, hst, hdisk⟩
  · exact hc q l' h
  · obtain ⟨hmem, hpersist, -⟩ := step q t l.st _ res (hc q l hl).1 hres
    rw [hst, hdisk]
    exact ⟨hmem, hpersist⟩
  · obtain ⟨-, -, hwrite⟩ := step q t l.st _ res (hc q l hl).1 hres
    rw [hst]
    refine ⟨(hc q l hl).1, ?_⟩
    rcases hdisk with e | ⟨d, hd, e⟩
    · rw [e]
      exact (hc q l hl).2
    · rw [e]
      exact hwrite d hd
  · exact init t q
  · rw [hst, hdisk]
    refine ⟨restart q t keep _ ?_, (hc q l hl).2⟩
    cases keep
    · exact (hc q l hl).2
    · exact (hc q l hl).1

/-- Directly on the framework's runs, for any protocol: an invariant of each validator's states.

The start, every reaction with its writes, and every restart keep a property of states.

It then holds of every known validator's memory and disk, in every configuration of every run. -/
theorem state_invariant_of {Pr : Framework.RealStsMulticastMultisetLog.Protocol ν μ τ Ev}
    {I : ν → τ → Prop} (init : ∀ t p, I p (Pr.init t p) ∧ I p (Pr.persist (Pr.init t p)))
    (step : ∀ p t s e res, I p s → Pr.step p t s e res →
      I p res.state ∧ I p (Pr.persist res.state) ∧ ∀ d, .write d ∈ res.effects → I p d)
    (restart : ∀ p t keep s, I p s → I p (Pr.restart t keep s))
    (x : Framework.RealStsMulticastMultisetLog.Exec Pr) :
    ∀ i q l, (x.cfg i).nodes q = some l → I q l.st ∧ I q l.disk
  | 0 => by
    intro q l hq
    have := x.init.1 q
    rw [show (x.cfg 0)[q] = (x.cfg 0).nodes q from rfl, hq] at this
    cases this
  | i + 1 => step_keeps_of init step restart (x.step i) (state_invariant_of init step restart x i)

/-- A validator whose local state is known still has one after a step, or is corrupted then. -/
theorem step_nodes_ne_none {Pr : Framework.RealStsMulticastMultisetLog.Protocol ν μ τ Ev}
    {a : Framework.RealStsMulticastMultisetLog.Action ν μ Ev}
    {c c' : Framework.RealStsMulticastMultisetLog.Config ν μ τ}
    (hstep : Framework.RealStsMulticastMultisetLog.Step Pr a c c') {q : ν}
    (hq : c.nodes q ≠ none) : c'.nodes q ≠ none ∨ q ∈ c'.adv := by
  refine hstep.elim (motive := fun _ d d' => d.nodes q ≠ none → d'.nodes q ≠ none ∨ q ∈ d'.adv)
    ?setClock ?tick ?deliver ?deliverAdv ?corrupt ?crash ?crashDuring ?restart ?custom
    ?adversarial hq
  case tick =>
    intro d w _ _ res _ _ _ _ _ hq
    exact .inl fun hn => hq
      ((Framework.RealStsMulticastMultisetLog.applyNodeStepResult_getElem_eq_none_iff
        Pr w q res d).1 hn)
  case deliver =>
    intro d w e _ _ res _ _ _ _ _ _ _ hq
    exact .inl fun hn => hq
      ((Framework.RealStsMulticastMultisetLog.applyNodeStepResult_getElem_eq_none_iff
        Pr w q res (Framework.RealStsMulticastMultisetLog.receive w e.toSignedMsg d)).1 hn)
  case corrupt =>
    intro d w _ hq
    by_cases h : q = w
    · subst h
      exact .inr (Finset.mem_insert_self _ _)
    · refine .inl fun hn => hq ?_
      exact (Framework.RealStsMulticastMultisetLog.Config.setNode_other w q none d h).symm.trans hn
  case crashDuring =>
    intro d w na k _ _ res _ _ _ _ hq
    refine .inl fun hn => hq ?_
    have := (Framework.RealStsMulticastMultisetLog.applyCrashDuring_getElem_eq_none_iff
      w q res k _).1 hn
    rwa [Framework.RealStsMulticastMultisetLog.NodeAction.prepare_getElem] at this
  case restart =>
    intro d w keep t _ _ _ hq
    by_cases h : q = w
    · subst h
      exact .inl (by simp [Framework.RealStsMulticastMultisetLog.Config.setNode])
    · refine .inl fun hn => hq ?_
      exact (Framework.RealStsMulticastMultisetLog.Config.setNode_other w q _ d h).symm.trans hn
  case custom =>
    intro d w ev _ _ res _ _ _ _ _ _ hq
    exact .inl fun hn => hq
      ((Framework.RealStsMulticastMultisetLog.applyNodeStepResult_getElem_eq_none_iff
        Pr w q res d).1 hn)
  all_goals (intros; rename_i hq; exact .inl hq)

/-- A validator whose local state is known at two steps of a run is known at every step between.

It is never corrupted in between, since a corrupted validator is never brought online again. -/
theorem nodes_ne_none_between {Pr : Framework.RealStsMulticastMultisetLog.Protocol ν μ τ Ev}
    (x : Framework.RealStsMulticastMultisetLog.Exec Pr) {q : ν} {m j n : ℕ} (hmj : m ≤ j)
    (hjn : j ≤ n) (hm : (x.cfg m).nodes q ≠ none) (hn : (x.cfg n).nodes q ≠ none) :
    (x.cfg j).nodes q ≠ none := by
  -- From `m` on, the validator is known or corrupted.
  have known : ∀ i, m ≤ i → (x.cfg i).nodes q ≠ none ∨ q ∈ (x.cfg i).adv := by
    intro i hi
    induction i, hi using Nat.le_induction with
    | base => exact .inl hm
    | succ i _ ih =>
      rcases ih with h | h
      · exact step_nodes_ne_none (x.step i) h
      · exact .inr ((x.step_at i).adv_subset h)
  rcases known j hmj with h | h
  · exact h
  · -- A corrupted validator stays corrupted, and its local state stays unknown.
    exact absurd (x.getElem_eq_none_of_mem_adv n q (x.adv_mono hjn h)) hn

end AnyProtocol

/-- One step of any kind keeps a property of states that the start has and every move keeps.

The property holds of each known node's memory and of its disk. -/
theorem step_keeps {I : ν → σ → Prop} (hstart : ∀ v, I v (start v))
    (moves : ∀ v time view s s', I v s → P.Moves v time view s s' → I v s')
    {a : Framework.RealStsMulticastMultisetLog.Action ν μ Empty}
    {c c' : Framework.RealStsMulticastMultisetLog.Config ν μ (RstsState σ μ)}
    (hstep : Framework.RealStsMulticastMultisetLog.Step (P.toRsts start) a c c')
    (hc : ∀ q l, c.nodes q = some l → I q l.st.state ∧ I q l.disk.state) :
    ∀ q l, c'.nodes q = some l → I q l.st.state ∧ I q l.disk.state :=
  step_keeps_of (I := fun q s => I q s.state) (fun _ p => ⟨hstart p, hstart p⟩)
    (fun p t s e res hs hres => by
      cases e with
      | tick =>
        rcases hres with rfl | ⟨s', hm, rfl⟩ | ⟨m, -, rfl⟩
        · exact ⟨hs, hs, by simp⟩
        · exact ⟨moves p t s.view s.state s' hs hm, moves p t s.view s.state s' hs hm, by simp⟩
        · exact ⟨hs, hs, by simp⟩
      | recv m =>
        subst hres
        exact ⟨hs, hs, by simp⟩
      | custom ev => exact ev.elim)
    (fun _ _ _ _ hs => hs) hstep hc

/-- Directly on the framework's runs, with no condition: an invariant of the protocol's states.

A property that the start has and every move keeps holds of every known node's memory and disk.

It holds in every configuration of every run. -/
theorem state_invariant {I : ν → σ → Prop} (hstart : ∀ v, I v (start v))
    (moves : ∀ v time view s s', I v s → P.Moves v time view s s' → I v s')
    (x : Framework.RealStsMulticastMultisetLog.Exec (P.toRsts start)) :
    ∀ i q l, (x.cfg i).nodes q = some l → I q l.st.state ∧ I q l.disk.state
  | 0 => by
    intro q l hq
    have := x.init.1 q
    rw [getElem_config_eq_nodes, hq] at this
    cases this
  | i + 1 => step_keeps hstart moves (x.step i) (state_invariant hstart moves x i)

/-! ### Two steps of one validator, directly on the framework's runs -/

omit [DecidableEq ν] [DecidableEq μ] in
/-- A reaction of the protocol writes nothing to the disk. -/
theorem toRsts_write_not_mem {p : ν} {t : ℕ} {s : RstsState σ μ}
    {e : Framework.RealStsMulticastMultisetLog.Event ν μ Empty}
    {res : Framework.RealStsMulticastMultisetLog.NodeStepResult ν (RstsState σ μ) μ}
    (hres : (P.toRsts start).step p t s e res) (d : RstsState σ μ) :
    .write d ∉ res.effects := by
  cases e with
  | tick => rcases hres with rfl | ⟨s', -, rfl⟩ | ⟨m, -, rfl⟩ <;> simp
  | recv m =>
    subst hres
    simp
  | custom ev => exact ev.elim

/-- On every run, each known validator's disk holds its memory. -/
theorem disk_eq_st_of_nodes (x : Framework.RealStsMulticastMultisetLog.Exec (P.toRsts start)) :
    ∀ i q l, (x.cfg i).nodes q = some l → l.disk = l.st
  | 0 => by
    intro q l hq
    have := x.init.1 q
    rw [getElem_config_eq_nodes, hq] at this
    cases this
  | i + 1 => by
    intro q l' hq
    have ih := disk_eq_st_of_nodes x i
    rcases step_local (x.step i) hq with h | ⟨na, l, t, res, -, hl, -, hres, hst, hdisk⟩ |
        ⟨na, k, l, t, res, -, hl, -, hres, hst, hdisk⟩ | ⟨keep, t, -, -, -, rfl⟩ |
        ⟨keep, l, t, -, -, hl, hst, hdisk⟩
    · exact ih q l' h
    · rw [hst, hdisk]
      rfl
    · -- A reaction of the protocol writes nothing to the disk.
      rw [hst]
      rcases hdisk with e | ⟨d, hd, -⟩
      · rw [e]
        exact ih q l hl
      · exact absurd hd (toRsts_write_not_mem hres d)
    · rfl
    · rw [hst, hdisk]
      cases keep
      · rfl
      · exact ih q l hl

/-- Between two consecutive steps at which a validator's state is known, it is kept or moved.

The protocol state after the step is the one before it, or one that a move of the protocol leads to.

A restart from disk keeps it, since the disk holds the memory. -/
theorem state_eq_or_moves (x : Framework.RealStsMulticastMultisetLog.Exec (P.toRsts start))
    {i : ℕ} {q : ν} {l l' : Framework.RealStsMulticastMultisetLog.Local ν μ (RstsState σ μ)}
    (before : (x.cfg i).nodes q = some l) (after : (x.cfg (i + 1)).nodes q = some l') :
    l'.st.state = l.st.state ∨ ∃ time view, P.Moves q time view l.st.state l'.st.state := by
  rcases step_local (x.step i) after with h | ⟨na, l₀, t, res, -, hl, -, hres, hst, -⟩ |
      ⟨na, k, l₀, t, res, -, hl, -, -, hst, -⟩ | ⟨keep, t, -, -, hl, -⟩ |
      ⟨keep, l₀, t, -, -, hl, hst, -⟩
  · rw [before] at h
    cases h
    exact .inl rfl
  · rw [before] at hl
    cases hl
    rw [hst]
    cases e : na.event with
    | tick =>
      rw [e] at hres
      rcases hres with rfl | ⟨s', moved, rfl⟩ | ⟨m, -, rfl⟩
      · exact .inl rfl
      · exact .inr ⟨t, l.st.view, moved⟩
      · exact .inl rfl
    | recv m =>
      rw [e] at hres
      subst hres
      exact .inl rfl
    | custom ev => exact ev.elim
  · rw [before] at hl
    cases hl
    rw [hst]
    exact .inl rfl
  · rw [before] at hl
    cases hl
  · rw [before] at hl
    cases hl
    rw [hst]
    cases keep
    · exact .inl (by rw [disk_eq_st_of_nodes x i q l before]; rfl)
    · exact .inl rfl

/-- A validator's protocol state at a later step is reached from an earlier one by moves.

Its state must be known at both steps.

Between them it is known at every step, and each step keeps its state or makes one move. -/
theorem moves_reach_of_nodes (x : Framework.RealStsMulticastMultisetLog.Exec (P.toRsts start))
    {m n : ℕ} (le : m ≤ n) {q : ν}
    {l l' : Framework.RealStsMulticastMultisetLog.Local ν μ (RstsState σ μ)}
    (atFirst : (x.cfg m).nodes q = some l) (atLast : (x.cfg n).nodes q = some l') :
    Relation.ReflTransGen (fun s s' => ∃ time view, P.Moves q time view s s') l.st.state
      l'.st.state := by
  have reach : ∀ j, m ≤ j → j ≤ n → ∀ lj, (x.cfg j).nodes q = some lj →
      Relation.ReflTransGen (fun s s' => ∃ time view, P.Moves q time view s s') l.st.state
        lj.st.state := by
    intro j hmj
    induction j, hmj using Nat.le_induction with
    | base =>
      intro _ lj hlj
      rw [atFirst] at hlj
      cases hlj
      exact .refl
    | succ j hmj ih =>
      intro hjn lj hlj
      obtain ⟨lk, hlk⟩ := Option.ne_none_iff_exists'.mp
        (nodes_ne_none_between x (q := q) hmj (Nat.le_of_succ_le hjn) (by simp [atFirst])
          (by simp [atLast]))
      rcases state_eq_or_moves x hlk hlj with same | moved
      · rw [same]
        exact ih (Nat.le_of_succ_le hjn) lk hlk
      · exact .tail (ih (Nat.le_of_succ_le hjn) lk hlk) moved
  exact reach n le le_rfl l' atLast

/-- A validator whose state is known came online from its start state at an earlier step.

From that step on its state is known. -/
theorem exists_start_of_nodes (x : Framework.RealStsMulticastMultisetLog.Exec (P.toRsts start)) :
    ∀ n q l, (x.cfg n).nodes q = some l →
      ∃ m ≤ n, ∃ l₀, (x.cfg m).nodes q = some l₀ ∧ l₀.st.state = start q
  | 0 => by
    intro q l hq
    have := x.init.1 q
    rw [getElem_config_eq_nodes, hq] at this
    cases this
  | n + 1 => by
    intro q l' hq
    rcases step_local (x.step n) hq with h | ⟨-, l, -, -, -, hl, -⟩ |
        ⟨-, -, l, -, -, -, hl, -⟩ | ⟨keep, t, -, -, -, rfl⟩ | ⟨-, l, -, -, -, hl, -⟩
    · obtain ⟨m, hm, rest⟩ := exists_start_of_nodes x n q l' h
      exact ⟨m, Nat.le_succ_of_le hm, rest⟩
    · obtain ⟨m, hm, rest⟩ := exists_start_of_nodes x n q l hl
      exact ⟨m, Nat.le_succ_of_le hm, rest⟩
    · obtain ⟨m, hm, rest⟩ := exists_start_of_nodes x n q l hl
      exact ⟨m, Nat.le_succ_of_le hm, rest⟩
    · exact ⟨n + 1, le_rfl, _, hq, rfl⟩
    · obtain ⟨m, hm, rest⟩ := exists_start_of_nodes x n q l hl
      exact ⟨m, Nat.le_succ_of_le hm, rest⟩

/-! ### Views and the wire, directly on the framework's runs -/

section AnyProtocol

variable {τ Ev : Type}

/-- After a step, a signed message in a validator's view was in it before, or is on the wire. -/
theorem step_mem_view {Pr : Framework.RealStsMulticastMultisetLog.Protocol ν μ τ Ev}
    {a : Framework.RealStsMulticastMultisetLog.Action ν μ Ev}
    {c c' : Framework.RealStsMulticastMultisetLog.Config ν μ τ}
    (hstep : Framework.RealStsMulticastMultisetLog.Step Pr a c c') (v : ν)
    {sm : Framework.RealStsMulticastMultisetLog.SignedMsg ν μ} :
    sm ∈ c'.view v → sm ∈ c.view v ∨ ∃ e ∈ c.sent, e.toSignedMsg = sm := by
  refine hstep.elim (motive := fun _ d d' => sm ∈ d'.view v →
      sm ∈ d.view v ∨ ∃ e ∈ d.sent, e.toSignedMsg = sm)
    ?setClock ?tick ?deliver ?deliverAdv ?corrupt ?crash ?crashDuring ?restart ?custom
    ?adversarial
  case tick =>
    intro d w _ _ res _ _ _ _ _ hm
    rw [Framework.RealStsMulticastMultisetLog.applyNodeStepResult_view] at hm
    exact .inl hm
  case custom =>
    intro d w _ _ _ res _ _ _ _ _ _ hm
    rw [Framework.RealStsMulticastMultisetLog.applyNodeStepResult_view] at hm
    exact .inl hm
  case deliver =>
    intro d w e _ _ res hsent _ _ _ _ _ _ hm
    rw [Framework.RealStsMulticastMultisetLog.applyNodeStepResult_view,
      Framework.RealStsMulticastMultisetLog.receive_view] at hm
    split_ifs at hm with hw
    · subst hw
      rcases Finset.mem_insert.mp hm with rfl | hm
      · exact .inr ⟨e, hsent, rfl⟩
      · exact .inl hm
    · exact .inl hm
  case deliverAdv =>
    intro d w e hsent _ _ hm
    rw [Framework.RealStsMulticastMultisetLog.receive_view] at hm
    split_ifs at hm with hw
    · subst hw
      rcases Finset.mem_insert.mp hm with rfl | hm
      · exact .inr ⟨e, hsent, rfl⟩
      · exact .inl hm
    · exact .inl hm
  case crashDuring =>
    intro d w na k _ _ res hen _ _ _ hm
    rw [Framework.RealStsMulticastMultisetLog.applyCrashDuring_view] at hm
    cases na with
    | tick => exact .inl hm
    | custom ev => exact .inl hm
    | deliver e =>
      obtain ⟨-, -, -, -, -, -, hsent, -⟩ := hen
      rw [Framework.RealStsMulticastMultisetLog.NodeAction.prepare_deliver,
        Framework.RealStsMulticastMultisetLog.receive_view] at hm
      split_ifs at hm with hw
      · subst hw
        rcases Finset.mem_insert.mp hm with rfl | hm
        · exact .inr ⟨e, hsent, rfl⟩
        · exact .inl hm
      · exact .inl hm
  all_goals (intros; rename_i hm; exact .inl hm)

/-- On every run, each signed message in a validator's view is carried by an envelope on the wire.
-/
theorem exists_sent_of_mem_view {Pr : Framework.RealStsMulticastMultisetLog.Protocol ν μ τ Ev}
    (x : Framework.RealStsMulticastMultisetLog.Exec Pr) :
    ∀ i v, ∀ sm ∈ (x.cfg i).view v, ∃ e ∈ (x.cfg i).sent, e.toSignedMsg = sm
  | 0 => by
    intro v sm hm
    rw [x.init.2.2.1 v] at hm
    simp at hm
  | i + 1 => by
    intro v sm hm
    have grows := (x.step i).sent_le
    rcases step_mem_view (x.step i) v hm with h | ⟨e, he, rfl⟩
    · obtain ⟨e, he, rfl⟩ := exists_sent_of_mem_view x i v sm h
      exact ⟨e, Multiset.mem_of_le grows he, rfl⟩
    · exact ⟨e, Multiset.mem_of_le grows he, rfl⟩

end AnyProtocol

section AnyRstsProtocol

variable {Ev : Type}

omit [DecidableEq ν] [DecidableEq μ] in
/-- The wire of a later configuration holds every message on the wire of an earlier one. -/
theorem sentOf_subset_of_le
    {c c' : Framework.RealStsMulticastMultisetLog.Config ν μ (RstsState σ μ)}
    (le : c.sent ≤ c'.sent) : sentOf c ⊆ sentOf c' := by
  rintro m ⟨e, he, rfl⟩
  exact ⟨e, Multiset.mem_of_le le he, rfl⟩

omit [DecidableEq ν] [DecidableEq μ] in
/-- A validator's view in the network model grows with its delivered messages and the wire. -/
theorem viewOf_subset_of_le
    {c c' : Framework.RealStsMulticastMultisetLog.Config ν μ (RstsState σ μ)} {v : ν}
    (view : c.view v ⊆ c'.view v) (le : c.sent ≤ c'.sent) : viewOf c v ⊆ viewOf c' v := by
  rintro m (⟨sm, hsm, rfl⟩ | ⟨e, he, hs, rfl⟩)
  · exact .inl ⟨sm, view hsm, rfl⟩
  · exact .inr ⟨e, Multiset.mem_of_le le he, hs, rfl⟩

/-- On every run, the wire only grows. -/
theorem sentOf_mono
    {Pr : Framework.RealStsMulticastMultisetLog.Protocol ν μ (RstsState σ μ) Ev}
    (x : Framework.RealStsMulticastMultisetLog.Exec Pr) {i j : ℕ} (le : i ≤ j) :
    sentOf (x.cfg i) ⊆ sentOf (x.cfg j) :=
  sentOf_subset_of_le (x.sent_mono le)

/-- On every run, each validator's view in the network model only grows. -/
theorem viewOf_mono
    {Pr : Framework.RealStsMulticastMultisetLog.Protocol ν μ (RstsState σ μ) Ev}
    (x : Framework.RealStsMulticastMultisetLog.Exec Pr) (v : ν) {i j : ℕ} (le : i ≤ j) :
    viewOf (x.cfg i) v ⊆ viewOf (x.cfg j) v :=
  viewOf_subset_of_le (x.view_mono v le) (x.sent_mono le)

/-- On every run, each validator's view in the network model holds only messages on the wire. -/
theorem viewOf_subset_sentOf
    {Pr : Framework.RealStsMulticastMultisetLog.Protocol ν μ (RstsState σ μ) Ev}
    (x : Framework.RealStsMulticastMultisetLog.Exec Pr) (i : ℕ) (v : ν) :
    viewOf (x.cfg i) v ⊆ sentOf (x.cfg i) := by
  rintro m (⟨sm, hsm, rfl⟩ | ⟨e, he, -, rfl⟩)
  · obtain ⟨e, he, rfl⟩ := exists_sent_of_mem_view x i v sm hsm
    exact ⟨e, he, rfl⟩
  · exact ⟨e, he, rfl⟩

end AnyRstsProtocol

omit [DecidableEq ν] [DecidableEq μ] in
/-- A reaction of the protocol keeps every message of the node's own record of its view. -/
theorem toRsts_view_subset {p : ν} {t : ℕ} {s : RstsState σ μ}
    {e : Framework.RealStsMulticastMultisetLog.Event ν μ Empty}
    {res : Framework.RealStsMulticastMultisetLog.NodeStepResult ν (RstsState σ μ) μ}
    (hres : (P.toRsts start).step p t s e res) : s.view ⊆ res.state.view := by
  cases e with
  | tick =>
    rcases hres with rfl | ⟨s', -, rfl⟩ | ⟨m, -, rfl⟩
    · exact subset_rfl
    · exact subset_rfl
    · exact Set.subset_insert _ _
  | recv m =>
    subst hres
    exact Set.subset_insert _ _
  | custom ev => exact ev.elim

/-- One step keeps each known node's record of its view in its view in the network model.

It holds of the record in memory and of the record on disk. -/
theorem step_view_subset_viewOf {a : Framework.RealStsMulticastMultisetLog.Action ν μ Empty}
    {c c' : Framework.RealStsMulticastMultisetLog.Config ν μ (RstsState σ μ)}
    (hstep : Framework.RealStsMulticastMultisetLog.Step (P.toRsts start) a c c')
    (hc : ∀ q l, c.nodes q = some l → l.st.view ⊆ viewOf c q ∧ l.disk.view ⊆ viewOf c q) :
    ∀ q l, c'.nodes q = some l → l.st.view ⊆ viewOf c' q ∧ l.disk.view ⊆ viewOf c' q := by
  have grows : ∀ q, viewOf c q ⊆ viewOf c' q := fun q =>
    viewOf_subset_of_le (hstep.view_subset q) hstep.sent_le
  refine hstep.elim (motive := fun _ d d' =>
      (∀ q l, d.nodes q = some l → l.st.view ⊆ viewOf d q ∧ l.disk.view ⊆ viewOf d q) →
      (∀ q, viewOf d q ⊆ viewOf d' q) →
      ∀ q l, d'.nodes q = some l → l.st.view ⊆ viewOf d' q ∧ l.disk.view ⊆ viewOf d' q)
    ?setClock ?tick ?deliver ?deliverAdv ?corrupt ?crash ?crashDuring ?restart ?custom
    ?adversarial hc grows
  case tick =>
    intro d w l t res _ _ hl _ hres hc grows q l' hq
    rcases applyNodeStepResult_nodes hq with ⟨rfl, hst, hdisk⟩ | ⟨-, h⟩
    · have old := (hc w l hl).1.trans (grows w)
      have keeps : res.state.view ⊆
          viewOf (Framework.RealStsMulticastMultisetLog.applyNodeStepResult (P.toRsts start) w res
            d) w := by
        rcases hres with rfl | ⟨s', -, rfl⟩ | ⟨m, -, rfl⟩
        · exact old
        · exact old
        · refine Set.insert_subset_iff.mpr ⟨?_, old⟩
          rw [applyNodeStepResult_send _ _ _ _ _ l hl]
          exact .inr ⟨_, Multiset.mem_cons_self _ _, rfl, rfl⟩
      rw [hst, hdisk]
      exact ⟨keeps, keeps⟩
    · obtain ⟨h1, h2⟩ := hc q l' h
      exact ⟨h1.trans (grows q), h2.trans (grows q)⟩
  case deliver =>
    intro d w e l t res _ _ _ _ hl _ hres hc grows q l' hq
    rcases applyNodeStepResult_nodes hq with ⟨rfl, hst, hdisk⟩ | ⟨-, h⟩
    · have old := (hc w l hl).1.trans (grows w)
      have keeps : res.state.view ⊆
          viewOf (Framework.RealStsMulticastMultisetLog.applyNodeStepResult (P.toRsts start) w res
            (Framework.RealStsMulticastMultisetLog.receive w e.toSignedMsg d)) w := by
        subst hres
        refine Set.insert_subset_iff.mpr ⟨?_, old⟩
        refine .inl ⟨e.toSignedMsg, ?_, rfl⟩
        rw [Framework.RealStsMulticastMultisetLog.applyNodeStepResult_view,
          Framework.RealStsMulticastMultisetLog.receive_view_self]
        exact Finset.mem_insert_self _ _
      rw [hst, hdisk]
      exact ⟨keeps, keeps⟩
    · obtain ⟨h1, h2⟩ := hc q l' h
      exact ⟨h1.trans (grows q), h2.trans (grows q)⟩
  case crashDuring =>
    intro d w na k l t res _ hl _ hres hc grows q l' hq
    rcases applyCrashDuring_nodes hq with ⟨rfl, l₀, hl₀, hst, hdisk⟩ | ⟨-, h⟩
    · have hl₀ : d.nodes w = some l₀ := by cases na <;> exact hl₀
      obtain ⟨h1, h2⟩ := hc w l₀ hl₀
      rw [hst]
      refine ⟨h1.trans (grows w), ?_⟩
      rcases hdisk with e | ⟨dd, hd, -⟩
      · rw [e]
        exact h2.trans (grows w)
      · exact absurd hd (toRsts_write_not_mem hres dd)
    · have h : d.nodes q = some l' := by cases na <;> exact h
      obtain ⟨h1, h2⟩ := hc q l' h
      exact ⟨h1.trans (grows q), h2.trans (grows q)⟩
  case corrupt =>
    intro d w _ hc grows q l' hq
    by_cases h : w = q
    · subst h
      simp [Framework.RealStsMulticastMultisetLog.Config.setNode] at hq
    · have hq : (if w = q then none else d.nodes q) = some l' := hq
      simp only [h, ↓reduceIte] at hq
      obtain ⟨h1, h2⟩ := hc q l' hq
      exact ⟨h1.trans (grows q), h2.trans (grows q)⟩
  case restart =>
    intro d w keep t _ _ _ hc grows q l' hq
    by_cases h : w = q
    · subst h
      cases hl : d.nodes w with
      | none =>
        have hq : some ((P.toRsts start).initialLocal w t) = some l' := by
          simpa [Framework.RealStsMulticastMultisetLog.Config.setNode, getElem_eq_nodes, hl]
            using hq
        cases hq
        exact ⟨Set.empty_subset _, Set.empty_subset _⟩
      | some l =>
        have hq : some ({ l with
            st := ((P.toRsts start).restart t keep (if keep then l.st else l.disk)) } :
            Framework.RealStsMulticastMultisetLog.Local ν μ (RstsState σ μ)) = some l' := by
          simpa [Framework.RealStsMulticastMultisetLog.Config.setNode, getElem_eq_nodes, hl]
            using hq
        cases hq
        obtain ⟨h1, h2⟩ := hc w l hl
        refine ⟨?_, h2.trans (grows w)⟩
        cases keep
        · exact h2.trans (grows w)
        · exact h1.trans (grows w)
    · have hq : (if w = q then _ else d.nodes q) = some l' := hq
      simp only [h, ↓reduceIte] at hq
      obtain ⟨h1, h2⟩ := hc q l' hq
      exact ⟨h1.trans (grows q), h2.trans (grows q)⟩
  case custom => intro d w ev; exact ev.elim
  all_goals
    intros
    rename_i hc grows q l' hq
    obtain ⟨h1, h2⟩ := hc q l' hq
    exact ⟨h1.trans (grows q), h2.trans (grows q)⟩

/-- On every run, a known node's record of its view is in its view in the network model.

It holds of the record in memory and of the record on disk. -/
theorem view_subset_viewOf (x : Framework.RealStsMulticastMultisetLog.Exec (P.toRsts start)) :
    ∀ i q l, (x.cfg i).nodes q = some l →
      l.st.view ⊆ viewOf (x.cfg i) q ∧ l.disk.view ⊆ viewOf (x.cfg i) q
  | 0 => by
    intro q l hq
    have := x.init.1 q
    rw [getElem_config_eq_nodes, hq] at this
    cases this
  | i + 1 => step_view_subset_viewOf (x.step i) (view_subset_viewOf x i)

/-- On every run, a known node's record of its view holds only messages on the wire. -/
theorem view_subset_sentOf (x : Framework.RealStsMulticastMultisetLog.Exec (P.toRsts start))
    {i : ℕ} {q : ν} {l : Framework.RealStsMulticastMultisetLog.Local ν μ (RstsState σ μ)}
    (isKnown : (x.cfg i).nodes q = some l) : l.st.view ⊆ sentOf (x.cfg i) :=
  (view_subset_viewOf x i q l isKnown).1.trans (viewOf_subset_sentOf x i q)

/-- Between two consecutive steps at which a node's state is known, its record only grows. -/
theorem view_subset_succ (x : Framework.RealStsMulticastMultisetLog.Exec (P.toRsts start))
    {i : ℕ} {q : ν} {l l' : Framework.RealStsMulticastMultisetLog.Local ν μ (RstsState σ μ)}
    (before : (x.cfg i).nodes q = some l) (after : (x.cfg (i + 1)).nodes q = some l') :
    l.st.view ⊆ l'.st.view := by
  rcases step_local (x.step i) after with h | ⟨na, l₀, t, res, -, hl, -, hres, hst, -⟩ |
      ⟨na, k, l₀, t, res, -, hl, -, -, hst, -⟩ | ⟨keep, t, -, -, hl, -⟩ |
      ⟨keep, l₀, t, -, -, hl, hst, -⟩
  · rw [before] at h
    cases h
    exact subset_rfl
  · rw [before] at hl
    cases hl
    rw [hst]
    exact toRsts_view_subset hres
  · rw [before] at hl
    cases hl
    rw [hst]
  · rw [before] at hl
    cases hl
  · rw [before] at hl
    cases hl
    rw [hst]
    cases keep
    · show l.st.view ⊆ l.disk.view
      rw [disk_eq_st_of_nodes x i q l before]
    · exact subset_rfl

/-- A node's record of its view at a later step holds its record at an earlier one.

Its state must be known at both steps. -/
theorem view_mono_of_nodes (x : Framework.RealStsMulticastMultisetLog.Exec (P.toRsts start))
    {m n : ℕ} (le : m ≤ n) {q : ν}
    {l l' : Framework.RealStsMulticastMultisetLog.Local ν μ (RstsState σ μ)}
    (atFirst : (x.cfg m).nodes q = some l) (atLast : (x.cfg n).nodes q = some l') :
    l.st.view ⊆ l'.st.view := by
  have grows : ∀ j, m ≤ j → j ≤ n → ∀ lj, (x.cfg j).nodes q = some lj → l.st.view ⊆ lj.st.view := by
    intro j hmj
    induction j, hmj using Nat.le_induction with
    | base =>
      intro _ lj hlj
      rw [atFirst] at hlj
      cases hlj
      exact subset_rfl
    | succ j hmj ih =>
      intro hjn lj hlj
      obtain ⟨lk, hlk⟩ := Option.ne_none_iff_exists'.mp
        (nodes_ne_none_between x (q := q) hmj (Nat.le_of_succ_le hjn) (by simp [atFirst])
          (by simp [atLast]))
      exact (ih (Nat.le_of_succ_le hjn) lk hlk).trans (view_subset_succ x hlk hlj)
  exact grows n le le_rfl l' atLast

/-- Between two consecutive steps at which a node's state is known, it is kept or moved.

The move reads the node's own record of its view before the step. -/
theorem state_eq_or_moves_of_view
    (x : Framework.RealStsMulticastMultisetLog.Exec (P.toRsts start))
    {i : ℕ} {q : ν} {l l' : Framework.RealStsMulticastMultisetLog.Local ν μ (RstsState σ μ)}
    (before : (x.cfg i).nodes q = some l) (after : (x.cfg (i + 1)).nodes q = some l') :
    l'.st.state = l.st.state ∨ ∃ time, P.Moves q time l.st.view l.st.state l'.st.state := by
  rcases step_local (x.step i) after with h | ⟨na, l₀, t, res, -, hl, -, hres, hst, -⟩ |
      ⟨na, k, l₀, t, res, -, hl, -, -, hst, -⟩ | ⟨keep, t, -, -, hl, -⟩ |
      ⟨keep, l₀, t, -, -, hl, hst, -⟩
  · rw [before] at h
    cases h
    exact .inl rfl
  · rw [before] at hl
    cases hl
    rw [hst]
    cases e : na.event with
    | tick =>
      rw [e] at hres
      rcases hres with rfl | ⟨s', moved, rfl⟩ | ⟨m, -, rfl⟩
      · exact .inl rfl
      · exact .inr ⟨t, moved⟩
      · exact .inl rfl
    | recv m =>
      rw [e] at hres
      subst hres
      exact .inl rfl
    | custom ev => exact ev.elim
  · rw [before] at hl
    cases hl
    rw [hst]
    exact .inl rfl
  · rw [before] at hl
    cases hl
  · rw [before] at hl
    cases hl
    rw [hst]
    cases keep
    · exact .inl (by rw [disk_eq_st_of_nodes x i q l before]; rfl)
    · exact .inl rfl

/-- A property of a known store that its validator's start lacks was brought about by a move.

The move is at an earlier step, between two steps at which the state is known.

It reads the node's own record of its view, and the state before it lacks the property. -/
theorem start_or_exists_moves (x : Framework.RealStsMulticastMultisetLog.Exec (P.toRsts start))
    {n : ℕ} {q : ν} {l : Framework.RealStsMulticastMultisetLog.Local ν μ (RstsState σ μ)}
    (isKnown : (x.cfg n).nodes q = some l) {R : σ → Prop} (holds : R l.st.state) :
    R (start q) ∨ ∃ i < n, ∃ lᵢ lᵢ' : Framework.RealStsMulticastMultisetLog.Local ν μ
        (RstsState σ μ), (x.cfg i).nodes q = some lᵢ ∧ (x.cfg (i + 1)).nodes q = some lᵢ' ∧
      ¬ R lᵢ.st.state ∧ R lᵢ'.st.state ∧
      ∃ time, P.Moves q time lᵢ.st.view lᵢ.st.state lᵢ'.st.state := by
  obtain ⟨m, hm, l₀, h₀, first⟩ := exists_start_of_nodes x n q l isKnown
  have key : ∀ j, m ≤ j → j ≤ n → ∀ lj, (x.cfg j).nodes q = some lj → R lj.st.state →
      R (start q) ∨ ∃ i < j, ∃ lᵢ lᵢ' : Framework.RealStsMulticastMultisetLog.Local ν μ
          (RstsState σ μ), (x.cfg i).nodes q = some lᵢ ∧ (x.cfg (i + 1)).nodes q = some lᵢ' ∧
        ¬ R lᵢ.st.state ∧ R lᵢ'.st.state ∧
        ∃ time, P.Moves q time lᵢ.st.view lᵢ.st.state lᵢ'.st.state := by
    intro j hmj
    induction j, hmj using Nat.le_induction with
    | base =>
      intro _ lj hlj hR
      rw [h₀] at hlj
      cases hlj
      exact .inl (first ▸ hR)
    | succ j hmj ih =>
      intro hjn lj hlj hR
      obtain ⟨lk, hlk⟩ := Option.ne_none_iff_exists'.mp
        (nodes_ne_none_between x (q := q) hmj (Nat.le_of_succ_le hjn) (by simp [h₀])
          (by simp [isKnown]))
      by_cases hk : R lk.st.state
      · rcases ih (Nat.le_of_succ_le hjn) lk hlk hk with h | ⟨i, hi, rest⟩
        · exact .inl h
        · exact .inr ⟨i, Nat.lt_succ_of_lt hi, rest⟩
      · rcases state_eq_or_moves_of_view x hlk hlj with same | moved
        · exact absurd (same ▸ hR) hk
        · exact .inr ⟨j, Nat.lt_succ_self j, lk, lj, hlk, hlj, hk, hR, moved⟩
  exact key n hm le_rfl l isKnown holds

/-- Directly on the framework's runs, with no condition: an invariant of states and records.

A property of a state and a record of a view holds of each known node's memory and disk.

The start with an empty record has it, and every move keeps it. A larger record keeps it. -/
theorem state_view_invariant {I : ν → σ → Set μ → Prop} (hstart : ∀ v, I v (start v) ∅)
    (moves : ∀ v time view s s', I v s view → P.Moves v time view s s' → I v s' view)
    (grows : ∀ v s view m, I v s view → I v s (insert m view))
    (x : Framework.RealStsMulticastMultisetLog.Exec (P.toRsts start)) :
    ∀ i q l, (x.cfg i).nodes q = some l →
      I q l.st.state l.st.view ∧ I q l.disk.state l.disk.view :=
  state_invariant_of (Pr := P.toRsts start) (I := fun q s => I q s.state s.view)
    (fun _ p => ⟨hstart p, hstart p⟩)
    (fun p t s e res hs hres => by
      cases e with
      | tick =>
        rcases hres with rfl | ⟨s', hm, rfl⟩ | ⟨m, -, rfl⟩
        · exact ⟨hs, hs, by simp⟩
        · exact ⟨moves p t s.view s.state s' hs hm, moves p t s.view s.state s' hs hm, by simp⟩
        · exact ⟨grows p s.state s.view m hs, grows p s.state s.view m hs, by simp⟩
      | recv m =>
        subst hres
        exact ⟨grows p s.state s.view _ hs, grows p s.state s.view _ hs, by simp⟩
      | custom ev => exact ev.elim)
    (fun _ _ _ _ hs => hs) x

/-! ### A result that uses both: it holds under the map's conditions -/

/-- Under the map's conditions, a known node's state has an invariant property of the protocol.

A statement that the node signed in a sent message is also in a message that it has recorded.

The first part holds directly on the run, and the second through the map. -/
theorem signed_mem_seen {I : ν → σ → Prop} (hstart : ∀ v, I v (start v))
    (moves : ∀ v time view s s', I v s → P.Moves v time view s s' → I v s')
    {x : Framework.RealStsMulticastMultisetLog.Exec (P.toRsts start)} (h : Simulable x) (n : ℕ)
    {v : ν}
    {l : Framework.RealStsMulticastMultisetLog.Local ν μ (RstsState σ μ)}
    (hl : (x.cfg n).nodes v = some l) {m : μ}
    (sent : m ∈ sentOf (x.cfg n)) {s : ν × κ} (signs : s ∈ P.signed m) (signer : s.1 = v) :
    I v l.st.state ∧ ∃ m' ∈ l.st.view, s ∈ P.signed m' := by
  obtain ⟨hJ, -, hseen⟩ := (inv_of_simulable h n).known v l hl
  refine ⟨(state_invariant hstart moves x n v l hl).1, ?_⟩
  rw [hseen]
  exact signed_mem_viewOf h n hJ sent signs signer

/-! ### The tick condition from two conditions of the framework -/

omit [DecidableEq ν] [DecidableEq μ] in
theorem timeOf_mono (lbl : ℕ → Framework.RealStsMulticastMultisetLog.Action ν μ Empty) {i j : ℕ}
    (hij : i ≤ j) :
    timeOf lbl i ≤ timeOf lbl j := by
  induction hij with
  | refl => exact le_rfl
  | @step j' _ ih =>
    refine ih.trans ?_
    show timeOf lbl j' ≤ nextTime (timeOf lbl j') (lbl j')
    cases lbl j' <;> simp [nextTime]

omit [DecidableEq ν] [DecidableEq μ] in
theorem le_timeOf (lbl : ℕ → Framework.RealStsMulticastMultisetLog.Action ν μ Empty) {j i : ℕ}
    (hji : j < i) {q : ν} {t : ℕ}
    (hj : lbl j = .setClock q t) : t ≤ timeOf lbl i := by
  refine le_trans ?_ (timeOf_mono lbl hji)
  show t ≤ nextTime (timeOf lbl j) (lbl j)
  rw [hj]
  exact Nat.le_max_right _ _

omit [DecidableEq ν] [DecidableEq μ] in
theorem timeOf_le (lbl : ℕ → Framework.RealStsMulticastMultisetLog.Action ν μ Empty) (R : ℕ) :
    ∀ i, (∀ j < i, ∀ q t, lbl j = .setClock q t → t ≤ R) → timeOf lbl i ≤ R
  | 0, _ => Nat.zero_le _
  | i + 1, hall => by
    have ih := timeOf_le lbl R i fun j hj q t h => hall j (Nat.lt_succ_of_lt hj) q t h
    show nextTime (timeOf lbl i) (lbl i) ≤ R
    cases hl : lbl i with
    | setClock q t => exact Nat.max_le.mpr ⟨ih, hall i (Nat.lt_succ_self i) q t hl⟩
    | _ => exact ih

/-- A clock that reads `r` was set to `r` by an earlier step (any protocol, any run). -/
theorem exists_setClock_of_clock {Node Msg NodeState Ev : Type} [DecidableEq Node]
    [DecidableEq Msg] {Pr : Framework.RealStsMulticastMultisetLog.Protocol Node Msg NodeState Ev}
    (x : Framework.RealStsMulticastMultisetLog.Exec Pr) (p : Node) (r : ℕ) :
    ∀ i, (x.cfg i).clock p = some r → ∃ j < i, x.lbl j = .setClock p r
  | 0, h => by
    have := x.init.2.1 p
    rw [this] at h
    cases h
  | i + 1, h => by
    by_cases hset : ∃ t, x.lbl i = .setClock p t
    · obtain ⟨t, ht⟩ := hset
      have hstep := x.step i
      rw [ht] at hstep
      have hc : x.cfg (i + 1) = Framework.RealStsMulticastMultisetLog.setClock p t (x.cfg i) :=
          hstep.2
      rw [hc] at h
      have : some t = some r := by simpa [Framework.RealStsMulticastMultisetLog.setClock] using h
      cases this
      exact ⟨i, Nat.lt_succ_self i, ht⟩
    · by_cases hcor : x.lbl i = .corrupt p
      · have hstep := x.step i
        rw [hcor] at hstep
        have hc : x.cfg (i + 1) = { (x.cfg i).setNode p none with
            adv := insert p (x.cfg i).adv
            clock := fun q => if p = q then none else (x.cfg i).clock q } := hstep.2
        rw [hc] at h
        simp at h
      · have same : (x.cfg (i + 1)).clock p = (x.cfg i).clock p :=
          x.clock_succ (fun t ht => hset ⟨t, ht⟩) hcor
        rw [same] at h
        obtain ⟨j, hj, hl⟩ := exists_setClock_of_clock x p r i h
        exact ⟨j, Nat.lt_succ_of_lt hj, hl⟩

/-- The map's condition on ticks follows from two conditions of the framework.

Every clock change to `t` is at the real time `t`, and no tick is taken later than its reading. -/
theorem tickAtLatest_of_clockAtTime
    (x : Framework.RealStsMulticastMultisetLog.Exec (P.toRsts start))
    (hclock : Framework.RealStsMulticastMultisetLog.ClockAtTime x.toObservedRun)
    (hacts : Framework.RealStsMulticastMultisetLog.ActsWithinSkew 0 x.toObservedRun) :
    ∀ i p r, x.lbl i = .tick p → (x.cfg i).clock p = some r → r = timeOf x.lbl i := by
  intro i p r htick hr
  refine le_antisymm ?_ ?_
  · obtain ⟨j, hj, hl⟩ := exists_setClock_of_clock x p r i hr
    exact le_timeOf x.lbl hj hl
  · refine timeOf_le x.lbl r i fun j hj q t hl => ?_
    have h1 : (t : ℝ) - 0 ≤ x.stamp (j + 1) := (hclock j q t hl).1
    have h2 : x.stamp (i + 1) ≤ (r : ℝ) + 0 := hacts i p r (.inl htick) hr
    have h3 : x.stamp (j + 1) ≤ x.stamp (i + 1) := x.stamp_mono (Nat.succ_le_succ (Nat.le_of_lt hj))
    have : (t : ℝ) ≤ (r : ℝ) := by linarith
    exact_mod_cast this

/-! ### The clocks of validators, directly on the framework's runs

A validator acts at the reading of its own clock, and its readings only grow.

Two validators' readings are compared through the real time of their steps.
-/

/-- Between two consecutive steps at which a validator's state is known, it is kept or moved.

The move is at the reading of the validator's own clock before the step.

It reads the validator's own record of its view before the step. -/
theorem state_eq_or_moves_at_clock (x : Framework.RealStsMulticastMultisetLog.Exec (P.toRsts start))
    {i : ℕ} {q : ν} {l l' : Framework.RealStsMulticastMultisetLog.Local ν μ (RstsState σ μ)}
    (before : (x.cfg i).nodes q = some l) (after : (x.cfg (i + 1)).nodes q = some l') :
    l'.st.state = l.st.state ∨
      ∃ t, (x.cfg i).clock q = some t ∧ P.Moves q t l.st.view l.st.state l'.st.state := by
  rcases step_local (x.step i) after with h | ⟨na, l₀, t, res, -, hl, hclock, hres, hst, -⟩ |
      ⟨na, k, l₀, t, res, -, hl, -, -, hst, -⟩ | ⟨keep, t, -, -, hl, -⟩ |
      ⟨keep, l₀, t, -, -, hl, hst, -⟩
  · rw [before] at h
    cases h
    exact .inl rfl
  · rw [before] at hl
    cases hl
    rw [hst]
    cases e : na.event with
    | tick =>
      rw [e] at hres
      rcases hres with rfl | ⟨s', moved, rfl⟩ | ⟨m, -, rfl⟩
      · exact .inl rfl
      · exact .inr ⟨t, hclock, moved⟩
      · exact .inl rfl
    | recv m =>
      rw [e] at hres
      subst hres
      exact .inl rfl
    | custom ev => exact ev.elim
  · rw [before] at hl
    cases hl
    rw [hst]
    exact .inl rfl
  · rw [before] at hl
    cases hl
  · rw [before] at hl
    cases hl
    rw [hst]
    cases keep
    · exact .inl (by rw [disk_eq_st_of_nodes x i q l before]; rfl)
    · exact .inl rfl

/-- A validator whose state is known has a clock. -/
theorem clock_of_known (x : Framework.RealStsMulticastMultisetLog.Exec (P.toRsts start)) {i : ℕ}
    {q : ν} (known : (x.cfg i).nodes q ≠ none) : ∃ t, (x.cfg i).clock q = some t := by
  have := x.clock_ne_none_of_getElem_ne_none (i := i) (v := q)
    (by rwa [getElem_config_eq_nodes])
  exact Option.ne_none_iff_exists'.mp this

/-- The readings of a validator's clock only grow along a run. -/
theorem own_clock_mono (x : Framework.RealStsMulticastMultisetLog.Exec (P.toRsts start))
    {i j : ℕ} {q : ν} {t t' : ℕ}
    (hi : (x.cfg i).clock q = some t) (hj : (x.cfg j).clock q = some t') (le : i ≤ j) :
    t ≤ t' :=
  x.clock_le_of_le hi hj le

/-- Two ticks, the second no earlier in the run, have readings ordered within two skews.

The first skew bounds how far a clock change lies from the real time of its step.

The second bounds how late after its reading a validator acts. -/
theorem tick_readings_within_skew (x : Framework.RealStsMulticastMultisetLog.Exec (P.toRsts start))
    {Δa Δb : ℝ}
    (hclock : Framework.RealStsMulticastMultisetLog.ClockWithinSkew Δa Δb x.toObservedRun)
    (hacts : Framework.RealStsMulticastMultisetLog.ActsWithinSkew Δb x.toObservedRun)
    {i j : ℕ} {p q : ν} {r r' : ℕ} (le : i ≤ j)
    (hp : (x.cfg i).clock p = some r) (_tp : x.lbl i = .tick p)
    (hq : (x.cfg j).clock q = some r') (tq : x.lbl j = .tick q) :
    (r : ℝ) ≤ r' + Δa + Δb := by
  obtain ⟨s, hs, hl⟩ := exists_setClock_of_clock x p r i hp
  have h1 : (r : ℝ) - Δa ≤ x.stamp (s + 1) := (hclock s p r hl).1
  have h2 : x.stamp (j + 1) ≤ (r' : ℝ) + Δb := hacts j q r' (.inl tq) hq
  have h3 : x.stamp (s + 1) ≤ x.stamp (j + 1) :=
    x.stamp_mono (Nat.succ_le_succ ((Nat.le_of_lt hs).trans le))
  linarith

/-- With one shared clock, two ticks have readings ordered as the run orders the ticks.

The clocks are set at the real time of their reading, and every tick is taken at its reading. -/
theorem tick_readings_mono_of_clockAtTime
    (x : Framework.RealStsMulticastMultisetLog.Exec (P.toRsts start))
    (hclock : Framework.RealStsMulticastMultisetLog.ClockAtTime x.toObservedRun)
    (hacts : Framework.RealStsMulticastMultisetLog.ActsWithinSkew 0 x.toObservedRun)
    {i j : ℕ} {p q : ν} {r r' : ℕ} (le : i ≤ j)
    (hp : (x.cfg i).clock p = some r) (tp : x.lbl i = .tick p)
    (hq : (x.cfg j).clock q = some r') (tq : x.lbl j = .tick q) : r ≤ r' := by
  have := tick_readings_within_skew x hclock hacts le hp tp hq tq
  exact_mod_cast (by linarith : (r : ℝ) ≤ r')

/-- With one shared clock, a tick at the reading `t` is taken at the real time `t`.

The configuration that the tick leaves was entered no later than `t`. -/
theorem tick_at_real_time (x : Framework.RealStsMulticastMultisetLog.Exec (P.toRsts start))
    (hclock : Framework.RealStsMulticastMultisetLog.ClockAtTime x.toObservedRun)
    (hacts : Framework.RealStsMulticastMultisetLog.ActsWithinSkew 0 x.toObservedRun)
    {i : ℕ} {p : ν} {t : ℕ} (hp : (x.cfg i).clock p = some t) (tp : x.lbl i = .tick p) :
    x.stamp (i + 1) = t ∧ x.stamp i ≤ t := by
  obtain ⟨s, hs, hl⟩ := exists_setClock_of_clock x p t i hp
  have h1 : (t : ℝ) - 0 ≤ x.stamp (s + 1) := (hclock s p t hl).1
  have h2 : x.stamp (i + 1) ≤ (t : ℝ) + 0 := hacts i p t (.inl tp) hp
  have h3 : x.stamp (s + 1) ≤ x.stamp (i + 1) :=
    x.stamp_mono (Nat.succ_le_succ (Nat.le_of_lt hs))
  have h4 : x.stamp i ≤ x.stamp (i + 1) := x.stamp_mono (Nat.le_succ i)
  constructor <;> linarith

/-- An envelope that a tick of `v` puts on the wire carries a message that the protocol allows.

The validator is its sender.

The protocol allows the message at `v`'s clock reading before the step.

It reads `v`'s state and its own record of its view before the step. -/
theorem sends_at_clock (x : Framework.RealStsMulticastMultisetLog.Exec (P.toRsts start))
    {n : ℕ} {v : ν} (tick : x.lbl n = .tick v) {t : ℕ}
    {l : Framework.RealStsMulticastMultisetLog.Local ν μ (RstsState σ μ)}
    (clock : (x.cfg n).clock v = some t) (known : (x.cfg n).nodes v = some l)
    {e : Framework.RealStsMulticastMultisetLog.Envelope ν μ}
    (sent : e ∈ (x.cfg (n + 1)).sent - (x.cfg n).sent) :
    e.sender = v ∧ P.Sends v t l.st.view l.st.state e.msg := by
  have hstep := x.step n
  rw [tick] at hstep
  obtain ⟨-, l₀, t₀, res, hl, ht, hres, hc⟩ := hstep
  have hl : (x.cfg n).nodes v = some l₀ := hl
  rw [known] at hl
  cases hl
  have ht : (x.cfg n).clock v = some t₀ := ht
  rw [clock] at ht
  cases ht
  have hc : x.cfg (n + 1) =
      Framework.RealStsMulticastMultisetLog.applyNodeStepResult (P.toRsts start) v res (x.cfg n) :=
    hc
  rw [hc] at sent
  rcases hres with rfl | ⟨s', -, rfl⟩ | ⟨m, hm, rfl⟩
  · rw [applyNodeStepResult_nil _ _ _ _ l known] at sent
    simp at sent
  · rw [applyNodeStepResult_nil _ _ _ _ l known] at sent
    simp at sent
  · rw [applyNodeStepResult_send _ _ _ _ _ l known] at sent
    have sent : e ∈ (⟨m, .all⟩ : Framework.RealStsMulticastMultisetLog.Addressed ν μ).sign v ::ₘ
        (x.cfg n).sent - (x.cfg n).sent := sent
    rw [← Multiset.singleton_add, Multiset.add_sub_cancel_right, Multiset.mem_singleton] at sent
    subst sent
    exact ⟨rfl, hm⟩

/-- The same for a tick of `v` that a crash interrupts after some of its effects.

An envelope that it puts on the wire carries a message that the protocol allows.

The protocol allows it at `v`'s clock reading, state and record of its view before the step. -/
theorem sends_at_clock_of_crashDuring
    (x : Framework.RealStsMulticastMultisetLog.Exec (P.toRsts start))
    {n k : ℕ} {v : ν} (crash : x.lbl n = .crashDuring v .tick k) {t : ℕ}
    {l : Framework.RealStsMulticastMultisetLog.Local ν μ (RstsState σ μ)}
    (clock : (x.cfg n).clock v = some t) (known : (x.cfg n).nodes v = some l)
    {e : Framework.RealStsMulticastMultisetLog.Envelope ν μ}
    (sent : e ∈ (x.cfg (n + 1)).sent - (x.cfg n).sent) :
    e.sender = v ∧ P.Sends v t l.st.view l.st.state e.msg := by
  have hstep := x.step n
  rw [crash] at hstep
  obtain ⟨-, l₀, t₀, res, hl, ht, hres, hc⟩ := hstep
  have hl : (x.cfg n).nodes v = some l₀ := hl
  rw [known] at hl
  cases hl
  have ht : (x.cfg n).clock v = some t₀ := ht
  rw [clock] at ht
  cases ht
  have hc : x.cfg (n + 1) =
      Framework.RealStsMulticastMultisetLog.applyCrashDuring v res k (x.cfg n) := hc
  rw [hc] at sent
  rcases hres with rfl | ⟨s', -, rfl⟩ | ⟨m, hm, rfl⟩
  · simp [Framework.RealStsMulticastMultisetLog.applyCrashDuring,
      Framework.RealStsMulticastMultisetLog.applyEffects] at sent
  · simp [Framework.RealStsMulticastMultisetLog.applyCrashDuring,
      Framework.RealStsMulticastMultisetLog.applyEffects] at sent
  · cases k with
    | zero =>
      simp [Framework.RealStsMulticastMultisetLog.applyCrashDuring,
        Framework.RealStsMulticastMultisetLog.applyEffects] at sent
    | succ k =>
      have sent : e ∈ (⟨m, .all⟩ : Framework.RealStsMulticastMultisetLog.Addressed ν μ).sign v ::ₘ
          (x.cfg n).sent - (x.cfg n).sent := by
        simpa [Framework.RealStsMulticastMultisetLog.applyCrashDuring,
          Framework.RealStsMulticastMultisetLog.applyEffects,
          Framework.RealStsMulticastMultisetLog.applyEffect] using sent
      rw [← Multiset.singleton_add, Multiset.add_sub_cancel_right, Multiset.mem_singleton] at sent
      subst sent
      exact ⟨rfl, hm⟩

/-- Between two consecutive steps at which a validator's state is known, it is kept or moved.

A move is a tick of the validator, at the reading of its own clock before the step.

It reads the validator's own record of its view before the step. -/
theorem state_eq_or_ticks_at_clock
    (x : Framework.RealStsMulticastMultisetLog.Exec (P.toRsts start))
    {i : ℕ} {q : ν} {l l' : Framework.RealStsMulticastMultisetLog.Local ν μ (RstsState σ μ)}
    (before : (x.cfg i).nodes q = some l) (after : (x.cfg (i + 1)).nodes q = some l') :
    l'.st.state = l.st.state ∨ x.lbl i = .tick q ∧
      ∃ t, (x.cfg i).clock q = some t ∧ P.Moves q t l.st.view l.st.state l'.st.state := by
  rcases step_local (x.step i) after with h | ⟨na, l₀, t, res, hlbl, hl, hclock, hres, hst, -⟩ |
      ⟨na, k, l₀, t, res, -, hl, -, -, hst, -⟩ | ⟨keep, t, -, -, hl, -⟩ |
      ⟨keep, l₀, t, -, -, hl, hst, -⟩
  · rw [before] at h
    cases h
    exact .inl rfl
  · rw [before] at hl
    cases hl
    rw [hst]
    rcases hlbl with ⟨tick, rfl⟩ | ⟨e, -, rfl⟩ | ⟨ev, -, rfl⟩
    · rcases hres with rfl | ⟨s', moved, rfl⟩ | ⟨m, -, rfl⟩
      · exact .inl rfl
      · exact .inr ⟨tick, t, hclock, moved⟩
      · exact .inl rfl
    · have hres : res = ⟨⟨l.st.state, insert e.toSignedMsg.msg l.st.view⟩, []⟩ := hres
      subst hres
      exact .inl rfl
    · exact ev.elim
  · rw [before] at hl
    cases hl
    rw [hst]
    exact .inl rfl
  · rw [before] at hl
    cases hl
  · rw [before] at hl
    cases hl
    rw [hst]
    cases keep
    · exact .inl (by rw [disk_eq_st_of_nodes x i q l before]; rfl)
    · exact .inl rfl

/-- A known validator's state is its start state, or a move at an earlier step produced it.

That move is a tick of the validator, at the reading of its own clock then.

It reads the validator's state and its own record of its view then. -/
theorem start_or_ticks_at_clock (x : Framework.RealStsMulticastMultisetLog.Exec (P.toRsts start))
    {n : ℕ} {q : ν} {l : Framework.RealStsMulticastMultisetLog.Local ν μ (RstsState σ μ)}
    (isKnown : (x.cfg n).nodes q = some l) :
    l.st.state = start q ∨ ∃ i < n, ∃ t lᵢ, x.lbl i = .tick q ∧ (x.cfg i).nodes q = some lᵢ ∧
      (x.cfg i).clock q = some t ∧ P.Moves q t lᵢ.st.view lᵢ.st.state l.st.state := by
  obtain ⟨m, hm, l₀, h₀, first⟩ := exists_start_of_nodes x n q l isKnown
  -- From the step with the start state on, each state is the start state or a tick's move.
  have key : ∀ j, m ≤ j → j ≤ n → ∀ lj, (x.cfg j).nodes q = some lj →
      lj.st.state = start q ∨ ∃ i < j, ∃ t lᵢ, x.lbl i = .tick q ∧ (x.cfg i).nodes q = some lᵢ ∧
        (x.cfg i).clock q = some t ∧ P.Moves q t lᵢ.st.view lᵢ.st.state lj.st.state := by
    intro j hmj
    induction j, hmj using Nat.le_induction with
    | base =>
      intro _ lj hlj
      rw [h₀] at hlj
      cases hlj
      exact .inl first
    | succ j hmj ih =>
      intro hjn lj hlj
      obtain ⟨lk, hlk⟩ := Option.ne_none_iff_exists'.mp
        (nodes_ne_none_between x (q := q) hmj (Nat.le_of_succ_le hjn) (by simp [h₀])
          (by simp [isKnown]))
      rcases state_eq_or_ticks_at_clock x hlk hlj with same | ⟨tick, t, hclock, moved⟩
      · rw [same]
        rcases ih (Nat.le_of_succ_le hjn) lk hlk with h | ⟨i, hi, rest⟩
        · exact .inl h
        · exact .inr ⟨i, Nat.lt_succ_of_lt hi, rest⟩
      · exact .inr ⟨j, Nat.lt_succ_self j, t, lk, tick, hlk, hclock, moved⟩
  exact key n hm le_rfl l isKnown

/-- A known validator's state is its start state with no earlier tick, or what its last tick left.

That tick is the validator's last before the step, and its clock is the same before and after it.

Its record of its view right after that tick is within its record at the step. -/
theorem start_or_last_tick (x : Framework.RealStsMulticastMultisetLog.Exec (P.toRsts start))
    {i : ℕ} {q : ν} {l : Framework.RealStsMulticastMultisetLog.Local ν μ (RstsState σ μ)}
    (isKnown : (x.cfg i).nodes q = some l) :
    (l.st.state = start q ∧ ∀ j < i, x.lbl j ≠ .tick q) ∨
      ∃ m < i, x.lbl m = .tick q ∧ (∀ j, m < j → j < i → x.lbl j ≠ .tick q) ∧
        ∃ l', (x.cfg (m + 1)).nodes q = some l' ∧ l'.st.state = l.st.state ∧
          l'.st.view ⊆ l.st.view ∧ (x.cfg (m + 1)).clock q = (x.cfg m).clock q := by
  classical
  by_cases ticked : ∃ j < i, x.lbl j = .tick q
  · -- The greatest step before `i` that is a tick of the validator.
    obtain ⟨j₀, hj₀, tick₀⟩ := ticked
    have spec := Nat.findGreatest_spec (P := fun j => j < i ∧ x.lbl j = .tick q)
      (Nat.le_of_lt hj₀) ⟨hj₀, tick₀⟩
    have greatest : ∀ j, j < i → x.lbl j = .tick q →
        j ≤ Nat.findGreatest (fun j => j < i ∧ x.lbl j = .tick q) i :=
      fun j ji tj => Nat.le_findGreatest (Nat.le_of_lt ji) ⟨ji, tj⟩
    generalize Nat.findGreatest (fun j => j < i ∧ x.lbl j = .tick q) i = m at spec greatest
    obtain ⟨mi, tick⟩ := spec
    have last : ∀ j, m < j → j < i → x.lbl j ≠ .tick q :=
      fun j mj ji tj => absurd (greatest j ji tj) (Nat.not_le_of_lt mj)
    -- A tick is taken by a known validator, so it is known at every step from the tick to `i`.
    have hstep := x.step m
    rw [tick] at hstep
    obtain ⟨-, -, lm, -, hlm, -⟩ := hstep.up_honest (v := q) (.inl rfl)
    have knownM : (x.cfg m).nodes q ≠ none := by rw [← getElem_config_eq_nodes, hlm]; simp
    have knownI : (x.cfg i).nodes q ≠ none := by simp [isKnown]
    obtain ⟨l', hl'⟩ := Option.ne_none_iff_exists'.mp
      (nodes_ne_none_between x (Nat.le_succ m) mi knownM knownI)
    -- With no tick of the validator after the tick and before `i`, every step keeps its state.
    have kept : ∀ j, m + 1 ≤ j → j ≤ i → ∀ lj, (x.cfg j).nodes q = some lj →
        lj.st.state = l'.st.state := by
      intro j hj
      induction j, hj using Nat.le_induction with
      | base =>
        intro _ lj hlj
        rw [hl'] at hlj
        cases hlj
        rfl
      | succ j hj ih =>
        intro hji lj hlj
        obtain ⟨lk, hlk⟩ := Option.ne_none_iff_exists'.mp
          (nodes_ne_none_between x hj (Nat.le_of_succ_le hji) (by simp [hl']) knownI)
        rcases state_eq_or_ticks_at_clock x hlk hlj with same | ⟨tj, -⟩
        · rw [same]
          exact ih (Nat.le_of_succ_le hji) lk hlk
        · exact absurd tj (last j (by omega) (by omega))
    refine .inr ⟨m, mi, tick, last, l', hl', (kept i mi le_rfl l isKnown).symm,
      view_mono_of_nodes x mi hl' isKnown, ?_⟩
    -- A tick leaves the clock of its validator as it was.
    exact (x.step_at m).clock_eq (by rw [tick]; intro _; simp) (by rw [tick]; simp)
  · refine .inl ⟨?_, fun j ji tj => ticked ⟨j, ji, tj⟩⟩
    rcases start_or_ticks_at_clock x isKnown with same | ⟨j, ji, -, -, tj, -⟩
    · exact same
    · exact absurd ⟨j, ji, tj⟩ ticked

/-- The validator `q` comes online at step `n` of the run, its clock reading `t` there.

Its state is unknown before the step and known after it. -/
def ComesOnlineAt (x : Framework.RealStsMulticastMultisetLog.Exec (P.toRsts start)) (q : ν)
    (n t : ℕ) : Prop :=
  (x.cfg n).nodes q = none ∧ (x.cfg (n + 1)).nodes q ≠ none ∧ (x.cfg n).clock q = some t

/-- A validator comes online by a restart, which leaves its clock as it was.

After the step it holds its start state, and its record of its view is empty. -/
theorem comesOnlineAt_spec {x : Framework.RealStsMulticastMultisetLog.Exec (P.toRsts start)}
    {q : ν} {n t : ℕ} (online : ComesOnlineAt x q n t) :
    (∃ keep, x.lbl n = .restart q keep) ∧ (x.cfg (n + 1)).clock q = some t ∧
      (x.cfg (n + 1)).nodes q = some ⟨⟨start q, ∅⟩, ⟨start q, ∅⟩⟩ := by
  obtain ⟨before, after, clock⟩ := online
  obtain ⟨l', hl'⟩ := Option.ne_none_iff_exists'.mp after
  rcases step_local (x.step n) hl' with h | ⟨-, l, -, -, -, hl, -⟩ |
      ⟨-, -, l, -, -, -, hl, -⟩ | ⟨keep, t', hlbl, ht', -, rfl⟩ | ⟨-, l, -, -, -, hl, -⟩
  · rw [before] at h
    cases h
  · rw [before] at hl
    cases hl
  · rw [before] at hl
    cases hl
  · rw [clock] at ht'
    cases ht'
    refine ⟨⟨keep, hlbl⟩, ?_, hl'⟩
    have hstep := x.step n
    rw [hlbl] at hstep
    obtain ⟨-, t'', ht'', hc⟩ := hstep
    rw [hc]
    exact clock
  · rw [before] at hl
    cases hl

/-- A validator whose state is known at a step came online at an earlier step. -/
theorem exists_comesOnlineAt_of_nodes
    (x : Framework.RealStsMulticastMultisetLog.Exec (P.toRsts start)) :
    ∀ n q, (x.cfg n).nodes q ≠ none → ∃ m < n, ∃ t, ComesOnlineAt x q m t
  | 0 => by
    intro q hq
    have := x.init.1 q
    rw [getElem_config_eq_nodes] at this
    exact absurd this hq
  | n + 1 => by
    intro q hq
    by_cases h : (x.cfg n).nodes q = none
    · obtain ⟨l', hl'⟩ := Option.ne_none_iff_exists'.mp hq
      rcases step_local (x.step n) hl' with h' | ⟨-, l, -, -, -, hl, -⟩ |
          ⟨-, -, l, -, -, -, hl, -⟩ | ⟨keep, t', -, ht', -, -⟩ | ⟨-, l, -, -, -, hl, -⟩
      · rw [h] at h'
        cases h'
      · rw [h] at hl
        cases hl
      · rw [h] at hl
        cases hl
      · exact ⟨n, Nat.lt_succ_self n, t', h, hq, ht'⟩
      · rw [h] at hl
        cases hl
    · obtain ⟨m, hm, rest⟩ := exists_comesOnlineAt_of_nodes x n q h
      exact ⟨m, Nat.lt_succ_of_lt hm, rest⟩

/-- A validator comes online at most once, so at one step and at one reading of its clock.

Its state stays known until it is corrupted, and a corrupted validator stays unknown. -/
theorem comesOnlineAt_unique {x : Framework.RealStsMulticastMultisetLog.Exec (P.toRsts start)}
    {q : ν} {m m' t t' : ℕ} (online : ComesOnlineAt x q m t) (online' : ComesOnlineAt x q m' t') :
    m = m' ∧ t = t' := by
  have once {m m' t t'} (online : ComesOnlineAt x q m t) (online' : ComesOnlineAt x q m' t') :
      ¬ m < m' := by
    intro lt
    exact nodes_ne_none_between x (q := q) lt (Nat.le_succ m') online.2.1 online'.2.1 online'.1
  have same : m = m' := by
    rcases Nat.lt_trichotomy m m' with lt | eq | gt
    · exact absurd lt (once online online')
    · exact eq
    · exact absurd gt (once online' online)
  subst same
  have := online.2.2.symm.trans online'.2.2
  exact ⟨rfl, Option.some.inj this⟩

/-- Every later reading of a validator's clock is at least its reading where it came online. -/
theorem le_clock_of_comesOnlineAt
    {x : Framework.RealStsMulticastMultisetLog.Exec (P.toRsts start)} {q : ν} {m t : ℕ}
    (online : ComesOnlineAt x q m t) {i t' : ℕ} (le : m ≤ i) (clock : (x.cfg i).clock q = some t') :
    t ≤ t' :=
  x.clock_le_of_le online.2.2 clock le

/-! ### Delivery, directly on the framework's runs

A delivery to an honest validator is read in its own record of its view.

The readings of acting and of clocks that it needs are read under one shared clock.
-/

open Framework.RealStsMulticastMultisetLog in
/-- With no crash during a reaction, a validator acts at a step exactly when it ticks there.

The node has no protocol events, and no reaction is cut short. -/
theorem actingStep_iff_tickStep (x : Exec (P.toRsts start))
    (noCut : NoCrashDuring x.toObservedRun) (k : ℕ) (p : ν) :
    ActingStep x.toObservedRun k p ↔ TickStep x.toObservedRun k p := by
  unfold ActingStep TickStep
  constructor
  · rintro (h | ⟨ev, _⟩ | ⟨n, h⟩ | ⟨ev, _, _⟩)
    · exact h
    · exact ev.elim
    · exact absurd h (noCut k p _ n)
    · exact ev.elim
  · intro h
    exact .inl h

open Framework.RealStsMulticastMultisetLog in
/-- With one shared clock, a clock reading is at most the real time of the configuration.

The clock was set at the real time of its reading, and real time only grows along a run. -/
theorem clock_le_stamp (x : Exec (P.toRsts start)) (hclock : ClockAtTime x.toObservedRun)
    {i : ℕ} {p : ν} {t : ℕ} (hp : (x.cfg i).clock p = some t) : (t : ℝ) ≤ x.stamp i := by
  obtain ⟨s, hs, hl⟩ := exists_setClock_of_clock x p t i hp
  have h1 : (t : ℝ) - 0 ≤ x.stamp (s + 1) := (hclock s p t hl).1
  have h3 : x.stamp (s + 1) ≤ x.stamp i := x.stamp_mono hs
  linarith

open Framework.RealStsMulticastMultisetLog in
/-- A delivery to a validator that is not corrupted puts the message in its own record of its view.

The record is read after the step. -/
theorem mem_record_of_deliver (x : Exec (P.toRsts start)) {j : ℕ} {u : ν} {e : Envelope ν μ}
    (hd : x.lbl j = .deliver u e) (honest : u ∉ (x.cfg j).adv)
    {l' : Local ν μ (RstsState σ μ)} (after : (x.cfg (j + 1)).nodes u = some l') :
    e.msg ∈ l'.st.view := by
  have hstep := x.step j
  rw [hd] at hstep
  rcases hstep.2 with ⟨hadv, -⟩ | ⟨-, l, t, res, hl, -, hres, hc⟩
  · exact absurd hadv honest
  · change (P.toRsts start).step u t l.st (.recv e.toSignedMsg) res at hres
    change res = ⟨⟨l.st.state, insert e.toSignedMsg.msg l.st.view⟩, []⟩ at hres
    rw [← getElem_config_eq_nodes, hc, applyNodeStepResult_getElem_self_of_some _ _ _ _ hl]
      at after
    cases after
    subst hres
    exact Set.mem_insert _ _

open Framework.RealStsMulticastMultisetLog in
/-- With a positive delay, an envelope due by the real time of a step was sent before that step.

The deadline counts the delay from the real time of the sending, or from `GST` if that is later. -/
theorem lt_of_dueBy (x : Exec (P.toRsts start)) {GST Δ : ℕ} (pos : 0 < Δ) {i k : ℕ}
    {e : Envelope ν μ}
    (due : DueBy (syncDeadline (GST : ℝ) (fun _ => (Δ : ℝ))) x.toObservedRun i e
      (x.stamp (k + 1))) : i < k := by
  by_contra! later
  have mono : x.stamp (k + 1) ≤ x.stamp (i + 1) := x.stamp_mono (Nat.succ_le_succ later)
  have dl := due.2
  unfold syncDeadline at dl
  have hΔ : (0 : ℝ) < Δ := by exact_mod_cast pos
  have : x.stamp (i + 1) ≤ max (x.stamp (i + 1)) (GST : ℝ) := le_max_left _ _
  change max (x.stamp (i + 1)) (GST : ℝ) + Δ ≤ x.stamp (k + 1) at dl
  linarith

open Framework.RealStsMulticastMultisetLog in
/-- A delivery before a step puts the message in the receiver's record of its view at that step.

The receiver's state must be known at that step, so it is not corrupted at the delivery. -/
theorem mem_record_of_deliver_before (x : Exec (P.toRsts start)) {j k : ℕ} {u : ν}
    {e : Envelope ν μ} (hd : x.lbl j = .deliver u e) (jk : j < k)
    {l : Local ν μ (RstsState σ μ)} (known : (x.cfg k).nodes u = some l) :
    e.msg ∈ l.st.view := by
  have honest : u ∉ (x.cfg j).adv := fun hadv => by
    have unknown := x.getElem_eq_none_of_mem_adv k u (x.adv_mono (Nat.le_of_lt jk) hadv)
    change (x.cfg k).nodes u = none at unknown
    rw [known] at unknown
    cases unknown
  have hstep := x.step j
  rw [hd] at hstep
  obtain ⟨-, lj, -, hlj, -⟩ := hstep.deliver_up_of_not_mem_adv honest
  have afterKnown : (x.cfg (j + 1)).nodes u ≠ none :=
    nodes_ne_none_between x (Nat.le_succ j) jk (by rw [← getElem_config_eq_nodes, hlj]; simp)
      (by simp [known])
  obtain ⟨l', hl'⟩ := Option.ne_none_iff_exists'.mp afterKnown
  exact view_mono_of_nodes x jk hl' known (mem_record_of_deliver x hd honest hl')

open Framework.RealStsMulticastMultisetLog in
/-- **The delivery of an honest send.**

A validator sends a message to all at its tick, and a validator up since then ticks later.

The real time of the tick is at least the delay after the sending, or after `GST` if later.

Then the message is in the receiver's own record of its view, if its state is known there. -/
theorem mem_record_of_send (x : Exec (P.toRsts start)) {GST Δ : ℕ} (pos : 0 < Δ)
    (net : NetworkSynchrony TickStep (syncDeadline (GST : ℝ) (fun _ => (Δ : ℝ)))
      x.toObservedRun)
    {n k : ℕ} {v u : ν} {m : μ} (_tick : x.lbl n = .tick v)
    (onWire : (⟨m, .all⟩ : Addressed ν μ).sign v ∈ (x.cfg (n + 1)).sent - (x.cfg n).sent)
    (acts : x.lbl k = .tick u) (up : UpBetween x.toObservedRun n k u)
    (late : max (x.stamp (n + 1)) (GST : ℝ) + Δ ≤ x.stamp (k + 1))
    {l : Local ν μ (RstsState σ μ)} (known : (x.cfg k).nodes u = some l) :
    m ∈ l.st.view := by
  have due : DueBy (syncDeadline (GST : ℝ) (fun _ => (Δ : ℝ))) x.toObservedRun n
      ((⟨m, .all⟩ : Addressed ν μ).sign v) (x.stamp (k + 1)) := ⟨onWire, late⟩
  -- The delay is positive, so the sending is before the tick.
  have before : n < k := lt_of_dueBy x pos due
  obtain ⟨j, -, jk, delivered, -⟩ :=
    net k u acts n ((⟨m, .all⟩ : Addressed ν μ).sign v) before trivial up due
  exact mem_record_of_deliver_before x delivered jk known

open Framework.RealStsMulticastMultisetLog in
/-- With one shared clock, a bound read on two clocks bounds the real times of the two steps.

The sender is read at its tick, and a clock never reads more than the real time. -/
theorem deadline_le_of_clocks (x : Exec (P.toRsts start))
    (hclock : ClockAtTime x.toObservedRun) (hacts : ActsWithinSkew 0 x.toObservedRun)
    {n k : ℕ} {v u : ν} {tv tu GST Δ : ℕ}
    (hv : (x.cfg n).clock v = some tv) (tick : x.lbl n = .tick v)
    (hu : (x.cfg k).clock u = some tu) (late : max tv GST + Δ ≤ tu) :
    max (x.stamp (n + 1)) (GST : ℝ) + Δ ≤ x.stamp (k + 1) := by
  rw [(tick_at_real_time x hclock hacts hv tick).1]
  have hk : (tu : ℝ) ≤ x.stamp k := clock_le_stamp x hclock hu
  have hk' : x.stamp k ≤ x.stamp (k + 1) := x.stamp_mono (Nat.le_succ k)
  have cast : ((max tv GST + Δ : ℕ) : ℝ) ≤ tu := by exact_mod_cast late
  push_cast at cast
  linarith

/-- Every restart of a validator before a step is long enough before it.

The real time of the step is at least `ΔW` after the restart, or after `GST` if that is later.

Its coming online is one of its restarts. -/
def RestartsBefore (x : Framework.RealStsMulticastMultisetLog.Exec (P.toRsts start))
    (GST ΔW : ℕ) (k : ℕ) (u : ν) : Prop :=
  ∀ l keep, l < k → x.lbl l = .restart u keep →
    max (x.stamp (l + 1)) (GST : ℝ) + ΔW ≤ x.stamp (k + 1)

/-- The delivery to a validator at its ticks, and its delivery again after each of its restarts.

The delay counts from the real time of the sending, or from `GST` if that is later.

The delay after a restart is `ΔW`, counted in the same way from the real time of the restart. -/
abbrev Delivery (x : Framework.RealStsMulticastMultisetLog.Exec (P.toRsts start))
    (GST Δ ΔW : ℕ) : Prop :=
  Framework.RealStsMulticastMultisetLog.NetworkSynchrony
      Framework.RealStsMulticastMultisetLog.TickStep
      (Framework.RealStsMulticastMultisetLog.syncDeadline (GST : ℝ) (fun _ => (Δ : ℝ)))
      x.toObservedRun ∧
    Framework.RealStsMulticastMultisetLog.CatchUpAfterRestart
      Framework.RealStsMulticastMultisetLog.TickStep
      (Framework.RealStsMulticastMultisetLog.syncDeadline (GST : ℝ) (fun _ => (Δ : ℝ)))
      (Framework.RealStsMulticastMultisetLog.syncDeadline (GST : ℝ) (fun _ => (ΔW : ℝ)))
      x.toObservedRun

open Framework.RealStsMulticastMultisetLog in
/-- A validator that ticks at a step and is not restarted since an earlier step is up in between.

It is not crashed, since only a restart takes a validator out of the crashed set.

Its state is known, since only a restart brings a validator online. -/
theorem upBetween_of_no_restart (x : Exec (P.toRsts start)) {n k : ℕ} {u : ν} (le : n ≤ k)
    (acts : x.lbl k = .tick u)
    (noRestart : ∀ l keep, n ≤ l → l < k → x.lbl l ≠ .restart u keep) :
    UpBetween x.toObservedRun n k u := by
  have hstep := x.step k
  rw [acts] at hstep
  obtain ⟨-, upK, lk, -, hlk, -⟩ := hstep.up_honest (v := u) (.inl rfl)
  have knownK : (x.cfg k).nodes u ≠ none := by rw [← getElem_config_eq_nodes, hlk]; simp
  have knownN : (x.cfg n).nodes u ≠ none := by
    intro unknown
    obtain ⟨m, mk, t, online⟩ := exists_comesOnlineAt_of_nodes x k u knownK
    obtain ⟨⟨keep, restart⟩, -, -⟩ := comesOnlineAt_spec online
    by_cases nm : n ≤ m
    · exact noRestart m keep nm mk restart
    · exact nodes_ne_none_between x (Nat.succ_le_of_lt (Nat.lt_of_not_le nm)) le online.2.1
        knownK unknown
  intro s ns sk
  refine ⟨fun crashedS => upK ?_, nodes_ne_none_between x ns sk knownN knownK⟩
  have stays : ∀ s', s ≤ s' → s' ≤ k → u ∈ (x.cfg s').crashed := by
    intro s' hs'
    induction s', hs' using Nat.le_induction with
    | base => exact fun _ => crashedS
    | succ s' hss ih =>
      intro hs'k
      exact (x.step_at s').mem_crashed (ih (Nat.le_of_succ_le hs'k))
        (fun keep => noRestart s' keep (ns.trans hss) hs'k)
  exact stays k sk le_rfl

open Framework.RealStsMulticastMultisetLog in
/-- **The delivery of an honest send, under the delivery after restarts.**

A validator sends a message to all at its tick, and another validator ticks at a later step.

The tick is late enough after the sending, and after each restart of the receiver before it.

Then the message is in the receiver's own record of its view, if its state is known there. -/
theorem mem_record_of_send_of_delivery (x : Exec (P.toRsts start)) {GST Δ ΔW : ℕ}
    (pos : 0 < Δ) (delivery : Delivery x GST Δ ΔW)
    {n k : ℕ} {v u : ν} {m : μ} (tick : x.lbl n = .tick v)
    (onWire : (⟨m, .all⟩ : Addressed ν μ).sign v ∈ (x.cfg (n + 1)).sent - (x.cfg n).sent)
    (acts : x.lbl k = .tick u) (restarts : RestartsBefore x GST ΔW k u)
    (late : max (x.stamp (n + 1)) (GST : ℝ) + Δ ≤ x.stamp (k + 1))
    {l : Local ν μ (RstsState σ μ)} (known : (x.cfg k).nodes u = some l) :
    m ∈ l.st.view := by
  have due : DueBy (syncDeadline (GST : ℝ) (fun _ => (Δ : ℝ))) x.toObservedRun n
      ((⟨m, .all⟩ : Addressed ν μ).sign v) (x.stamp (k + 1)) := ⟨onWire, late⟩
  have before : n < k := lt_of_dueBy x pos due
  by_cases restarted : ∃ (r : ℕ) (keep : Bool), n < r ∧ r < k ∧ x.lbl r = .restart u keep
  · -- After a restart since the sending, the delivery again after a restart gives it.
    obtain ⟨j, jk, delivered, -⟩ := delivery.2 k u acts n ((⟨m, .all⟩ : Addressed ν μ).sign v)
      before trivial restarted due (fun r keep _ rk hr => restarts r keep rk hr)
    exact mem_record_of_deliver_before x delivered jk known
  · -- With no restart since the sending the receiver is up, and the delivery at its ticks gives it.
    have noRestart : ∀ r keep, n ≤ r → r < k → x.lbl r ≠ .restart u keep := by
      intro r keep nr rk hr
      rcases Nat.lt_or_eq_of_le nr with nr | rfl
      · exact restarted ⟨r, keep, nr, rk, hr⟩
      · rw [tick] at hr
        cases hr
    exact mem_record_of_send x pos delivery.1 tick onWire acts
      (upBetween_of_no_restart x (Nat.le_of_lt before) acts noRestart) late known

/-- Validators relay what they hold of the messages of a kind.

A validator whose state is known at a step, whose clock reads `t` there, holds such a message.

Then it sends it to all at one of its ticks at or after that step.

Its clock reads at most `t` plus `ΔR` at that tick. -/
def RelaysWithin (gossiped : μ → Prop) (ΔR : ℕ)
    (x : Framework.RealStsMulticastMultisetLog.Exec (P.toRsts start)) : Prop :=
  ∀ i v l t m, (x.cfg i).nodes v = some l → (x.cfg i).clock v = some t → m ∈ l.st.view →
    gossiped m → ∃ j r, i ≤ j ∧ x.lbl j = .tick v ∧ (x.cfg j).clock v = some r ∧ r ≤ t + ΔR ∧
      (⟨m, .all⟩ : Framework.RealStsMulticastMultisetLog.Addressed ν μ).sign v ∈
        (x.cfg (j + 1)).sent - (x.cfg j).sent

open Framework.RealStsMulticastMultisetLog in
/-- With one shared clock, a relay of a held message is sent in time for a later step.

The holder's step is late enough before it for the relay delay and the delay together.

Then the relay's step is late enough before it for the delay alone. -/
theorem relay_late (x : Exec (P.toRsts start)) (hclock : ClockAtTime x.toObservedRun)
    (hacts : ActsWithinSkew 0 x.toObservedRun) {gossiped : μ → Prop} {ΔR : ℕ}
    (relays : RelaysWithin gossiped ΔR x) {i : ℕ} {v : ν} {l : Local ν μ (RstsState σ μ)}
    {t : ℕ} {m : μ} (held : (x.cfg i).nodes v = some l) (clock : (x.cfg i).clock v = some t)
    (mem : m ∈ l.st.view) (kind : gossiped m) {GST Δ k : ℕ}
    (late : max (x.stamp (i + 1)) (GST : ℝ) + (ΔR + Δ) ≤ x.stamp (k + 1)) :
    ∃ j r, i ≤ j ∧ x.lbl j = .tick v ∧ (x.cfg j).clock v = some r ∧
      (⟨m, .all⟩ : Addressed ν μ).sign v ∈ (x.cfg (j + 1)).sent - (x.cfg j).sent ∧
      max (x.stamp (j + 1)) (GST : ℝ) + Δ ≤ x.stamp (k + 1) := by
  obtain ⟨j, r, ij, tick, hr, within, sent⟩ := relays i v l t m held clock mem kind
  refine ⟨j, r, ij, tick, hr, sent, ?_⟩
  have atTick : x.stamp (j + 1) = r := (tick_at_real_time x hclock hacts hr tick).1
  have heldTime : (t : ℝ) ≤ x.stamp i := clock_le_stamp x hclock clock
  have next : x.stamp i ≤ x.stamp (i + 1) := x.stamp_mono (Nat.le_succ i)
  have within' : (r : ℝ) ≤ t + ΔR := by exact_mod_cast within
  have relayTime : x.stamp (j + 1) ≤ x.stamp (i + 1) + ΔR := by linarith
  have maxes : max (x.stamp (j + 1)) (GST : ℝ) ≤ max (x.stamp (i + 1)) (GST : ℝ) + ΔR := by
    have hR : (0 : ℝ) ≤ ΔR := Nat.cast_nonneg ΔR
    exact max_le (by linarith [le_max_left (x.stamp (i + 1)) (GST : ℝ)])
      (by linarith [le_max_right (x.stamp (i + 1)) (GST : ℝ)])
  linarith

open Framework.RealStsMulticastMultisetLog in
/-- **The delivery of a relayed message.**

A validator holds a message of a relayed kind at a step, and another validator ticks later.

The tick is late enough after the holder's step, and after each restart of the receiver before it.

Then the message is in the receiver's own record of its view, if its state is known there. -/
theorem mem_record_of_gossip (x : Exec (P.toRsts start)) {GST Δ ΔW ΔR : ℕ} (pos : 0 < Δ)
    (delivery : Delivery x GST Δ ΔW) (hclock : ClockAtTime x.toObservedRun)
    (hacts : ActsWithinSkew 0 x.toObservedRun) {gossiped : μ → Prop}
    (relays : RelaysWithin gossiped ΔR x) {i : ℕ} {v : ν} {lv : Local ν μ (RstsState σ μ)}
    {t : ℕ} {m : μ} (held : (x.cfg i).nodes v = some lv) (clock : (x.cfg i).clock v = some t)
    (mem : m ∈ lv.st.view) (kind : gossiped m) {k : ℕ} {u : ν}
    (acts : x.lbl k = .tick u) (restarts : RestartsBefore x GST ΔW k u)
    (late : max (x.stamp (i + 1)) (GST : ℝ) + (ΔR + Δ) ≤ x.stamp (k + 1))
    {l : Local ν μ (RstsState σ μ)} (known : (x.cfg k).nodes u = some l) :
    m ∈ l.st.view := by
  -- The relay leaves the holder's step within the relay delay, so the delay alone is left for it.
  obtain ⟨j, -, -, tick, -, sent, late'⟩ :=
    relay_late x hclock hacts relays held clock mem kind late
  exact mem_record_of_send_of_delivery x pos delivery tick sent acts restarts late' known

end EthLib.Consensus.Models.Network
