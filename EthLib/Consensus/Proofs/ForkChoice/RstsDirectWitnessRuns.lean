module

public import EthLib.Consensus.Proofs.Models.Network.RstsMap
public import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# Proofs: three runs of the rsts framework where one validator comes online, ticks and sends

One validator comes online, then its clock moves on before it ticks. Every other is corrupted.

It moves, then sends one message. In the second run it also moves on its own message.

There the message is delivered to it, and it ticks later. In the third it first ticks earlier.

Each clock step is taken at its reading, so the runs meet the clock conditions of the end results.

The restart is a set time before each tick, so the delivery after restarts can be met.
-/

@[expose] public section

namespace EthLib.Consensus.Models.Network.Direct

open Framework.RealStsMulticastMultisetLog

section Generic

variable {ν μ σ κ : Type} [DecidableEq ν] [DecidableEq μ]

/-! ## A validator that comes online, ticks and sends -/

omit [DecidableEq μ] in
/-- A tick that does nothing, where the clock already reads `t`, leaves the configuration as it was.

So does the clock step to `t` there. -/
private theorem setClock_eq_tick {P : Protocol ν μ σ κ} {start : ν → σ}
    {c : Config ν μ (RstsState σ μ)} {p : ν} {t : ℕ} {s : σ} {view : Set μ}
    (clock : c.clock p = some t) (known : c.nodes p = some ⟨⟨s, view⟩, ⟨s, view⟩⟩) :
    setClock p t c = applyNodeStepResult (P.toRsts start) p ⟨⟨s, view⟩, []⟩ c := by
  obtain ⟨nodes, clocks, views, sent, adv, crashed⟩ := c
  simp only at clock known
  simp only [setClock, applyNodeStepResult, applyEffects, List.foldl, Config.setNode,
    getElem_config_eq_nodes, known, Option.map_some, Protocol.toRsts]
  congr 1
  · funext q
    split_ifs with same
    · subst same
      exact known
    · rfl
  · funext q
    split_ifs with same
    · subst same
      exact clock.symm
    · rfl

/-- The configurations of a run where `v` comes online at the reading `t₀`, then ticks at `d`.

It ticks once at `t₀`, doing nothing. Its clock then moves to `d`, unless it already reads `d`.

It moves to `s₁`, then sends `m`. Then its clock moves on by one at each step.

Every validator of `A` is corrupted from the start. -/
noncomputable def upCfg (P : Protocol ν μ σ κ) (start : ν → σ) (A : Finset ν) (v : ν)
    (t₀ d : ℕ) (s₁ : σ) (m : μ) : ℕ → Config ν μ (RstsState σ μ)
  | 0 => ⟨fun _ => none, fun _ => none, fun _ => ∅, 0, A, ∅⟩
  | 1 => setClock v t₀ (upCfg P start A v t₀ d s₁ m 0)
  | 2 =>
    let c := upCfg P start A v t₀ d s₁ m 1
    { c.setNode v (some (match c[v] with
        | some l => { l with st := (P.toRsts start).restart t₀ false l.disk }
        | none => (P.toRsts start).initialLocal v t₀))
      with crashed := c.crashed.erase v }
  | 3 => applyNodeStepResult (P.toRsts start) v ⟨⟨start v, ∅⟩, []⟩ (upCfg P start A v t₀ d s₁ m 2)
  | 4 => setClock v d (upCfg P start A v t₀ d s₁ m 3)
  | 5 => applyNodeStepResult (P.toRsts start) v ⟨⟨s₁, ∅⟩, []⟩ (upCfg P start A v t₀ d s₁ m 4)
  | 6 => applyNodeStepResult (P.toRsts start) v
      ⟨⟨s₁, insert m ∅⟩, [.send ⟨m, .all⟩]⟩ (upCfg P start A v t₀ d s₁ m 5)
  | k + 7 => setClock v (d + k + 1) (upCfg P start A v t₀ d s₁ m (k + 6))

/-- The steps of that run: the clock, the restart, a tick, the clock, the move, the send, the clock.

Where the clock already reads `d`, a tick that does nothing takes the place of the clock step to it.
-/
def upLbl (v : ν) (t₀ d : ℕ) : ℕ → Action ν μ Empty
  | 0 => .setClock v t₀
  | 1 => .restart v false
  | 2 => .tick v
  | 3 => if t₀ < d then .setClock v d else .tick v
  | 4 => .tick v
  | 5 => .tick v
  | k + 6 => .setClock v (d + k + 1)

/-- The real times of that run: each clock step at its reading, the restart and a tick at `t₀`.

The ticks after are at `d`. The real time of the step `i` is the stamp `i + 1`. -/
def upStamp (t₀ d : ℕ) : ℕ → ℝ
  | 0 => 0
  | 1 => t₀
  | 2 => t₀
  | 3 => t₀
  | i + 4 => ((d + (i - 2) : ℕ) : ℝ)

variable {P : Protocol ν μ σ κ} {start : ν → σ} {A : Finset ν} {v : ν} {t₀ d : ℕ} {s₁ : σ}
  {m : μ}

omit [DecidableEq μ] in
/-- Every configuration of the run, field by field. -/
theorem upCfg_fields (n : ℕ) :
    (upCfg P start A v t₀ d s₁ m n).adv = A ∧ (upCfg P start A v t₀ d s₁ m n).crashed = ∅ ∧
      (upCfg P start A v t₀ d s₁ m n).view = (fun _ => ∅) ∧
      (∀ q, v ≠ q → (upCfg P start A v t₀ d s₁ m n).nodes q = none ∧
        (upCfg P start A v t₀ d s₁ m n).clock q = none) ∧
      (upCfg P start A v t₀ d s₁ m n).sent =
        (if n ≤ 5 then 0 else (⟨m, .all⟩ : Addressed ν μ).sign v ::ₘ 0) ∧
      (upCfg P start A v t₀ d s₁ m n).clock v =
        (if n = 0 then none else if n ≤ 3 then some t₀ else some (d + (n - 6))) ∧
      (upCfg P start A v t₀ d s₁ m n).nodes v =
        (if n ≤ 1 then none else if n ≤ 4 then some ⟨⟨start v, ∅⟩, ⟨start v, ∅⟩⟩
          else if n = 5 then some ⟨⟨s₁, ∅⟩, ⟨s₁, ∅⟩⟩ else some ⟨⟨s₁, {m}⟩, ⟨s₁, {m}⟩⟩) := by
  induction n with
  | zero => simp [upCfg]
  | succ n ih =>
    obtain ⟨hadv, hcr, hview, hother, hsent, hclock, hnodes⟩ := ih
    match n, hadv, hcr, hview, hother, hsent, hclock, hnodes with
    | 0, hadv, hcr, hview, hother, hsent, hclock, hnodes =>
      refine ⟨hadv, hcr, hview, fun q hq => ⟨(hother q hq).1, ?_⟩, hsent, ?_, hnodes⟩
      · simp [upCfg, setClock, hq]
      · simp [upCfg, setClock]
    | 1, hadv, hcr, hview, hother, hsent, hclock, hnodes =>
      rw [upCfg]
      simp only [Config.setNode, getElem_config_eq_nodes, Protocol.toRsts,
        Framework.RealStsMulticastMultisetLog.Protocol.initialLocal]
      refine ⟨?_, ?_, ?_, fun q hq => ?_, ?_, ?_, ?_⟩ <;> simp_all
    | 3, hadv, hcr, hview, hother, hsent, hclock, hnodes =>
      rw [upCfg]
      refine ⟨hadv, hcr, hview, fun q hq => ⟨(hother q hq).1, ?_⟩, hsent, ?_, ?_⟩
      · simp [setClock, hq, (hother q hq).2]
      · simp [setClock]
      · simp [setClock, hnodes]
    | 2, hadv, hcr, hview, hother, hsent, hclock, hnodes
    | 4, hadv, hcr, hview, hother, hsent, hclock, hnodes
    | 5, hadv, hcr, hview, hother, hsent, hclock, hnodes =>
      rw [upCfg]
      simp only [applyNodeStepResult, applyEffects, applyEffect, Config.setNode,
        getElem_config_eq_nodes]
      refine ⟨?_, ?_, ?_, fun q hq => ?_, ?_, ?_, ?_⟩ <;> simp_all [Protocol.toRsts]
    | k + 6, hadv, hcr, hview, hother, hsent, hclock, hnodes =>
      rw [upCfg]
      simp only [setClock]
      simp_all
      omega

/-- Each step of the run is a step of the framework, when the clock does not go back at step 3. -/
theorem upCfg_step (hv : v ∉ A) (later : t₀ ≤ d) (moves : P.Moves v d ∅ (start v) s₁)
    (sends : P.Sends v d ∅ s₁ m) :
    ∀ i, Step (P.toRsts start) (upLbl v t₀ d i) (upCfg P start A v t₀ d s₁ m i)
      (upCfg P start A v t₀ d s₁ m (i + 1))
  | 0 => ⟨⟨hv, trivial⟩, rfl⟩
  | 1 => by
    obtain ⟨hadv, -, -, -, -, hclock, hnodes⟩ := upCfg_fields (P := P) (start := start) (A := A)
      (v := v) (t₀ := t₀) (d := d) (s₁ := s₁) (m := m) 1
    refine ⟨⟨by rw [hadv]; exact hv, .inr hnodes, by simp [hclock]⟩, t₀, by simpa using hclock,
      rfl⟩
  | 2 => by
    obtain ⟨hadv, hcr, -, -, -, hclock, hnodes⟩ := upCfg_fields (P := P) (start := start) (A := A)
      (v := v) (t₀ := t₀) (d := d) (s₁ := s₁) (m := m) 2
    simp only [Nat.reduceLeDiff, ↓reduceIte, OfNat.ofNat_ne_zero] at hclock hnodes
    exact ⟨⟨by rw [hadv]; exact hv, by simp [hcr], _, t₀, hnodes, hclock, trivial⟩,
      _, t₀, _, hnodes, hclock, .inl rfl, rfl⟩
  | 3 => by
    obtain ⟨hadv, hcr, -, -, -, hclock, hnodes⟩ := upCfg_fields (P := P) (start := start) (A := A)
      (v := v) (t₀ := t₀) (d := d) (s₁ := s₁) (m := m) 3
    simp only [Nat.reduceLeDiff, ↓reduceIte, OfNat.ofNat_ne_zero] at hclock hnodes
    show Step _ (if t₀ < d then .setClock v d else .tick v) _ _
    split_ifs with moved
    · exact ⟨⟨by rw [hadv]; exact hv, by simpa [hclock] using moved⟩, rfl⟩
    · obtain rfl : d = t₀ := by omega
      exact ⟨⟨by rw [hadv]; exact hv, by simp [hcr], _, d, hnodes, hclock, trivial⟩,
        _, d, _, hnodes, hclock, .inl rfl, setClock_eq_tick hclock hnodes⟩
  | 4 => by
    obtain ⟨hadv, hcr, -, -, -, hclock, hnodes⟩ := upCfg_fields (P := P) (start := start) (A := A)
      (v := v) (t₀ := t₀) (d := d) (s₁ := s₁) (m := m) 4
    simp only [Nat.reduceLeDiff, ↓reduceIte, OfNat.ofNat_ne_zero] at hclock hnodes
    refine ⟨⟨by rw [hadv]; exact hv, by simp [hcr], _, d, hnodes, by simpa using hclock, trivial⟩,
      _, d, _, hnodes, by simpa using hclock, .inr (.inl ⟨s₁, moves, rfl⟩), rfl⟩
  | 5 => by
    obtain ⟨hadv, hcr, -, -, -, hclock, hnodes⟩ := upCfg_fields (P := P) (start := start) (A := A)
      (v := v) (t₀ := t₀) (d := d) (s₁ := s₁) (m := m) 5
    simp only [Nat.reduceLeDiff, ↓reduceIte, OfNat.ofNat_ne_zero] at hclock hnodes
    refine ⟨⟨by rw [hadv]; exact hv, by simp [hcr], _, d, hnodes, by simpa using hclock, trivial⟩,
      _, d, _, hnodes, by simpa using hclock, .inr (.inr ⟨m, sends, rfl⟩), rfl⟩
  | k + 6 => by
    obtain ⟨hadv, -, -, -, -, hclock, -⟩ := upCfg_fields (P := P) (start := start) (A := A)
      (v := v) (t₀ := t₀) (d := d) (s₁ := s₁) (m := m) (k + 6)
    refine ⟨⟨by rw [hadv]; exact hv, ?_⟩, rfl⟩
    rw [hclock]
    simp only [Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero, and_false, ↓reduceIte]
    split_ifs
    · omega
    · show d + (k + 6 - 6) < d + k + 1
      omega

/-- The real times of the run never go back. -/
theorem upStamp_mono (later : t₀ ≤ d) : ∀ i, upStamp t₀ d i ≤ upStamp t₀ d (i + 1)
  | 0 => by simp [upStamp]
  | 1 | 2 => le_rfl
  | 3 => by
    simp only [upStamp]
    exact_mod_cast (by omega : t₀ ≤ d + (0 - 2))
  | i + 4 => by
    simp only [upStamp]
    exact_mod_cast (by omega : d + (i - 2) ≤ d + (i + 1 - 2))

variable (P start A v t₀ d s₁ m) in
/-- The run where `v` comes online at `t₀` and ticks there, ticks twice at `d`, and sends `m`. -/
noncomputable def upRun (hv : v ∉ A) (later : t₀ ≤ d) (moves : P.Moves v d ∅ (start v) s₁)
    (sends : P.Sends v d ∅ s₁ m) : Exec (P.toRsts start) where
  cfg := upCfg P start A v t₀ d s₁ m
  lbl := upLbl v t₀ d
  stamp := upStamp t₀ d
  mono := upStamp_mono later
  progress r := by
    obtain ⟨n, hn⟩ := exists_nat_ge r
    refine ⟨n + 6, ?_⟩
    simp only [upStamp]
    have : (n : ℝ) ≤ ((d + (n + 2 - 2) : ℕ) : ℝ) := by
      rw [Nat.add_sub_cancel]
      exact_mod_cast Nat.le_add_left n d
    linarith
  init_stamp := rfl
  init := ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, rfl⟩
  step := upCfg_step hv later moves sends

variable {hv : v ∉ A} {later : t₀ ≤ d} {moves : P.Moves v d ∅ (start v) s₁}
  {sends : P.Sends v d ∅ s₁ m}

/-- Each clock step of the run is taken at its reading, on one shared clock. -/
theorem upRun_clockAtTime :
    ClockAtTime (upRun P start A v t₀ d s₁ m hv later moves sends).toObservedRun := by
  intro i p t hl
  change upLbl v t₀ d i = .setClock p t at hl
  change (t : ℝ) - 0 ≤ upStamp t₀ d (i + 1) ∧ upStamp t₀ d (i + 1) ≤ t + 0
  match i, hl with
  | 0, hl =>
    simp only [upLbl, Action.setClock.injEq] at hl
    obtain ⟨-, rfl⟩ := hl
    simp [upStamp]
  | 3, hl =>
    simp only [upLbl] at hl
    split_ifs at hl
    simp only [Action.setClock.injEq] at hl
    obtain ⟨-, rfl⟩ := hl
    simp [upStamp]
  | 1, hl | 2, hl | 4, hl | 5, hl => simp [upLbl] at hl
  | k + 6, hl =>
    simp only [upLbl, Action.setClock.injEq] at hl
    obtain ⟨-, rfl⟩ := hl
    simp only [upStamp, sub_zero, add_zero]
    constructor <;> exact_mod_cast (by omega)

/-- Every tick and restart of the run is taken by the end of its reading. -/
theorem upRun_actsWithinSkew :
    ActsWithinSkew 0 (upRun P start A v t₀ d s₁ m hv later moves sends).toObservedRun := by
  intro i p t hl hc
  change upLbl v t₀ d i = .tick p ∨ ∃ keep, upLbl v t₀ d i = .restart p keep at hl
  change (upCfg P start A v t₀ d s₁ m i).clock p = some t at hc
  change upStamp t₀ d (i + 1) ≤ t + 0
  have f := upCfg_fields (P := P) (start := start) (A := A) (v := v) (t₀ := t₀) (d := d)
    (s₁ := s₁) (m := m) i
  have hp : p = v := by
    by_contra ne
    rw [(f.2.2.2.1 p (Ne.symm ne)).2] at hc
    cases hc
  subst hp
  have hclock := f.2.2.2.2.2.1
  rw [hclock] at hc
  match i, hl, hc with
  | 0, hl, _ => simp [upLbl] at hl
  | k + 6, hl, _ => simp [upLbl] at hl
  | 3, hl, hc =>
    simp only [upLbl] at hl
    split_ifs at hl with moved
    · simp at hl
    · simp at hc
      subst hc
      simp only [upStamp, add_zero]
      exact_mod_cast (by omega : d + (0 - 2) ≤ t₀)
  | 1, _, hc | 2, _, hc | 4, _, hc | 5, _, hc =>
    simp at hc
    subst hc
    simp [upStamp]

/-- No reaction of the run is cut by a crash. -/
theorem upRun_noCrashDuring :
    NoCrashDuring (upRun P start A v t₀ d s₁ m hv later moves sends).toObservedRun := by
  intro k p a j
  change upLbl v t₀ d k ≠ _
  match k with
  | 0 | 1 | 2 | 4 | 5 => simp [upLbl]
  | 3 =>
    simp only [upLbl]
    split_ifs <;> simp
  | k + 6 => simp [upLbl]

/-- Only step 5 of the run puts an envelope on the wire. -/
theorem upRun_sent_new {i : ℕ} {e : Envelope ν μ}
    (he : e ∈ (upCfg P start A v t₀ d s₁ m (i + 1)).sent - (upCfg P start A v t₀ d s₁ m i).sent) :
    i = 5 ∧ e = (⟨m, .all⟩ : Addressed ν μ).sign v := by
  have hsent := fun n => (upCfg_fields (P := P) (start := start) (A := A) (v := v) (t₀ := t₀)
    (d := d) (s₁ := s₁) (m := m) n).2.2.2.2.1
  rw [hsent, hsent] at he
  by_cases five : i = 5
  · subst five
    simpa using he
  · exfalso
    by_cases low : i + 1 ≤ 5
    · simp [low, show i ≤ 5 by omega] at he
    · simp [low, show ¬ i ≤ 5 by omega] at he

/-- The run meets the delivery for every `GST`, `Δ` and `ΔW`: no tick follows the only send. -/
theorem upRun_delivery (GST Δ ΔW : ℕ) :
    Delivery (upRun P start A v t₀ d s₁ m hv later moves sends) GST Δ ΔW := by
  have ticks : ∀ k p, upLbl (μ := μ) v t₀ d k = .tick p → k ≤ 5 := by
    intro k p hk
    match k, hk with
    | 0, hk | 1, hk => simp [upLbl] at hk
    | 2, _ | 3, _ | 4, _ | 5, _ => omega
    | k + 6, hk => simp [upLbl] at hk
  refine ⟨?_, ?_⟩
  · intro k p hk i e ik _ _ due
    have k5 := ticks k p hk
    have i5 := (upRun_sent_new due.1).1
    omega
  · intro k p hk i e ik _ _ due _
    have k5 := ticks k p hk
    have i5 := (upRun_sent_new due.1).1
    omega

/-- At the two ticks at `d` of the run the restart is `ΔW` before, when `t₀ + ΔW ≤ d`. -/
theorem upRun_restartsBefore {ΔW : ℕ} (room : t₀ + ΔW ≤ d) {k : ℕ} (hk : k = 4 ∨ k = 5) :
    RestartsBefore (upRun P start A v t₀ d s₁ m hv later moves sends) 0 ΔW k v := by
  intro l keep hl hr
  change upLbl v t₀ d l = .restart v keep at hr
  change max (upStamp t₀ d (l + 1)) ((0 : ℕ) : ℝ) + ΔW ≤ upStamp t₀ d (k + 1)
  have hl1 : l = 1 := by
    match l, hr with
    | 1, _ => rfl
    | 0, hr | 2, hr | 4, hr | 5, hr => simp [upLbl] at hr
    | 3, hr =>
      simp only [upLbl] at hr
      split_ifs at hr
    | k + 6, hr => simp [upLbl] at hr
  subst hl1
  rcases hk with rfl | rfl <;> simp only [upStamp, Nat.cast_zero] <;>
    rw [max_eq_left (by positivity)] <;> exact_mod_cast (by omega)

/-- In the run, the validator comes online at step 1, at the reading `t₀`. -/
theorem upRun_comesOnlineAt :
    ComesOnlineAt (upRun P start A v t₀ d s₁ m hv later moves sends) v 1 t₀ := by
  have f := fun n => (upCfg_fields (P := P) (start := start) (A := A) (v := v) (t₀ := t₀) (d := d)
    (s₁ := s₁) (m := m) n).2.2.2.2.2
  refine ⟨?_, ?_, ?_⟩
  · change (upCfg P start A v t₀ d s₁ m 1).nodes v = none
    simp [(f 1).2]
  · change (upCfg P start A v t₀ d s₁ m 2).nodes v ≠ none
    simp [(f 2).2]
  · change (upCfg P start A v t₀ d s₁ m 1).clock v = some t₀
    simp [(f 1).1]

/-- At step 2 of the run, the validator ticks at the reading `t₀` and keeps its start state. -/
theorem upRun_first :
    (upRun P start A v t₀ d s₁ m hv later moves sends).lbl 2 = .tick v ∧
      ((upRun P start A v t₀ d s₁ m hv later moves sends).cfg (2 + 1)).nodes v =
        some ⟨⟨start v, ∅⟩, ⟨start v, ∅⟩⟩ ∧
      ((upRun P start A v t₀ d s₁ m hv later moves sends).cfg (2 + 1)).clock v = some t₀ := by
  have f := fun n => (upCfg_fields (P := P) (start := start) (A := A) (v := v) (t₀ := t₀) (d := d)
    (s₁ := s₁) (m := m) n).2.2.2.2.2
  refine ⟨rfl, ?_, ?_⟩
  · change (upCfg P start A v t₀ d s₁ m 3).nodes v = _
    simp [(f 3).2]
  · change (upCfg P start A v t₀ d s₁ m 3).clock v = some t₀
    simp [(f 3).1]

/-- At step 5 of the run, the validator ticks at the reading `d` and puts `m` on the wire. -/
theorem upRun_send :
    (upRun P start A v t₀ d s₁ m hv later moves sends).lbl 5 = .tick v ∧
      (⟨m, .all⟩ : Addressed ν μ).sign v ∈
        ((upRun P start A v t₀ d s₁ m hv later moves sends).cfg (5 + 1)).sent -
          ((upRun P start A v t₀ d s₁ m hv later moves sends).cfg 5).sent ∧
      ((upRun P start A v t₀ d s₁ m hv later moves sends).cfg 5).clock v = some d := by
  have f := fun n => upCfg_fields (P := P) (start := start) (A := A) (v := v) (t₀ := t₀) (d := d)
    (s₁ := s₁) (m := m) n
  refine ⟨rfl, ?_, ?_⟩
  · change (⟨m, .all⟩ : Addressed ν μ).sign v ∈
      (upCfg P start A v t₀ d s₁ m 6).sent - (upCfg P start A v t₀ d s₁ m 5).sent
    simp [(f 6).2.2.2.2.1, (f 5).2.2.2.2.1]
  · change (upCfg P start A v t₀ d s₁ m 5).clock v = some d
    simp [(f 5).2.2.2.2.2.1]

/-! ## A validator that also moves on its own message, receives it, and ticks later -/

/-- The configurations of a run where `v` sends `m`, moves on it, receives it, and ticks at `L`.

As in `upCfg` up to the send. Then `v` moves to `s₂` with `m` in its record.

Then `m` is delivered to `v`, its clock moves to `L`, and it ticks there to `s₃`.

Then its clock moves on by one at each step. Every validator of `A` is corrupted from the start. -/
noncomputable def recvCfg (P : Protocol ν μ σ κ) (start : ν → σ) (A : Finset ν) (v : ν)
    (t₀ d L : ℕ) (s₁ s₂ s₃ : σ) (m : μ) : ℕ → Config ν μ (RstsState σ μ)
  | 0 => ⟨fun _ => none, fun _ => none, fun _ => ∅, 0, A, ∅⟩
  | 1 => setClock v t₀ (recvCfg P start A v t₀ d L s₁ s₂ s₃ m 0)
  | 2 =>
    let c := recvCfg P start A v t₀ d L s₁ s₂ s₃ m 1
    { c.setNode v (some (match c[v] with
        | some l => { l with st := (P.toRsts start).restart t₀ false l.disk }
        | none => (P.toRsts start).initialLocal v t₀))
      with crashed := c.crashed.erase v }
  | 3 => applyNodeStepResult (P.toRsts start) v ⟨⟨start v, ∅⟩, []⟩
      (recvCfg P start A v t₀ d L s₁ s₂ s₃ m 2)
  | 4 => setClock v d (recvCfg P start A v t₀ d L s₁ s₂ s₃ m 3)
  | 5 => applyNodeStepResult (P.toRsts start) v ⟨⟨s₁, ∅⟩, []⟩
      (recvCfg P start A v t₀ d L s₁ s₂ s₃ m 4)
  | 6 => applyNodeStepResult (P.toRsts start) v
      ⟨⟨s₁, insert m ∅⟩, [.send ⟨m, .all⟩]⟩ (recvCfg P start A v t₀ d L s₁ s₂ s₃ m 5)
  | 7 => applyNodeStepResult (P.toRsts start) v ⟨⟨s₂, {m}⟩, []⟩
      (recvCfg P start A v t₀ d L s₁ s₂ s₃ m 6)
  | 8 => applyNodeStepResult (P.toRsts start) v ⟨⟨s₂, insert m {m}⟩, []⟩
      (receive v ((⟨m, .all⟩ : Addressed ν μ).sign v).toSignedMsg
        (recvCfg P start A v t₀ d L s₁ s₂ s₃ m 7))
  | 9 => setClock v L (recvCfg P start A v t₀ d L s₁ s₂ s₃ m 8)
  | 10 => applyNodeStepResult (P.toRsts start) v ⟨⟨s₃, {m}⟩, []⟩
      (recvCfg P start A v t₀ d L s₁ s₂ s₃ m 9)
  | k + 11 => setClock v (L + k + 1) (recvCfg P start A v t₀ d L s₁ s₂ s₃ m (k + 10))

/-- The steps of that run: as in `upLbl` up to the send, then a tick and the delivery.

Then the clock moves to `L`, the validator ticks, and the clock moves on. -/
def recvLbl (v : ν) (m : μ) (t₀ d L : ℕ) : ℕ → Action ν μ Empty
  | 0 => .setClock v t₀
  | 1 => .restart v false
  | 2 => .tick v
  | 3 => if t₀ < d then .setClock v d else .tick v
  | 4 => .tick v
  | 5 => .tick v
  | 6 => .tick v
  | 7 => .deliver v ((⟨m, .all⟩ : Addressed ν μ).sign v)
  | 8 => .setClock v L
  | 9 => .tick v
  | k + 10 => .setClock v (L + k + 1)

/-- The real times of that run: each clock step at its reading, the restart and a tick at `t₀`.

The steps from the move to the delivery are at `d`, and the tick after the clock step at `L`. -/
def recvStamp (t₀ d L : ℕ) : ℕ → ℝ
  | 0 => 0
  | 1 => t₀
  | 2 => t₀
  | 3 => t₀
  | 4 => d
  | 5 => d
  | 6 => d
  | 7 => d
  | 8 => d
  | i + 9 => ((L + (i - 1) : ℕ) : ℝ)

variable {L : ℕ} {s₂ s₃ : σ}

/-- Every configuration of the receiver's run, field by field. -/
theorem recvCfg_fields (n : ℕ) :
    (recvCfg P start A v t₀ d L s₁ s₂ s₃ m n).adv = A ∧
      (recvCfg P start A v t₀ d L s₁ s₂ s₃ m n).crashed = ∅ ∧
      (∀ q, v ≠ q → (recvCfg P start A v t₀ d L s₁ s₂ s₃ m n).nodes q = none ∧
        (recvCfg P start A v t₀ d L s₁ s₂ s₃ m n).clock q = none) ∧
      (recvCfg P start A v t₀ d L s₁ s₂ s₃ m n).sent =
        (if n ≤ 5 then 0 else (⟨m, .all⟩ : Addressed ν μ).sign v ::ₘ 0) ∧
      (recvCfg P start A v t₀ d L s₁ s₂ s₃ m n).clock v =
        (if n = 0 then none else if n ≤ 3 then some t₀ else if n ≤ 8 then some d
          else some (L + (n - 10))) ∧
      (recvCfg P start A v t₀ d L s₁ s₂ s₃ m n).nodes v =
        (if n ≤ 1 then none else if n ≤ 4 then some ⟨⟨start v, ∅⟩, ⟨start v, ∅⟩⟩
          else if n = 5 then some ⟨⟨s₁, ∅⟩, ⟨s₁, ∅⟩⟩ else if n = 6 then some ⟨⟨s₁, {m}⟩, ⟨s₁, {m}⟩⟩
          else if n ≤ 9 then some ⟨⟨s₂, {m}⟩, ⟨s₂, {m}⟩⟩ else some ⟨⟨s₃, {m}⟩, ⟨s₃, {m}⟩⟩) := by
  induction n with
  | zero => simp [recvCfg]
  | succ n ih =>
    obtain ⟨hadv, hcr, hother, hsent, hclock, hnodes⟩ := ih
    match n, hadv, hcr, hother, hsent, hclock, hnodes with
    | 0, hadv, hcr, hother, hsent, hclock, hnodes =>
      refine ⟨hadv, hcr, fun q hq => ⟨(hother q hq).1, ?_⟩, hsent, ?_, hnodes⟩
      · simp [recvCfg, setClock, hq]
      · simp [recvCfg, setClock]
    | 1, hadv, hcr, hother, hsent, hclock, hnodes =>
      rw [recvCfg]
      simp only [Config.setNode, getElem_config_eq_nodes, Protocol.toRsts,
        Framework.RealStsMulticastMultisetLog.Protocol.initialLocal]
      refine ⟨?_, ?_, fun q hq => ?_, ?_, ?_, ?_⟩ <;> simp_all
    | 3, hadv, hcr, hother, hsent, hclock, hnodes =>
      rw [recvCfg]
      refine ⟨hadv, hcr, fun q hq => ⟨(hother q hq).1, ?_⟩, hsent, ?_, ?_⟩
      · simp [setClock, hq, (hother q hq).2]
      · simp [setClock]
      · simp [setClock, hnodes]
    | 2, hadv, hcr, hother, hsent, hclock, hnodes | 4, hadv, hcr, hother, hsent, hclock, hnodes |
      5, hadv, hcr, hother, hsent, hclock, hnodes | 6, hadv, hcr, hother, hsent, hclock, hnodes |
      9, hadv, hcr, hother, hsent, hclock, hnodes =>
      rw [recvCfg]
      simp only [applyNodeStepResult, applyEffects, applyEffect, Config.setNode,
        getElem_config_eq_nodes]
      refine ⟨?_, ?_, fun q hq => ?_, ?_, ?_, ?_⟩ <;> simp_all [Protocol.toRsts]
    | 7, hadv, hcr, hother, hsent, hclock, hnodes =>
      rw [recvCfg]
      simp only [applyNodeStepResult, applyEffects, applyEffect, Config.setNode,
        getElem_config_eq_nodes, receive]
      refine ⟨?_, ?_, fun q hq => ?_, ?_, ?_, ?_⟩ <;> simp_all [Protocol.toRsts]
    | 8, hadv, hcr, hother, hsent, hclock, hnodes =>
      refine ⟨hadv, hcr, fun q hq => ⟨(hother q hq).1, ?_⟩, hsent, ?_, hnodes⟩
      · simp [recvCfg, setClock, hq]
      · simp [recvCfg, setClock]
    | k + 10, hadv, hcr, hother, hsent, hclock, hnodes =>
      rw [recvCfg]
      simp only [setClock]
      simp_all
      omega

/-- Each step of the receiver's run is a step of the framework.

The clock moves forward at step 8, and at step 3 unless it reads `d` already.

The protocol allows the moves and the send. The tick at `L` moves to `s₃`, or does nothing. -/
theorem recvCfg_step (hv : v ∉ A) (later : t₀ ≤ d) (early : d < L)
    (moves : P.Moves v d ∅ (start v) s₁) (sends : P.Sends v d ∅ s₁ m)
    (takes : P.Moves v d {m} s₁ s₂) (last : P.Moves v L {m} s₂ s₃ ∨ s₃ = s₂) :
    ∀ i, Step (P.toRsts start) (recvLbl v m t₀ d L i) (recvCfg P start A v t₀ d L s₁ s₂ s₃ m i)
      (recvCfg P start A v t₀ d L s₁ s₂ s₃ m (i + 1))
  | 0 => ⟨⟨hv, trivial⟩, rfl⟩
  | 1 => by
    obtain ⟨hadv, -, -, -, hclock, hnodes⟩ := recvCfg_fields (P := P) (start := start) (A := A)
      (v := v) (t₀ := t₀) (d := d) (L := L) (s₁ := s₁) (s₂ := s₂) (s₃ := s₃) (m := m) 1
    refine ⟨⟨by rw [hadv]; exact hv, .inr hnodes, by simp [hclock]⟩, t₀, by simpa using hclock,
      rfl⟩
  | 2 => by
    obtain ⟨hadv, hcr, -, -, hclock, hnodes⟩ := recvCfg_fields (P := P) (start := start) (A := A)
      (v := v) (t₀ := t₀) (d := d) (L := L) (s₁ := s₁) (s₂ := s₂) (s₃ := s₃) (m := m) 2
    simp only [OfNat.ofNat_ne_zero, ↓reduceIte, Nat.reduceLeDiff] at hclock hnodes
    exact ⟨⟨by rw [hadv]; exact hv, by simp [hcr], _, t₀, hnodes, hclock, trivial⟩,
      _, t₀, _, hnodes, hclock, .inl rfl, rfl⟩
  | 3 => by
    obtain ⟨hadv, hcr, -, -, hclock, hnodes⟩ := recvCfg_fields (P := P) (start := start) (A := A)
      (v := v) (t₀ := t₀) (d := d) (L := L) (s₁ := s₁) (s₂ := s₂) (s₃ := s₃) (m := m) 3
    simp only [OfNat.ofNat_ne_zero, ↓reduceIte, Nat.reduceLeDiff] at hclock hnodes
    show Step _ (if t₀ < d then .setClock v d else .tick v) _ _
    split_ifs with moved
    · exact ⟨⟨by rw [hadv]; exact hv, by simpa [hclock] using moved⟩, rfl⟩
    · obtain rfl : d = t₀ := by omega
      exact ⟨⟨by rw [hadv]; exact hv, by simp [hcr], _, d, hnodes, hclock, trivial⟩,
        _, d, _, hnodes, hclock, .inl rfl, setClock_eq_tick hclock hnodes⟩
  | 4 => by
    obtain ⟨hadv, hcr, -, -, hclock, hnodes⟩ := recvCfg_fields (P := P) (start := start) (A := A)
      (v := v) (t₀ := t₀) (d := d) (L := L) (s₁ := s₁) (s₂ := s₂) (s₃ := s₃) (m := m) 4
    simp only [Nat.reduceLeDiff, ↓reduceIte, OfNat.ofNat_ne_zero] at hclock hnodes
    refine ⟨⟨by rw [hadv]; exact hv, by simp [hcr], _, d, hnodes, by simpa using hclock, trivial⟩,
      _, d, _, hnodes, by simpa using hclock, .inr (.inl ⟨s₁, moves, rfl⟩), rfl⟩
  | 5 => by
    obtain ⟨hadv, hcr, -, -, hclock, hnodes⟩ := recvCfg_fields (P := P) (start := start) (A := A)
      (v := v) (t₀ := t₀) (d := d) (L := L) (s₁ := s₁) (s₂ := s₂) (s₃ := s₃) (m := m) 5
    simp only [Nat.reduceLeDiff, ↓reduceIte, OfNat.ofNat_ne_zero] at hclock hnodes
    refine ⟨⟨by rw [hadv]; exact hv, by simp [hcr], _, d, hnodes, by simpa using hclock, trivial⟩,
      _, d, _, hnodes, by simpa using hclock, .inr (.inr ⟨m, sends, rfl⟩), rfl⟩
  | 6 => by
    obtain ⟨hadv, hcr, -, -, hclock, hnodes⟩ := recvCfg_fields (P := P) (start := start) (A := A)
      (v := v) (t₀ := t₀) (d := d) (L := L) (s₁ := s₁) (s₂ := s₂) (s₃ := s₃) (m := m) 6
    simp only [Nat.reduceLeDiff, ↓reduceIte, OfNat.ofNat_ne_zero] at hclock hnodes
    refine ⟨⟨by rw [hadv]; exact hv, by simp [hcr], _, d, hnodes, by simpa using hclock, trivial⟩,
      _, d, _, hnodes, by simpa using hclock, .inr (.inl ⟨s₂, takes, rfl⟩), rfl⟩
  | 7 => by
    obtain ⟨hadv, hcr, -, hsent, hclock, hnodes⟩ := recvCfg_fields (P := P) (start := start)
      (A := A) (v := v) (t₀ := t₀) (d := d) (L := L) (s₁ := s₁) (s₂ := s₂) (s₃ := s₃) (m := m) 7
    simp only [Nat.reduceLeDiff, ↓reduceIte, OfNat.ofNat_ne_zero] at hclock hnodes hsent
    refine ⟨.inr ⟨by rw [hadv]; exact hv, by simp [hcr], _, d, hnodes, by simpa using hclock,
      by simp [hsent], trivial⟩, .inr ⟨by rw [hadv]; exact hv, ⟨⟨s₂, {m}⟩, ⟨s₂, {m}⟩⟩, d, _, ?_,
      by simpa [receive] using hclock, rfl, rfl⟩⟩
    simpa [receive, getElem_config_eq_nodes] using hnodes
  | 8 => by
    obtain ⟨hadv, -, -, -, hclock, -⟩ := recvCfg_fields (P := P) (start := start) (A := A)
      (v := v) (t₀ := t₀) (d := d) (L := L) (s₁ := s₁) (s₂ := s₂) (s₃ := s₃) (m := m) 8
    refine ⟨⟨by rw [hadv]; exact hv, ?_⟩, rfl⟩
    rw [hclock]
    simpa using early
  | 9 => by
    obtain ⟨hadv, hcr, -, -, hclock, hnodes⟩ := recvCfg_fields (P := P) (start := start) (A := A)
      (v := v) (t₀ := t₀) (d := d) (L := L) (s₁ := s₁) (s₂ := s₂) (s₃ := s₃) (m := m) 9
    simp only [Nat.reduceLeDiff, ↓reduceIte, OfNat.ofNat_ne_zero] at hclock hnodes
    refine ⟨⟨by rw [hadv]; exact hv, by simp [hcr], _, L, hnodes, by simpa using hclock, trivial⟩,
      _, L, _, hnodes, by simpa using hclock, ?_, rfl⟩
    rcases last with moved | same
    · exact .inr (.inl ⟨s₃, moved, rfl⟩)
    · subst same
      exact .inl rfl
  | k + 10 => by
    obtain ⟨hadv, -, -, -, hclock, -⟩ := recvCfg_fields (P := P) (start := start) (A := A)
      (v := v) (t₀ := t₀) (d := d) (L := L) (s₁ := s₁) (s₂ := s₂) (s₃ := s₃) (m := m) (k + 10)
    refine ⟨⟨by rw [hadv]; exact hv, ?_⟩, rfl⟩
    rw [hclock]
    simp only [Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero, and_false, ↓reduceIte]
    split_ifs
    · omega
    · omega
    · show L + (k + 10 - 10) < L + k + 1
      omega

/-- The real times of the receiver's run never go back. -/
theorem recvStamp_mono (later : t₀ ≤ d) (early : d < L) :
    ∀ i, recvStamp t₀ d L i ≤ recvStamp t₀ d L (i + 1)
  | 0 => by simp [recvStamp]
  | 1 | 2 => le_rfl
  | 3 => by
    simp only [recvStamp]
    exact_mod_cast later
  | 4 | 5 | 6 | 7 => le_rfl
  | 8 => by
    simp only [recvStamp]
    exact_mod_cast (by omega : d ≤ L + (0 - 1))
  | i + 9 => by
    simp only [recvStamp]
    exact_mod_cast (by omega : L + (i - 1) ≤ L + (i + 1 - 1))

/-- The run where `v` comes online at `t₀` and ticks there, sends `m` at `d`, takes it, receives it.

It then ticks at `L`. -/
noncomputable def recvRun (P : Protocol ν μ σ κ) (start : ν → σ) (A : Finset ν) (v : ν)
    (t₀ d L : ℕ) (s₁ s₂ s₃ : σ) (m : μ) (hv : v ∉ A) (later : t₀ ≤ d) (early : d < L)
    (moves : P.Moves v d ∅ (start v) s₁) (sends : P.Sends v d ∅ s₁ m)
    (takes : P.Moves v d {m} s₁ s₂) (last : P.Moves v L {m} s₂ s₃ ∨ s₃ = s₂) :
    Exec (P.toRsts start) where
  cfg := recvCfg P start A v t₀ d L s₁ s₂ s₃ m
  lbl := recvLbl v m t₀ d L
  stamp := recvStamp t₀ d L
  mono := recvStamp_mono later early
  progress r := by
    obtain ⟨n, hn⟩ := exists_nat_ge r
    refine ⟨n + 10, ?_⟩
    simp only [recvStamp]
    have : (n : ℝ) ≤ ((L + (n + 1 - 1) : ℕ) : ℝ) := by
      rw [Nat.add_sub_cancel]
      exact_mod_cast Nat.le_add_left n L
    linarith
  init_stamp := rfl
  init := ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, rfl⟩
  step := recvCfg_step hv later early moves sends takes last

variable {early : d < L} {takes : P.Moves v d {m} s₁ s₂} {last : P.Moves v L {m} s₂ s₃ ∨ s₃ = s₂}

/-- Each clock step of the receiver's run is taken at its reading, on one shared clock. -/
theorem recvRun_clockAtTime :
    ClockAtTime
      (recvRun P start A v t₀ d L s₁ s₂ s₃ m hv later early moves sends takes
        last).toObservedRun := by
  intro i p t hl
  change recvLbl v m t₀ d L i = .setClock p t at hl
  change (t : ℝ) - 0 ≤ recvStamp t₀ d L (i + 1) ∧ recvStamp t₀ d L (i + 1) ≤ t + 0
  match i, hl with
  | 0, hl | 8, hl =>
    simp only [recvLbl, Action.setClock.injEq] at hl
    obtain ⟨-, rfl⟩ := hl
    simp [recvStamp]
  | 3, hl =>
    simp only [recvLbl] at hl
    split_ifs at hl
    simp only [Action.setClock.injEq] at hl
    obtain ⟨-, rfl⟩ := hl
    simp [recvStamp]
  | 1, hl | 2, hl | 4, hl | 5, hl | 6, hl | 7, hl | 9, hl => simp [recvLbl] at hl
  | k + 10, hl =>
    simp only [recvLbl, Action.setClock.injEq] at hl
    obtain ⟨-, rfl⟩ := hl
    simp only [recvStamp, sub_zero, add_zero]
    constructor <;> exact_mod_cast (by omega)

/-- Every tick and restart of the receiver's run is taken by the end of its reading. -/
theorem recvRun_actsWithinSkew :
    ActsWithinSkew 0
      (recvRun P start A v t₀ d L s₁ s₂ s₃ m hv later early moves sends takes
        last).toObservedRun := by
  intro i p t hl hc
  change recvLbl v m t₀ d L i = .tick p ∨ ∃ keep, recvLbl v m t₀ d L i = .restart p keep at hl
  change (recvCfg P start A v t₀ d L s₁ s₂ s₃ m i).clock p = some t at hc
  change recvStamp t₀ d L (i + 1) ≤ t + 0
  have f := recvCfg_fields (P := P) (start := start) (A := A) (v := v) (t₀ := t₀) (d := d)
    (L := L) (s₁ := s₁) (s₂ := s₂) (s₃ := s₃) (m := m) i
  have hp : p = v := by
    by_contra ne
    rw [(f.2.2.1 p (Ne.symm ne)).2] at hc
    cases hc
  subst hp
  have hclock := f.2.2.2.2.1
  rw [hclock] at hc
  match i, hl, hc with
  | 0, hl, _ | 7, hl, _ | 8, hl, _ => simp [recvLbl] at hl
  | k + 10, hl, _ => simp [recvLbl] at hl
  | 3, hl, hc =>
    simp only [recvLbl] at hl
    split_ifs at hl with moved
    · simp at hl
    · simp at hc
      subst hc
      simp only [recvStamp, add_zero]
      exact_mod_cast (by omega : d ≤ t₀)
  | 1, _, hc | 2, _, hc | 4, _, hc | 5, _, hc | 6, _, hc | 9, _, hc =>
    simp at hc
    subst hc
    simp [recvStamp]

/-- No reaction of the receiver's run is cut by a crash. -/
theorem recvRun_noCrashDuring :
    NoCrashDuring
      (recvRun P start A v t₀ d L s₁ s₂ s₃ m hv later early moves sends takes
        last).toObservedRun := by
  intro k p a j
  change recvLbl v m t₀ d L k ≠ _
  match k with
  | 0 | 1 | 2 | 4 | 5 | 6 | 7 | 8 | 9 => simp [recvLbl]
  | 3 =>
    simp only [recvLbl]
    split_ifs <;> simp
  | k + 10 => simp [recvLbl]

/-- Only step 5 of the receiver's run puts an envelope on the wire. -/
theorem recvRun_sent_new {i : ℕ} {e : Envelope ν μ}
    (he : e ∈ (recvCfg P start A v t₀ d L s₁ s₂ s₃ m (i + 1)).sent -
      (recvCfg P start A v t₀ d L s₁ s₂ s₃ m i).sent) :
    i = 5 ∧ e = (⟨m, .all⟩ : Addressed ν μ).sign v := by
  have hsent := fun n => (recvCfg_fields (P := P) (start := start) (A := A) (v := v) (t₀ := t₀)
    (d := d) (L := L) (s₁ := s₁) (s₂ := s₂) (s₃ := s₃) (m := m) n).2.2.2.1
  rw [hsent, hsent] at he
  by_cases five : i = 5
  · subst five
    simpa using he
  · exfalso
    by_cases low : i + 1 ≤ 5
    · simp [low, show i ≤ 5 by omega] at he
    · simp [low, show ¬ i ≤ 5 by omega] at he

/-- The receiver's run meets the delivery for every `GST` and `ΔW`, and every positive `Δ`.

The tick right after the send is before the message is due.

The tick at `L` follows the delivery. No restart follows the send. -/
theorem recvRun_delivery {Δ : ℕ} (positive : 0 < Δ) (GST ΔW : ℕ) :
    Delivery (recvRun P start A v t₀ d L s₁ s₂ s₃ m hv later early moves sends takes last)
      GST Δ ΔW := by
  refine ⟨?_, ?_⟩
  · intro k p hk i e ik _ _ due
    obtain ⟨rfl, rfl⟩ := recvRun_sent_new due.1
    change recvLbl v m t₀ d L k = .tick p at hk
    have late := due.2
    change max (recvStamp t₀ d L (5 + 1)) (GST : ℝ) + Δ ≤ recvStamp t₀ d L (k + 1) at late
    have pos : (0 : ℝ) < Δ := by exact_mod_cast positive
    match k, hk, ik with
    | 6, _, _ =>
      simp only [recvStamp] at late
      linarith [le_max_left (d : ℝ) GST]
    | 9, hk, _ =>
      simp only [recvLbl, Action.tick.injEq] at hk
      subst hk
      refine ⟨7, by omega, by omega, rfl, fun l l7 l9 => ?_⟩
      obtain rfl : l = 8 := by omega
      change recvLbl v m t₀ d L 8 ≠ _
      simp [recvLbl]
    | 0, _, ik | 1, _, ik | 2, _, ik | 3, _, ik | 4, _, ik | 5, _, ik => omega
    | 7, hk, _ | 8, hk, _ => simp [recvLbl] at hk
    | k + 10, hk, _ => simp [recvLbl] at hk
  · intro k p hk i e ik _ restarted due _
    obtain ⟨rfl, -⟩ := recvRun_sent_new due.1
    obtain ⟨l, keep, il, -, hl⟩ := restarted
    change recvLbl v m t₀ d L l = .restart p keep at hl
    match l, il, hl with
    | 0, il, _ | 1, il, _ | 2, il, _ | 3, il, _ | 4, il, _ | 5, il, _ => omega
    | 6, _, hl | 7, _, hl | 8, _, hl | 9, _, hl => simp [recvLbl] at hl
    | k + 10, _, hl => simp [recvLbl] at hl

/-- In the receiver's run, every restart is `ΔW` before a later step that is late enough.

The step is late enough when its real time is at least `t₀ + ΔW`. -/
theorem recvRun_restartsBefore {ΔW k : ℕ}
    (room : ((t₀ + ΔW : ℕ) : ℝ) ≤ recvStamp t₀ d L (k + 1)) :
    RestartsBefore (recvRun P start A v t₀ d L s₁ s₂ s₃ m hv later early moves sends takes last)
      0 ΔW k v := by
  intro l keep hl hr
  change recvLbl v m t₀ d L l = .restart v keep at hr
  change max (recvStamp t₀ d L (l + 1)) ((0 : ℕ) : ℝ) + ΔW ≤ recvStamp t₀ d L (k + 1)
  have hl1 : l = 1 := by
    match l, hr with
    | 1, _ => rfl
    | 0, hr | 2, hr | 4, hr | 5, hr | 6, hr | 7, hr | 8, hr | 9, hr => simp [recvLbl] at hr
    | 3, hr =>
      simp only [recvLbl] at hr
      split_ifs at hr
    | k + 10, hr => simp [recvLbl] at hr
  subst hl1
  simp only [recvStamp, Nat.cast_zero]
  rw [max_eq_left (by positivity)]
  push_cast at room
  exact room

/-- In the receiver's run, the validator comes online at step 1, at the reading `t₀`. -/
theorem recvRun_comesOnlineAt :
    ComesOnlineAt (recvRun P start A v t₀ d L s₁ s₂ s₃ m hv later early moves sends takes last)
      v 1 t₀ := by
  have f := fun n => (recvCfg_fields (P := P) (start := start) (A := A) (v := v) (t₀ := t₀)
    (d := d) (L := L) (s₁ := s₁) (s₂ := s₂) (s₃ := s₃) (m := m) n).2.2.2.2
  refine ⟨?_, ?_, ?_⟩
  · change (recvCfg P start A v t₀ d L s₁ s₂ s₃ m 1).nodes v = none
    simp [(f 1).2]
  · change (recvCfg P start A v t₀ d L s₁ s₂ s₃ m 2).nodes v ≠ none
    simp [(f 2).2]
  · change (recvCfg P start A v t₀ d L s₁ s₂ s₃ m 1).clock v = some t₀
    simp [(f 1).1]

/-- At step 2 of the receiver's run, the validator ticks at `t₀` and keeps its start state. -/
theorem recvRun_first :
    (recvRun P start A v t₀ d L s₁ s₂ s₃ m hv later early moves sends takes last).lbl 2 =
        .tick v ∧
      ((recvRun P start A v t₀ d L s₁ s₂ s₃ m hv later early moves sends takes last).cfg
        (2 + 1)).nodes v = some ⟨⟨start v, ∅⟩, ⟨start v, ∅⟩⟩ ∧
      ((recvRun P start A v t₀ d L s₁ s₂ s₃ m hv later early moves sends takes last).cfg
        (2 + 1)).clock v = some t₀ := by
  have f := fun n => (recvCfg_fields (P := P) (start := start) (A := A) (v := v) (t₀ := t₀)
    (d := d) (L := L) (s₁ := s₁) (s₂ := s₂) (s₃ := s₃) (m := m) n).2.2.2.2
  refine ⟨rfl, ?_, ?_⟩
  · change (recvCfg P start A v t₀ d L s₁ s₂ s₃ m 3).nodes v = _
    simp [(f 3).2]
  · change (recvCfg P start A v t₀ d L s₁ s₂ s₃ m 3).clock v = some t₀
    simp [(f 3).1]

/-- At step 5 of the receiver's run, the validator ticks at the reading `d` and sends `m`. -/
theorem recvRun_send :
    (recvRun P start A v t₀ d L s₁ s₂ s₃ m hv later early moves sends takes last).lbl 5 =
        .tick v ∧
      (⟨m, .all⟩ : Addressed ν μ).sign v ∈
        ((recvRun P start A v t₀ d L s₁ s₂ s₃ m hv later early moves sends takes last).cfg
          (5 + 1)).sent -
        ((recvRun P start A v t₀ d L s₁ s₂ s₃ m hv later early moves sends takes last).cfg
          5).sent ∧
      ((recvRun P start A v t₀ d L s₁ s₂ s₃ m hv later early moves sends takes last).cfg
        5).clock v = some d := by
  have f := fun n => recvCfg_fields (P := P) (start := start) (A := A) (v := v) (t₀ := t₀)
    (d := d) (L := L) (s₁ := s₁) (s₂ := s₂) (s₃ := s₃) (m := m) n
  refine ⟨rfl, ?_, ?_⟩
  · change (⟨m, .all⟩ : Addressed ν μ).sign v ∈
      (recvCfg P start A v t₀ d L s₁ s₂ s₃ m 6).sent -
        (recvCfg P start A v t₀ d L s₁ s₂ s₃ m 5).sent
    simp [(f 6).2.2.2.1, (f 5).2.2.2.1]
  · change (recvCfg P start A v t₀ d L s₁ s₂ s₃ m 5).clock v = some d
    simp [(f 5).2.2.2.2.1]

/-! ## A validator that ticks at a reading, then moves and sends at a later or the same reading -/

/-- The configurations of a run where `v` comes online at `t₀`, ticks at `c`, then twice at `d`.

Where its clock already reads `c`, or `d`, a tick that does nothing takes the place of a clock step.

It moves to `s₁` at `c`, then to `s₂` at `d`, then sends `m`; then its clock moves on by one.

Every validator of `A` is corrupted from the start. -/
noncomputable def startCfg (P : Protocol ν μ σ κ) (start : ν → σ) (A : Finset ν) (v : ν)
    (t₀ c d : ℕ) (s₁ s₂ : σ) (m : μ) : ℕ → Config ν μ (RstsState σ μ)
  | 0 => ⟨fun _ => none, fun _ => none, fun _ => ∅, 0, A, ∅⟩
  | 1 => setClock v t₀ (startCfg P start A v t₀ c d s₁ s₂ m 0)
  | 2 =>
    let c' := startCfg P start A v t₀ c d s₁ s₂ m 1
    { c'.setNode v (some (match c'[v] with
        | some l => { l with st := (P.toRsts start).restart t₀ false l.disk }
        | none => (P.toRsts start).initialLocal v t₀))
      with crashed := c'.crashed.erase v }
  | 3 =>
    if t₀ < c then setClock v c (startCfg P start A v t₀ c d s₁ s₂ m 2)
    else applyNodeStepResult (P.toRsts start) v ⟨⟨start v, ∅⟩, []⟩
      (startCfg P start A v t₀ c d s₁ s₂ m 2)
  | 4 => applyNodeStepResult (P.toRsts start) v ⟨⟨s₁, ∅⟩, []⟩
      (startCfg P start A v t₀ c d s₁ s₂ m 3)
  | 5 =>
    if c < d then setClock v d (startCfg P start A v t₀ c d s₁ s₂ m 4)
    else applyNodeStepResult (P.toRsts start) v ⟨⟨s₁, ∅⟩, []⟩
      (startCfg P start A v t₀ c d s₁ s₂ m 4)
  | 6 => applyNodeStepResult (P.toRsts start) v ⟨⟨s₂, ∅⟩, []⟩
      (startCfg P start A v t₀ c d s₁ s₂ m 5)
  | 7 => applyNodeStepResult (P.toRsts start) v
      ⟨⟨s₂, insert m ∅⟩, [.send ⟨m, .all⟩]⟩ (startCfg P start A v t₀ c d s₁ s₂ m 6)
  | k + 8 => setClock v (d + k + 1) (startCfg P start A v t₀ c d s₁ s₂ m (k + 7))

/-- The steps of that run: the clock, the restart, then the clock to `c` or a tick at `c`.

Then a tick at `c`, the clock to `d` or a tick at `d`, two ticks at `d`, then the clock. -/
def startLbl (v : ν) (t₀ c d : ℕ) : ℕ → Action ν μ Empty
  | 0 => .setClock v t₀
  | 1 => .restart v false
  | 2 => if t₀ < c then .setClock v c else .tick v
  | 3 => .tick v
  | 4 => if c < d then .setClock v d else .tick v
  | 5 => .tick v
  | 6 => .tick v
  | k + 7 => .setClock v (d + k + 1)

/-- The real times of that run: each step at its reading, the restart at `t₀`.

The real time of the step `i` is the stamp `i + 1`. -/
def startStamp (t₀ c d : ℕ) : ℕ → ℝ
  | 0 => 0
  | 1 => t₀
  | 2 => t₀
  | 3 => c
  | 4 => c
  | i + 5 => ((d + (i - 2) : ℕ) : ℝ)

variable {c : ℕ}

omit [DecidableEq μ] in
/-- Every configuration of that run, field by field, when the readings never go back. -/
theorem startCfg_fields (later : t₀ ≤ c) (after : c ≤ d) (n : ℕ) :
    (startCfg P start A v t₀ c d s₁ s₂ m n).adv = A ∧
      (startCfg P start A v t₀ c d s₁ s₂ m n).crashed = ∅ ∧
      (startCfg P start A v t₀ c d s₁ s₂ m n).view = (fun _ => ∅) ∧
      (∀ q, v ≠ q → (startCfg P start A v t₀ c d s₁ s₂ m n).nodes q = none ∧
        (startCfg P start A v t₀ c d s₁ s₂ m n).clock q = none) ∧
      (startCfg P start A v t₀ c d s₁ s₂ m n).sent =
        (if n ≤ 6 then 0 else (⟨m, .all⟩ : Addressed ν μ).sign v ::ₘ 0) ∧
      (startCfg P start A v t₀ c d s₁ s₂ m n).clock v =
        (if n = 0 then none else if n ≤ 2 then some t₀ else if n ≤ 4 then some c
          else some (d + (n - 7))) ∧
      (startCfg P start A v t₀ c d s₁ s₂ m n).nodes v =
        (if n ≤ 1 then none else if n ≤ 3 then some ⟨⟨start v, ∅⟩, ⟨start v, ∅⟩⟩
          else if n ≤ 5 then some ⟨⟨s₁, ∅⟩, ⟨s₁, ∅⟩⟩ else if n = 6 then some ⟨⟨s₂, ∅⟩, ⟨s₂, ∅⟩⟩
          else some ⟨⟨s₂, {m}⟩, ⟨s₂, {m}⟩⟩) := by
  induction n with
  | zero => simp [startCfg]
  | succ n ih =>
    obtain ⟨hadv, hcr, hview, hother, hsent, hclock, hnodes⟩ := ih
    match n, hadv, hcr, hview, hother, hsent, hclock, hnodes with
    | 0, hadv, hcr, hview, hother, hsent, hclock, hnodes =>
      refine ⟨hadv, hcr, hview, fun q hq => ⟨(hother q hq).1, ?_⟩, hsent, ?_, hnodes⟩
      · simp [startCfg, setClock, hq]
      · simp [startCfg, setClock]
    | 1, hadv, hcr, hview, hother, hsent, hclock, hnodes =>
      rw [startCfg]
      simp only [Config.setNode, getElem_config_eq_nodes, Protocol.toRsts,
        Framework.RealStsMulticastMultisetLog.Protocol.initialLocal]
      refine ⟨?_, ?_, ?_, fun q hq => ?_, ?_, ?_, ?_⟩ <;> simp_all
    | 2, hadv, hcr, hview, hother, hsent, hclock, hnodes =>
      by_cases moved : t₀ < c
      · rw [startCfg, ite_eq_left moved]
        refine ⟨hadv, hcr, hview, fun q hq => ⟨(hother q hq).1, ?_⟩, hsent, ?_, hnodes⟩
        · simp [setClock, hq, (hother q hq).2]
        · simp [setClock]
      · rw [startCfg, ite_eq_right moved]
        obtain rfl : c = t₀ := by omega
        simp only [applyNodeStepResult, applyEffects, applyEffect, Config.setNode,
          getElem_config_eq_nodes]
        refine ⟨?_, ?_, ?_, fun q hq => ?_, ?_, ?_, ?_⟩ <;> simp_all [Protocol.toRsts]
    | 3, hadv, hcr, hview, hother, hsent, hclock, hnodes =>
      rw [startCfg]
      simp only [applyNodeStepResult, applyEffects, applyEffect, Config.setNode,
        getElem_config_eq_nodes]
      refine ⟨?_, ?_, ?_, fun q hq => ?_, ?_, ?_, ?_⟩ <;> simp_all [Protocol.toRsts]
    | 4, hadv, hcr, hview, hother, hsent, hclock, hnodes =>
      by_cases moved : c < d
      · rw [startCfg, ite_eq_left moved]
        refine ⟨hadv, hcr, hview, fun q hq => ⟨(hother q hq).1, ?_⟩, hsent, ?_, ?_⟩
        · simp [setClock, hq, (hother q hq).2]
        · simp [setClock]
        · simp [setClock, hnodes]
      · rw [startCfg, ite_eq_right moved]
        obtain rfl : d = c := by omega
        simp only [applyNodeStepResult, applyEffects, applyEffect, Config.setNode,
          getElem_config_eq_nodes]
        refine ⟨?_, ?_, ?_, fun q hq => ?_, ?_, ?_, ?_⟩ <;> simp_all [Protocol.toRsts]
    | 5, hadv, hcr, hview, hother, hsent, hclock, hnodes | 6, hadv, hcr, hview, hother, hsent,
      hclock, hnodes =>
      rw [startCfg]
      simp only [applyNodeStepResult, applyEffects, applyEffect, Config.setNode,
        getElem_config_eq_nodes]
      refine ⟨?_, ?_, ?_, fun q hq => ?_, ?_, ?_, ?_⟩ <;> simp_all [Protocol.toRsts]
    | k + 7, hadv, hcr, hview, hother, hsent, hclock, hnodes =>
      rw [startCfg]
      simp only [setClock]
      simp_all
      omega

/-- Each step of that run is a step of the framework, when the readings never go back.

The protocol allows the tick at `c`, which moves to `s₁` or does nothing, the move and the send.
-/
theorem startCfg_step (hv : v ∉ A) (later : t₀ ≤ c) (after : c ≤ d)
    (moves₁ : P.Moves v c ∅ (start v) s₁ ∨ s₁ = start v) (moves₂ : P.Moves v d ∅ s₁ s₂)
    (sends : P.Sends v d ∅ s₂ m) :
    ∀ i, Step (P.toRsts start) (startLbl v t₀ c d i) (startCfg P start A v t₀ c d s₁ s₂ m i)
      (startCfg P start A v t₀ c d s₁ s₂ m (i + 1)) := by
  have f := startCfg_fields (P := P) (start := start) (A := A) (v := v) (s₁ := s₁) (s₂ := s₂)
    (m := m) later after
  intro i
  match i with
  | 0 => exact ⟨⟨hv, trivial⟩, rfl⟩
  | 1 =>
    obtain ⟨hadv, -, -, -, -, hclock, hnodes⟩ := f 1
    exact ⟨⟨by rw [hadv]; exact hv, .inr hnodes, by simp [hclock]⟩, t₀, by simpa using hclock, rfl⟩
  | 2 =>
    obtain ⟨hadv, hcr, -, -, -, hclock, hnodes⟩ := f 2
    simp only [Nat.reduceLeDiff, ↓reduceIte, OfNat.ofNat_ne_zero] at hclock hnodes
    show Step _ (if t₀ < c then .setClock v c else .tick v) _
      (if t₀ < c then _ else _)
    split_ifs with moved
    · exact ⟨⟨by rw [hadv]; exact hv, by simpa [hclock] using moved⟩, rfl⟩
    · exact ⟨⟨by rw [hadv]; exact hv, by simp [hcr], _, t₀, hnodes, hclock, trivial⟩,
        _, t₀, _, hnodes, hclock, .inl rfl, rfl⟩
  | 3 =>
    obtain ⟨hadv, hcr, -, -, -, hclock, hnodes⟩ := f 3
    simp only [Nat.reduceLeDiff, ↓reduceIte, OfNat.ofNat_ne_zero] at hclock hnodes
    refine ⟨⟨by rw [hadv]; exact hv, by simp [hcr], _, c, hnodes, hclock, trivial⟩,
      _, c, _, hnodes, hclock, ?_, rfl⟩
    rcases moves₁ with moved | same
    · exact .inr (.inl ⟨s₁, moved, rfl⟩)
    · subst same
      exact .inl rfl
  | 4 =>
    obtain ⟨hadv, hcr, -, -, -, hclock, hnodes⟩ := f 4
    simp only [Nat.reduceLeDiff, ↓reduceIte, OfNat.ofNat_ne_zero] at hclock hnodes
    show Step _ (if c < d then .setClock v d else .tick v) _
      (if c < d then _ else _)
    split_ifs with moved
    · exact ⟨⟨by rw [hadv]; exact hv, by simpa [hclock] using moved⟩, rfl⟩
    · exact ⟨⟨by rw [hadv]; exact hv, by simp [hcr], _, c, hnodes, hclock, trivial⟩,
        _, c, _, hnodes, hclock, .inl rfl, rfl⟩
  | 5 =>
    obtain ⟨hadv, hcr, -, -, -, hclock, hnodes⟩ := f 5
    simp only [Nat.reduceLeDiff, ↓reduceIte, OfNat.ofNat_ne_zero] at hclock hnodes
    exact ⟨⟨by rw [hadv]; exact hv, by simp [hcr], _, d, hnodes, by simpa using hclock, trivial⟩,
      _, d, _, hnodes, by simpa using hclock, .inr (.inl ⟨s₂, moves₂, rfl⟩), rfl⟩
  | 6 =>
    obtain ⟨hadv, hcr, -, -, -, hclock, hnodes⟩ := f 6
    simp only [Nat.reduceLeDiff, ↓reduceIte, OfNat.ofNat_ne_zero] at hclock hnodes
    exact ⟨⟨by rw [hadv]; exact hv, by simp [hcr], _, d, hnodes, by simpa using hclock, trivial⟩,
      _, d, _, hnodes, by simpa using hclock, .inr (.inr ⟨m, sends, rfl⟩), rfl⟩
  | k + 7 =>
    obtain ⟨hadv, -, -, -, -, hclock, -⟩ := f (k + 7)
    refine ⟨⟨by rw [hadv]; exact hv, ?_⟩, rfl⟩
    rw [hclock]
    simp only [Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero, and_false, ↓reduceIte]
    split_ifs
    · omega
    · omega
    · show d + (k + 7 - 7) < d + k + 1
      omega

/-- The real times of that run never go back, when its readings never go back. -/
theorem startStamp_mono (later : t₀ ≤ c) (after : c ≤ d) :
    ∀ i, startStamp t₀ c d i ≤ startStamp t₀ c d (i + 1)
  | 0 => by simp [startStamp]
  | 1 | 3 => le_rfl
  | 2 => by
    simp only [startStamp]
    exact_mod_cast later
  | 4 => by
    simp only [startStamp]
    exact_mod_cast (by omega : c ≤ d + (0 - 2))
  | i + 5 => by
    simp only [startStamp]
    exact_mod_cast (by omega : d + (i - 2) ≤ d + (i + 1 - 2))

/-- The run where `v` comes online at `t₀`, ticks at `c`, ticks twice at `d`, and sends `m`. -/
noncomputable def startRun (P : Protocol ν μ σ κ) (start : ν → σ) (A : Finset ν) (v : ν)
    (t₀ c d : ℕ) (s₁ s₂ : σ) (m : μ) (hv : v ∉ A) (later : t₀ ≤ c) (after : c ≤ d)
    (moves₁ : P.Moves v c ∅ (start v) s₁ ∨ s₁ = start v) (moves₂ : P.Moves v d ∅ s₁ s₂)
    (sends : P.Sends v d ∅ s₂ m) : Exec (P.toRsts start) where
  cfg := startCfg P start A v t₀ c d s₁ s₂ m
  lbl := startLbl v t₀ c d
  stamp := startStamp t₀ c d
  mono := startStamp_mono later after
  progress r := by
    obtain ⟨n, hn⟩ := exists_nat_ge r
    refine ⟨n + 7, ?_⟩
    simp only [startStamp]
    have : (n : ℝ) ≤ ((d + (n + 2 - 2) : ℕ) : ℝ) := by
      rw [Nat.add_sub_cancel]
      exact_mod_cast Nat.le_add_left n d
    linarith
  init_stamp := rfl
  init := ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, rfl⟩
  step := startCfg_step hv later after moves₁ moves₂ sends

variable {later₁ : t₀ ≤ c} {after₁ : c ≤ d} {moves₁ : P.Moves v c ∅ (start v) s₁ ∨ s₁ = start v}
  {moves₂ : P.Moves v d ∅ s₁ s₂} {sends₂ : P.Sends v d ∅ s₂ m}

/-- Each clock step of that run is taken at its reading, on one shared clock. -/
theorem startRun_clockAtTime :
    ClockAtTime
      (startRun P start A v t₀ c d s₁ s₂ m hv later₁ after₁ moves₁ moves₂
        sends₂).toObservedRun := by
  intro i p t hl
  change startLbl v t₀ c d i = .setClock p t at hl
  change (t : ℝ) - 0 ≤ startStamp t₀ c d (i + 1) ∧ startStamp t₀ c d (i + 1) ≤ t + 0
  match i, hl with
  | 0, hl =>
    simp only [startLbl, Action.setClock.injEq] at hl
    obtain ⟨-, rfl⟩ := hl
    simp [startStamp]
  | 2, hl | 4, hl =>
    simp only [startLbl] at hl
    split_ifs at hl
    simp only [Action.setClock.injEq] at hl
    obtain ⟨-, rfl⟩ := hl
    simp [startStamp]
  | 1, hl | 3, hl | 5, hl | 6, hl => simp [startLbl] at hl
  | k + 7, hl =>
    simp only [startLbl, Action.setClock.injEq] at hl
    obtain ⟨-, rfl⟩ := hl
    simp only [startStamp, sub_zero, add_zero]
    constructor <;> exact_mod_cast (by omega)

/-- Every tick and restart of that run is taken by the end of its reading. -/
theorem startRun_actsWithinSkew :
    ActsWithinSkew 0
      (startRun P start A v t₀ c d s₁ s₂ m hv later₁ after₁ moves₁ moves₂
        sends₂).toObservedRun := by
  intro i p t hl hc
  change startLbl v t₀ c d i = .tick p ∨ ∃ keep, startLbl v t₀ c d i = .restart p keep at hl
  change (startCfg P start A v t₀ c d s₁ s₂ m i).clock p = some t at hc
  change startStamp t₀ c d (i + 1) ≤ t + 0
  have f := startCfg_fields (P := P) (start := start) (A := A) (v := v) (s₁ := s₁) (s₂ := s₂)
    (m := m) later₁ after₁ i
  have hp : p = v := by
    by_contra ne
    rw [(f.2.2.2.1 p (Ne.symm ne)).2] at hc
    cases hc
  subst hp
  have hclock := f.2.2.2.2.2.1
  rw [hclock] at hc
  match i, hl, hc with
  | 0, hl, _ => simp [startLbl] at hl
  | k + 7, hl, _ => simp [startLbl] at hl
  | 2, hl, hc =>
    simp only [startLbl] at hl
    split_ifs at hl with moved
    · simp at hl
    · simp at hc
      subst hc
      simp only [startStamp, add_zero]
      exact_mod_cast (by omega : c ≤ t₀)
  | 4, hl, hc =>
    simp only [startLbl] at hl
    split_ifs at hl with moved
    · simp at hl
    · simp at hc
      subst hc
      simp only [startStamp, add_zero]
      exact_mod_cast (by omega : d + (0 - 2) ≤ c)
  | 1, _, hc | 3, _, hc | 5, _, hc | 6, _, hc =>
    simp at hc
    subst hc
    simp [startStamp]

/-- No reaction of that run is cut by a crash. -/
theorem startRun_noCrashDuring :
    NoCrashDuring
      (startRun P start A v t₀ c d s₁ s₂ m hv later₁ after₁ moves₁ moves₂
        sends₂).toObservedRun := by
  intro k p a j
  change startLbl v t₀ c d k ≠ _
  match k with
  | 0 | 1 | 3 | 5 | 6 => simp [startLbl]
  | 2 | 4 =>
    simp only [startLbl]
    split_ifs <;> simp
  | k + 7 => simp [startLbl]

/-- Only step 6 of that run puts an envelope on the wire. -/
theorem startRun_sent_new (later : t₀ ≤ c) (after : c ≤ d) {i : ℕ} {e : Envelope ν μ}
    (he : e ∈ (startCfg P start A v t₀ c d s₁ s₂ m (i + 1)).sent -
      (startCfg P start A v t₀ c d s₁ s₂ m i).sent) :
    i = 6 ∧ e = (⟨m, .all⟩ : Addressed ν μ).sign v := by
  have hsent := fun n => (startCfg_fields (P := P) (start := start) (A := A) (v := v)
    (s₁ := s₁) (s₂ := s₂) (m := m) later after n).2.2.2.2.1
  rw [hsent, hsent] at he
  by_cases six : i = 6
  · subst six
    simpa using he
  · exfalso
    by_cases low : i + 1 ≤ 6
    · simp [low, show i ≤ 6 by omega] at he
    · simp [low, show ¬ i ≤ 6 by omega] at he

/-- That run meets the delivery for every `GST`, `Δ` and `ΔW`: no tick follows the only send. -/
theorem startRun_delivery (GST Δ ΔW : ℕ) :
    Delivery (startRun P start A v t₀ c d s₁ s₂ m hv later₁ after₁ moves₁ moves₂ sends₂)
      GST Δ ΔW := by
  have ticks : ∀ k p, startLbl (μ := μ) v t₀ c d k = .tick p → k ≤ 6 := by
    intro k p hk
    match k, hk with
    | 0, hk | 1, hk => simp [startLbl] at hk
    | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ => omega
    | k + 7, hk => simp [startLbl] at hk
  refine ⟨?_, ?_⟩
  · intro k p hk i e ik _ _ due
    have k6 := ticks k p hk
    have i6 := (startRun_sent_new later₁ after₁ due.1).1
    omega
  · intro k p hk i e ik _ _ due _
    have k6 := ticks k p hk
    have i6 := (startRun_sent_new later₁ after₁ due.1).1
    omega

/-- At the two ticks at `d` of that run the restart is `ΔW` before, when `t₀ + ΔW ≤ d`. -/
theorem startRun_restartsBefore {ΔW : ℕ} (room : t₀ + ΔW ≤ d) {k : ℕ} (hk : k = 5 ∨ k = 6) :
    RestartsBefore (startRun P start A v t₀ c d s₁ s₂ m hv later₁ after₁ moves₁ moves₂ sends₂)
      0 ΔW k v := by
  intro l keep hl hr
  change startLbl v t₀ c d l = .restart v keep at hr
  change max (startStamp t₀ c d (l + 1)) ((0 : ℕ) : ℝ) + ΔW ≤ startStamp t₀ c d (k + 1)
  have hl1 : l = 1 := by
    match l, hr with
    | 1, _ => rfl
    | 0, hr | 3, hr | 5, hr | 6, hr => simp [startLbl] at hr
    | 2, hr | 4, hr =>
      simp only [startLbl] at hr
      split_ifs at hr
    | k + 7, hr => simp [startLbl] at hr
  subst hl1
  rcases hk with rfl | rfl <;> simp only [startStamp, Nat.cast_zero] <;>
    rw [max_eq_left (by positivity)] <;> exact_mod_cast (by omega)

/-- In that run, the validator comes online at step 1, at the reading `t₀`. -/
theorem startRun_comesOnlineAt :
    ComesOnlineAt (startRun P start A v t₀ c d s₁ s₂ m hv later₁ after₁ moves₁ moves₂ sends₂)
      v 1 t₀ := by
  have f := fun n => (startCfg_fields (P := P) (start := start) (A := A) (v := v) (s₁ := s₁)
    (s₂ := s₂) (m := m) later₁ after₁ n).2.2.2.2.2
  refine ⟨?_, ?_, ?_⟩
  · change (startCfg P start A v t₀ c d s₁ s₂ m 1).nodes v = none
    simp [(f 1).2]
  · change (startCfg P start A v t₀ c d s₁ s₂ m 2).nodes v ≠ none
    simp [(f 2).2]
  · change (startCfg P start A v t₀ c d s₁ s₂ m 1).clock v = some t₀
    simp [(f 1).1]

/-- At step 3 of that run, the validator ticks at the reading `c` from its start state to `s₁`. -/
theorem startRun_first :
    (startRun P start A v t₀ c d s₁ s₂ m hv later₁ after₁ moves₁ moves₂ sends₂).lbl 3 =
        .tick v ∧
      ((startRun P start A v t₀ c d s₁ s₂ m hv later₁ after₁ moves₁ moves₂ sends₂).cfg
        3).clock v = some c ∧
      ((startRun P start A v t₀ c d s₁ s₂ m hv later₁ after₁ moves₁ moves₂ sends₂).cfg
        3).nodes v = some ⟨⟨start v, ∅⟩, ⟨start v, ∅⟩⟩ ∧
      ((startRun P start A v t₀ c d s₁ s₂ m hv later₁ after₁ moves₁ moves₂ sends₂).cfg
        (3 + 1)).nodes v = some ⟨⟨s₁, ∅⟩, ⟨s₁, ∅⟩⟩ ∧
      ((startRun P start A v t₀ c d s₁ s₂ m hv later₁ after₁ moves₁ moves₂ sends₂).cfg
        (3 + 1)).clock v = some c := by
  have f := fun n => (startCfg_fields (P := P) (start := start) (A := A) (v := v) (s₁ := s₁)
    (s₂ := s₂) (m := m) later₁ after₁ n).2.2.2.2.2
  refine ⟨rfl, ?_, ?_, ?_, ?_⟩
  · change (startCfg P start A v t₀ c d s₁ s₂ m 3).clock v = some c
    simp [(f 3).1]
  · change (startCfg P start A v t₀ c d s₁ s₂ m 3).nodes v = _
    simp [(f 3).2]
  · change (startCfg P start A v t₀ c d s₁ s₂ m 4).nodes v = _
    simp [(f 4).2]
  · change (startCfg P start A v t₀ c d s₁ s₂ m 4).clock v = some c
    simp [(f 4).1]

/-- At step 6 of that run, the validator ticks at the reading `d` and puts `m` on the wire.

Its state there is `s₂`, with an empty record. -/
theorem startRun_send :
    (startRun P start A v t₀ c d s₁ s₂ m hv later₁ after₁ moves₁ moves₂ sends₂).lbl 6 =
        .tick v ∧
      (⟨m, .all⟩ : Addressed ν μ).sign v ∈
        ((startRun P start A v t₀ c d s₁ s₂ m hv later₁ after₁ moves₁ moves₂ sends₂).cfg
          (6 + 1)).sent -
        ((startRun P start A v t₀ c d s₁ s₂ m hv later₁ after₁ moves₁ moves₂ sends₂).cfg
          6).sent ∧
      ((startRun P start A v t₀ c d s₁ s₂ m hv later₁ after₁ moves₁ moves₂ sends₂).cfg
        6).clock v = some d ∧
      ((startRun P start A v t₀ c d s₁ s₂ m hv later₁ after₁ moves₁ moves₂ sends₂).cfg
        6).nodes v = some ⟨⟨s₂, ∅⟩, ⟨s₂, ∅⟩⟩ := by
  have f := fun n => startCfg_fields (P := P) (start := start) (A := A) (v := v) (s₁ := s₁)
    (s₂ := s₂) (m := m) later₁ after₁ n
  refine ⟨rfl, ?_, ?_, ?_⟩
  · change (⟨m, .all⟩ : Addressed ν μ).sign v ∈
      (startCfg P start A v t₀ c d s₁ s₂ m 7).sent - (startCfg P start A v t₀ c d s₁ s₂ m 6).sent
    simp [(f 7).2.2.2.2.1, (f 6).2.2.2.2.1]
  · change (startCfg P start A v t₀ c d s₁ s₂ m 6).clock v = some d
    simp [(f 6).2.2.2.2.2.1]
  · change (startCfg P start A v t₀ c d s₁ s₂ m 6).nodes v = _
    simp [(f 6).2.2.2.2.2.2]

end Generic

end EthLib.Consensus.Models.Network.Direct
