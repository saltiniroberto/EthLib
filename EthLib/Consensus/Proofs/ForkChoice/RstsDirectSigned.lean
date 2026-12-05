module

public import EthLib.Consensus.Proofs.ForkChoice.RstsDirectDuties
public import EthLib.Consensus.Proofs.ForkChoice.HonestEquivocators
import all EthLib.Consensus.Proofs.ForkChoice.VoteDelivery

/-!
# Proofs: the votes that honest validators sign, directly on the runs of the rsts framework

A validator is honest at a step where it is not corrupted.

Each theorem assumes that no envelope forges a statement of a validator honest at the send.

A statement is forged when its validator is not the sender and no earlier message carries it.

Those that read a validator's record of its own votes also assume that no crash cuts a reaction.

The time at which a validator signs is the reading of its own clock there.
-/

@[expose] public section

namespace EthLib.Consensus.Models.Network.Direct

open Base Uint64 Models Serialization.Ssz

/-! ## The steps that put an envelope on the wire -/

section AnyProtocol

variable {ν μ σ κ : Type} [DecidableEq ν] [DecidableEq μ] {P : Protocol ν μ σ κ} {start : ν → σ}

/-- A step puts an envelope on the wire only by a corrupted sender, or by a tick of its sender.

That tick may be cut by a crash after some of its effects. -/
theorem sender_of_sent_sub (x : Framework.RealStsMulticastMultisetLog.Exec (P.toRsts start))
    {i : ℕ} {e : Framework.RealStsMulticastMultisetLog.Envelope ν μ}
    (fresh : e ∈ (x.cfg (i + 1)).sent - (x.cfg i).sent) :
    e.sender ∈ (x.cfg i).adv ∨ x.lbl i = .tick e.sender ∨
      ∃ k, x.lbl i = .crashDuring e.sender .tick k := by
  refine (x.step i).elim
    (motive := fun a c c' => e ∈ c'.sent - c.sent → e.sender ∈ c.adv ∨ a = .tick e.sender ∨
      ∃ k, a = .crashDuring e.sender .tick k)
    ?setClock ?tick ?deliver ?deliverAdv ?corrupt ?crash ?crashDuring ?restart ?custom
    ?adversarial fresh
  case tick =>
    intro d v l t res _ _ _ _ _ he
    rw [Framework.RealStsMulticastMultisetLog.applyNodeStepResult_sent] at he
    exact .inr (.inl (by
      rw [(Framework.RealStsMulticastMultisetLog.mem_applyEffects_sent_sub v d _ he).1]))
  case deliver =>
    intro d v e' l t res _ _ _ _ _ _ hs he
    -- A delivery's reaction sends nothing.
    have hres : res = ⟨⟨l.st.state, insert e'.toSignedMsg.msg l.st.view⟩, []⟩ := hs
    subst hres
    rw [Framework.RealStsMulticastMultisetLog.applyNodeStepResult_sent] at he
    simp [Framework.RealStsMulticastMultisetLog.applyEffects] at he
  case crashDuring =>
    intro d v na k l t res _ _ _ hs he
    rw [Framework.RealStsMulticastMultisetLog.applyCrashDuring_sent] at he
    have he' : e ∈ (Framework.RealStsMulticastMultisetLog.applyEffects v (res.effects.take k)
        (na.prepare v d)).sent - (na.prepare v d).sent := by
      simpa using he
    obtain ⟨sender, sends⟩ :=
      Framework.RealStsMulticastMultisetLog.mem_applyEffects_sent_sub v _ _ he'
    cases na with
    | tick => exact .inr (.inr ⟨k, by rw [sender]⟩)
    | deliver e' =>
      -- A delivery's reaction sends nothing.
      have hres : res = ⟨⟨l.st.state, insert e'.toSignedMsg.msg l.st.view⟩, []⟩ := hs
      subst hres
      simp at sends
    | custom ev => exact ev.elim
  case custom =>
    intro d v ev _ _ _ _ _ _ _ _ _ _
    exact ev.elim
  case adversarial =>
    intro d v m recipients hv he
    have : e = { sender := v, msg := m, recipients := recipients } := by
      have he : e ∈ { sender := v, msg := m, recipients := recipients } ::ₘ d.sent - d.sent := he
      rw [← Multiset.singleton_add, Multiset.add_sub_cancel_right] at he
      simpa using he
    subst this
    exact .inl hv
  all_goals
    intros
    rename_i he
    simp [Framework.RealStsMulticastMultisetLog.Config.setNode] at he

/-- A completed tick that puts an envelope on the wire records its message in the sender's view.

The sender is known after the step, with that message in its own record. -/
theorem mem_record_of_tick (x : Framework.RealStsMulticastMultisetLog.Exec (P.toRsts start))
    {k : ℕ} {v : ν} (tick : x.lbl k = .tick v)
    {e : Framework.RealStsMulticastMultisetLog.Envelope ν μ}
    (fresh : e ∈ (x.cfg (k + 1)).sent - (x.cfg k).sent) :
    ∃ l, (x.cfg (k + 1)).nodes v = some l ∧ e.msg ∈ l.st.view := by
  have hstep := x.step k
  rw [tick] at hstep
  obtain ⟨-, l₀, t₀, res, hl, -, hres, hc⟩ := hstep
  have hl : (x.cfg k).nodes v = some l₀ := hl
  have hc : x.cfg (k + 1) =
      Framework.RealStsMulticastMultisetLog.applyNodeStepResult (P.toRsts start) v res (x.cfg k) :=
    hc
  rw [hc] at fresh ⊢
  rcases hres with rfl | ⟨s', -, rfl⟩ | ⟨m, -, rfl⟩
  · rw [applyNodeStepResult_nil _ _ _ _ l₀ hl] at fresh
    simp at fresh
  · rw [applyNodeStepResult_nil _ _ _ _ l₀ hl] at fresh
    simp at fresh
  · rw [applyNodeStepResult_send _ _ _ _ _ l₀ hl] at fresh ⊢
    have fresh : e ∈ (⟨m, .all⟩ : Framework.RealStsMulticastMultisetLog.Addressed ν μ).sign v ::ₘ
        (x.cfg k).sent - (x.cfg k).sent := fresh
    rw [← Multiset.singleton_add, Multiset.add_sub_cancel_right, Multiset.mem_singleton] at fresh
    subst fresh
    refine ⟨⟨⟨l₀.st.state, insert m l₀.st.view⟩,
      (P.toRsts start).persist ⟨l₀.st.state, insert m l₀.st.view⟩⟩, by simp, ?_⟩
    simp [Framework.RealStsMulticastMultisetLog.Addressed.sign]

/-- A validator known at a step and not corrupted at a later one is known there too. -/
theorem nodes_ne_none_of_not_mem_adv
    (x : Framework.RealStsMulticastMultisetLog.Exec (P.toRsts start)) {q : ν} {m n : ℕ}
    (le : m ≤ n) (known : (x.cfg m).nodes q ≠ none) (honest : q ∉ (x.cfg n).adv) :
    (x.cfg n).nodes q ≠ none := by
  -- From `m` on, the validator is known or corrupted.
  have keeps : ∀ i, m ≤ i → (x.cfg i).nodes q ≠ none ∨ q ∈ (x.cfg i).adv := by
    intro i hi
    induction i, hi using Nat.le_induction with
    | base => exact .inl known
    | succ i _ ih =>
      rcases ih with h | h
      · exact step_nodes_ne_none (x.step i) h
      · exact .inr ((x.step_at i).adv_subset h)
  exact (keeps n le).resolve_right honest

/-- A message on the wire after a step was on it before, or an envelope of the step carries it. -/
theorem mem_sentOf_succ (x : Framework.RealStsMulticastMultisetLog.Exec (P.toRsts start))
    {n : ℕ} {m : μ} (sent : m ∈ sentOf (x.cfg (n + 1))) :
    m ∈ sentOf (x.cfg n) ∨ ∃ e ∈ (x.cfg (n + 1)).sent - (x.cfg n).sent, e.msg = m := by
  obtain ⟨e, he, rfl⟩ := sent
  by_cases old : e ∈ (x.cfg n).sent
  · exact .inl ⟨e, old, rfl⟩
  refine .inr ⟨e, Multiset.count_pos.mp ?_, rfl⟩
  rw [Multiset.count_sub, Multiset.count_eq_zero.mpr old]
  simpa using Multiset.count_pos.mpr he

end AnyProtocol

/-! ## Honest validators that run the fork choice and vote, from the anchor store -/

section Honest

variable {config : Config} {checks : SignatureChecks} {sources : BlockSources preset fork}
  {anchorState : BeaconState preset fork} {anchorBlock : BeaconBlock preset fork}
  {assignment : Assignment preset} {genesisTimeMs : UInt64} {anchor : Store preset fork}

/-- A statement on the wire of a validator honest at the step was first sent at an earlier step.

That step is a tick of the validator, possibly cut by a crash.

The tick puts an envelope with the statement on the wire.

No message on the wire before that step carries the statement. -/
theorem exists_first_send_direct
    (x : Framework.RealStsMulticastMultisetLog.Exec
      (honestNode config checks sources anchorState anchorBlock assignment genesisTimeMs anchor))
    (unforgeable : UnforgeableOnRun x) :
    ∀ n (m : Message preset fork), m ∈ sentOf (x.cfg n) →
      ∀ s : ValidatorIndex × AttestationData,
      s ∈ statements config checks anchorState anchorBlock m →
      s.1 ∉ (x.cfg n).adv →
      ∃ k < n, ∃ e ∈ (x.cfg (k + 1)).sent - (x.cfg k).sent, e.sender = s.1 ∧
        s ∈ statements config checks anchorState anchorBlock e.msg ∧
        (x.lbl k = .tick s.1 ∨ ∃ j, x.lbl k = .crashDuring s.1 .tick j) ∧
        ∀ m' ∈ sentOf (x.cfg k), s ∉ statements config checks anchorState anchorBlock m'
  | 0 => by
    intro m sent
    obtain ⟨e, he, -⟩ := sent
    have empty : (x.cfg 0).sent = 0 := x.init.2.2.2
    rw [empty] at he
    simp at he
  | n + 1 => by
    intro m sent s signs honest
    have honestBefore : s.1 ∉ (x.cfg n).adv := fun h => honest ((x.step_at n).adv_subset h)
    by_cases old : ∃ m' ∈ sentOf (x.cfg n), s ∈ statements config checks anchorState anchorBlock m'
    · obtain ⟨m', sent', signs'⟩ := old
      obtain ⟨k, lt, rest⟩ :=
        exists_first_send_direct x unforgeable n m' sent' s signs' honestBefore
      exact ⟨k, Nat.lt_succ_of_lt lt, rest⟩
    push Not at old
    rcases mem_sentOf_succ x sent with before | ⟨e, fresh, rfl⟩
    · exact absurd signs (old m before)
    -- The sender of a new statement of an honest validator is that validator.
    have sender : e.sender = s.1 := by
      by_contra other
      obtain ⟨m', sent', signs'⟩ := unforgeable n e fresh s signs honestBefore (Ne.symm other)
      exact old m' sent' signs'
    rcases sender_of_sent_sub x fresh with corrupted | label
    · rw [sender] at corrupted
      exact absurd corrupted honestBefore
    · rw [sender] at label
      exact ⟨n, Nat.lt_succ_self n, e, fresh, sender, signs, label, old⟩

/-- A tick of a validator, possibly cut by a crash, sends only what the protocol allows it then.

It is known at that step, with a clock, and the message is one that its duty allows. -/
theorem honestSends_of_tick
    (x : Framework.RealStsMulticastMultisetLog.Exec
      (honestNode config checks sources anchorState anchorBlock assignment genesisTimeMs anchor))
    {k : ℕ} {v : ValidatorIndex}
    (label : x.lbl k = .tick v ∨ ∃ j, x.lbl k = .crashDuring v .tick j)
    {e : Framework.RealStsMulticastMultisetLog.Envelope ValidatorIndex (Message preset fork)}
    (fresh : e ∈ (x.cfg (k + 1)).sent - (x.cfg k).sent) :
    ∃ l t, (x.cfg k).nodes v = some l ∧ (x.cfg k).clock v = some t ∧
      HonestSends config checks sources anchorState anchorBlock assignment genesisTimeMs v t
        l.st.view l.st.state e.msg := by
  have hstep := x.step k
  rcases label with tick | ⟨j, crash⟩
  · rw [tick] at hstep
    obtain ⟨-, l, t, -, hl, ht, -, -⟩ := hstep
    exact ⟨l, t, hl, ht, (sends_at_clock x tick ht hl fresh).2⟩
  · rw [crash] at hstep
    obtain ⟨-, l, t, -, hl, ht, -, -⟩ := hstep
    have hl : (x.cfg k).nodes v = some l := hl
    have ht : (x.cfg k).clock v = some t := ht
    exact ⟨l, t, hl, ht, (sends_at_clock_of_crashDuring x crash ht hl fresh).2⟩

/-- A statement of a validator honest at a step, on the wire there, was allowed at an earlier step.

The validator may sign it at its own clock's reading there, with its record and its store. -/
theorem exists_maySign_of_signed_direct
    (x : Framework.RealStsMulticastMultisetLog.Exec
      (honestNode config checks sources anchorState anchorBlock assignment genesisTimeMs anchor))
    (unforgeable : UnforgeableOnRun x) {n : ℕ} {m : Message preset fork}
    (sent : m ∈ sentOf (x.cfg n)) {v : ValidatorIndex} {data : AttestationData}
    (signed : (v, data) ∈ statements config checks anchorState anchorBlock m)
    (honest : v ∉ (x.cfg n).adv) :
    ∃ k < n, ∃ l t, (x.cfg k).nodes v = some l ∧ (x.cfg k).clock v = some t ∧
      MaySign config checks sources anchorState anchorBlock assignment genesisTimeMs v t
        l.st.view l.st.state data := by
  obtain ⟨k, before, e, fresh, -, carries, label, first⟩ :=
    exists_first_send_direct x unforgeable n m sent (v, data) signed honest
  obtain ⟨l, t, known, clock, allowed⟩ := honestSends_of_tick x label fresh
  rcases allowed (v, data) carries rfl with ⟨earlier, seen, carried⟩ | duty
  · exact (first earlier (view_subset_sentOf x known seen) carried).elim
  · exact ⟨k, before, l, t, known, clock, duty⟩

/-- A statement of a validator honest at a step, on the wire after it, was on the wire before.

Otherwise the validator may sign it at that step.

It may sign it at its own clock's reading at the step, with its record and its store. -/
private theorem sent_or_maySign_direct
    (x : Framework.RealStsMulticastMultisetLog.Exec
      (honestNode config checks sources anchorState anchorBlock assignment genesisTimeMs anchor))
    (unforgeable : UnforgeableOnRun x) (n : ℕ) {v : ValidatorIndex}
    (honest : v ∉ (x.cfg n).adv) {m : Message preset fork} (sent : m ∈ sentOf (x.cfg (n + 1)))
    {d : AttestationData} (signs : (v, d) ∈ statements config checks anchorState anchorBlock m) :
    (∃ m' ∈ sentOf (x.cfg n), (v, d) ∈ statements config checks anchorState anchorBlock m') ∨
      ∃ l t, (x.cfg n).nodes v = some l ∧ (x.cfg n).clock v = some t ∧
        MaySign config checks sources anchorState anchorBlock assignment genesisTimeMs v t
          l.st.view l.st.state d := by
  by_cases old :
      ∃ m' ∈ sentOf (x.cfg n), (v, d) ∈ statements config checks anchorState anchorBlock m'
  · exact .inl old
  rcases mem_sentOf_succ x sent with before | ⟨e, fresh, rfl⟩
  · exact .inl ⟨m, before, signs⟩
  -- The sender of a new statement of an honest validator is that validator.
  have sender : e.sender = v := by
    by_contra other
    exact old (unforgeable n e fresh (v, d) signs honest (Ne.symm other))
  rcases sender_of_sent_sub x fresh with corrupted | label
  · rw [sender] at corrupted
    exact absurd corrupted honest
  rw [sender] at label
  obtain ⟨l, t, known, clock, allowed⟩ := honestSends_of_tick x label fresh
  rcases allowed (v, d) signs rfl with ⟨m', seen, carried⟩ | may
  · exact .inl ⟨m', view_subset_sentOf x known seen, carried⟩
  · exact .inr ⟨l, t, known, clock, may⟩

/-- A statement of a validator honest at a step, on the wire there, is in a message of its record.

The validator is known there. -/
private theorem signed_mem_record_direct
    (x : Framework.RealStsMulticastMultisetLog.Exec
      (honestNode config checks sources anchorState anchorBlock assignment genesisTimeMs anchor))
    (unforgeable : UnforgeableOnRun x)
    (noCut : Framework.RealStsMulticastMultisetLog.NoCrashDuring x.toObservedRun)
    {n : ℕ} {m : Message preset fork} (sent : m ∈ sentOf (x.cfg n)) {v : ValidatorIndex}
    {d : AttestationData} (signs : (v, d) ∈ statements config checks anchorState anchorBlock m)
    (honest : v ∉ (x.cfg n).adv) :
    ∃ l, (x.cfg n).nodes v = some l ∧
      ∃ m' ∈ l.st.view, (v, d) ∈ statements config checks anchorState anchorBlock m' := by
  obtain ⟨k, before, e, fresh, -, carries, label, -⟩ :=
    exists_first_send_direct x unforgeable n m sent (v, d) signs honest
  -- No crash cuts a reaction, so the step is a completed tick of the validator.
  have tick : x.lbl k = .tick v := by
    rcases label with tick | ⟨j, crash⟩
    · exact tick
    · exact absurd crash (noCut k v .tick j)
  obtain ⟨l', known', recorded⟩ := mem_record_of_tick x tick fresh
  -- The validator stays known while it is not corrupted, and its record only grows.
  obtain ⟨l, known⟩ := Option.ne_none_iff_exists'.mp
    (nodes_ne_none_of_not_mem_adv x before (by simp [known']) honest)
  exact ⟨l, known, e.msg, view_mono_of_nodes x before known' known recorded, carries⟩

/-- An honest validator's votes on the wire are not slashable together.

The validator is honest at the step where the votes are on the wire.

No crash may cut a reaction, and slots must last a positive time. -/
theorem isSlashableAttestationData_honest_direct
    (x : Framework.RealStsMulticastMultisetLog.Exec
      (honestNode config checks sources anchorState anchorBlock assignment genesisTimeMs anchor))
    (unforgeable : UnforgeableOnRun x)
    (noCut : Framework.RealStsMulticastMultisetLog.NoCrashDuring x.toObservedRun)
    (slots : 0 < config.SLOT_DURATION_MS) (n : ℕ) {v : ValidatorIndex}
    (honest : v ∉ (x.cfg n).adv) {m₁ m₂ : Message preset fork}
    (sent₁ : m₁ ∈ sentOf (x.cfg n)) (sent₂ : m₂ ∈ sentOf (x.cfg n)) {d₁ d₂ : AttestationData}
    (signs₁ : (v, d₁) ∈ statements config checks anchorState anchorBlock m₁)
    (signs₂ : (v, d₂) ∈ statements config checks anchorState anchorBlock m₂) :
    isSlashableAttestationData d₁ d₂ = false := by
  -- A vote of the validator in a message on the wire.
  let Sent : ℕ → AttestationData → Prop := fun n d =>
    ∃ m ∈ sentOf (x.cfg n), (v, d) ∈ statements config checks anchorState anchorBlock m
  suffices all : ∀ n, v ∉ (x.cfg n).adv → ∀ d₁ d₂, Sent n d₁ → Sent n d₂ →
      isSlashableAttestationData d₁ d₂ = false from
    all n honest d₁ d₂ ⟨m₁, sent₁, signs₁⟩ ⟨m₂, sent₂, signs₂⟩
  intro n
  induction n with
  | zero =>
    rintro - d₁ - ⟨m, ⟨e, he, -⟩, -⟩ -
    have empty : (x.cfg 0).sent = 0 := x.init.2.2.2
    rw [empty] at he
    simp at he
  | succ n ih =>
    rintro honest d₁ d₂ ⟨m₁, sent₁, signs₁⟩ ⟨m₂, sent₂, signs₂⟩
    have honestBefore : v ∉ (x.cfg n).adv := fun h => honest ((x.step_at n).adv_subset h)
    -- A vote sent before is in a message of the validator's record, which only grows.
    have inRecord : ∀ d, Sent n d → ∃ l, (x.cfg n).nodes v = some l ∧
        ∃ m ∈ l.st.view, (v, d) ∈ statements config checks anchorState anchorBlock m :=
      fun d ⟨m, sent, signs⟩ => signed_mem_record_direct x unforgeable noCut sent signs honestBefore
    -- A statement of an honest validator in a sent message first came from that validator itself.
    rcases sent_or_maySign_direct x unforgeable n honestBefore sent₁ signs₁ with old₁ | new₁ <;>
      rcases sent_or_maySign_direct x unforgeable n honestBefore sent₂ signs₂ with old₂ | new₂
    · exact ih honestBefore d₁ d₂ old₁ old₂
    · -- Before a new vote, the validator checks it against each vote of its own in its record.
      obtain ⟨l, known, m, member, has⟩ := inRecord d₁ old₁
      obtain ⟨l₂, t₂, known₂, -, may₂⟩ := new₂
      rw [known, Option.some.injEq] at known₂
      subst known₂
      exact (may₂.choose_spec.2.2.2.2.2 m member _ has rfl).1
    · obtain ⟨l, known, m, member, has⟩ := inRecord d₂ old₂
      obtain ⟨l₁, t₁, known₁, -, may₁⟩ := new₁
      rw [known, Option.some.injEq] at known₁
      subst known₁
      exact (may₁.choose_spec.2.2.2.2.2 m member _ has rfl).2
    · -- Two votes the validator may sign at one reading are equal, when slots last a positive time.
      obtain ⟨l₁, t₁, known₁, clock₁, may₁⟩ := new₁
      obtain ⟨l₂, t₂, known₂, clock₂, may₂⟩ := new₂
      rw [known₁, Option.some.injEq] at known₂
      subst known₂
      rw [clock₁, Option.some.injEq] at clock₂
      subst clock₂
      rw [MaySign.eq slots may₁ may₂]
      exact isSlashableAttestationData_self d₂

/-- Each validator that an honest store lists as an equivocator is corrupted at that step.

The anchor store must list no equivocator, and no crash may cut a reaction.

Slots must last a positive time. -/
theorem equivocatingIndices_honest_direct
    (x : Framework.RealStsMulticastMultisetLog.Exec
      (honestNode config checks sources anchorState anchorBlock assignment genesisTimeMs anchor))
    (unforgeable : UnforgeableOnRun x)
    (noCut : Framework.RealStsMulticastMultisetLog.NoCrashDuring x.toObservedRun)
    (slots : 0 < config.SLOT_DURATION_MS) (start : ∀ v, v ∉ anchor.equivocatingIndices) (n : ℕ)
    {u : ValidatorIndex} {l : Framework.RealStsMulticastMultisetLog.Local _ _ _}
    (receiver : (x.cfg n).nodes u = some l) :
    ∀ v ∈ l.st.state.equivocatingIndices, v ∈ (x.cfg n).adv := by
  -- The validator came online from the anchor store, and is known from then on.
  obtain ⟨first, firstLe, l₀, isKnownFirst, started⟩ := exists_start_of_nodes x n u l receiver
  suffices listed : ∀ j, first ≤ j → j ≤ n → ∀ lj, (x.cfg j).nodes u = some lj →
      ∀ v ∈ lj.st.state.equivocatingIndices, v ∈ (x.cfg j).adv from
    listed n firstLe le_rfl l receiver
  intro j low
  induction j, low using Nat.le_induction with
  | base =>
    intro _ lj isKnownAt v member
    rw [isKnownFirst, Option.some.injEq] at isKnownAt
    subst isKnownAt
    rw [started] at member
    exact absurd member (start v)
  | succ j low ih =>
    intro bound l₁ isKnownNext v member
    obtain ⟨lj, isKnownAt⟩ := Option.ne_none_iff_exists'.mp
      (nodes_ne_none_between x (q := u) (n := n) low (by omega) (by simp [isKnownFirst])
        (by simp [receiver]))
    have grows : (x.cfg j).adv ⊆ (x.cfg (j + 1)).adv := (x.step_at j).adv_subset
    rcases state_eq_or_moves_of_view x isKnownAt isKnownNext with same | ⟨time, moved⟩
    · rw [same] at member
      exact grows (ih (by omega) lj isKnownAt v member)
    -- A store adds a validator to its equivocators only from an attester slashing it accepts.
    --
    -- That slashing holds two votes of the validator, which can be slashed together.
    --
    -- It comes as a message or inside a block, and in both cases from the store's record.
    change Handles config checks sources _ _ _ _ at moved
    rcases Handles.mem_equivocatingIndices (anchorState := anchorState)
      (anchorBlock := anchorBlock) moved member with
      old | ⟨m, mem, first, second, one, two, slash⟩
    · exact grows (ih (by omega) lj isKnownAt v old)
    · by_contra honest
      have honestBefore : v ∉ (x.cfg j).adv := fun h => honest (grows h)
      have sent := view_subset_sentOf x isKnownAt mem
      rw [isSlashableAttestationData_honest_direct x unforgeable noCut slots j honestBefore sent
        sent one two] at slash
      exact Bool.false_ne_true slash

/-- Votes of a validator for one target epoch, on the wire, carry the same attestation data.

The validator is honest at each step where one of the votes is read on the wire.

No crash may cut a reaction, and slots must last a positive time. -/
theorem data_eq_of_signed_of_target_epoch_direct
    (x : Framework.RealStsMulticastMultisetLog.Exec
      (honestNode config checks sources anchorState anchorBlock assignment genesisTimeMs anchor))
    (unforgeable : UnforgeableOnRun x)
    (noCut : Framework.RealStsMulticastMultisetLog.NoCrashDuring x.toObservedRun)
    (slots : 0 < config.SLOT_DURATION_MS)
    {n k : ℕ} {first second : Message preset fork} (sentFirst : first ∈ sentOf (x.cfg n))
    (sentSecond : second ∈ sentOf (x.cfg k)) {v : ValidatorIndex} {data other : AttestationData}
    (signedFirst : (v, data) ∈ statements config checks anchorState anchorBlock first)
    (signedSecond : (v, other) ∈ statements config checks anchorState anchorBlock second)
    (honest : v ∉ (x.cfg n).adv) (honestSecond : v ∉ (x.cfg k).adv)
    (epoch : data.target.epoch = other.target.epoch) : data = other := by
  -- The validator is honest at the later of the two steps.
  have honestLater : v ∉ (x.cfg (max n k)).adv := by
    rcases le_total n k with le | le
    · rw [max_eq_right le]
      exact honestSecond
    · rw [max_eq_left le]
      exact honest
  have nonslashable := isSlashableAttestationData_honest_direct x unforgeable noCut slots (max n k)
    honestLater (sentOf_mono x (Nat.le_max_left n k) sentFirst)
    (sentOf_mono x (Nat.le_max_right n k) sentSecond) signedFirst signedSecond
  by_contra different
  simp [isSlashableAttestationData, different, epoch] at nonslashable

/-- A latest vote at or above a signed vote's rank cannot come from an older slot.

The validator is honest at each step where one of the votes is read on the wire.

No crash may cut a reaction, and slots must last a positive time. -/
theorem latest_slot_floor_of_signed_rank_direct
    (x : Framework.RealStsMulticastMultisetLog.Exec
      (honestNode config checks sources anchorState anchorBlock assignment genesisTimeMs anchor))
    (unforgeable : UnforgeableOnRun x)
    (noCut : Framework.RealStsMulticastMultisetLog.NoCrashDuring x.toObservedRun)
    (slots : 0 < config.SLOT_DURATION_MS) (preGloas : fork < .glamsterdam)
    {v : ValidatorIndex} {n k : ℕ} (honest : v ∉ (x.cfg n).adv)
    (honestOther : v ∉ (x.cfg k).adv)
    {message other : Message preset fork}
    (sent : message ∈ sentOf (x.cfg n)) (sentOther : other ∈ sentOf (x.cfg k))
    {data : AttestationData} {attestation : Attestation preset fork}
    (signed : (v, data) ∈ statements config checks anchorState anchorBlock message)
    (signedOther : (v, attestation.data) ∈
      statements config checks anchorState anchorBlock other)
    {store : Store preset fork} (origin : store.VoteOrigin config v attestation)
    (epoch : data.target.epoch = computeEpochAtSlot preset data.slot)
    (rank : (LatestMessage.ofAttestation (fork := fork) attestation).rank ≥ data.target.epoch)
    {slot : Slot} (floor : slot ≤ data.slot) : slot ≤ attestation.data.slot := by
  have notGloas : ¬ .glamsterdam ≤ fork := Nat.not_le_of_lt preGloas
  have targetLe : data.target.epoch ≤ attestation.data.target.epoch := by
    simpa [LatestMessage.rank, LatestMessage.ofAttestation, notGloas] using rank
  by_cases same : data.target.epoch = attestation.data.target.epoch
  · have dataEq := data_eq_of_signed_of_target_epoch_direct x unforgeable noCut slots sent
      sentOther signed signedOther honest honestOther same
    exact dataEq ▸ floor
  · have targetLt := UInt64.lt_of_le_of_ne targetLe same
    have slotLe : data.slot ≤ attestation.data.slot := by
      by_contra h
      have reversed := Nat.div_le_div_right (c := preset.SLOTS_PER_EPOCH.toNat)
        (UInt64.le_iff_toNat_le.mp (UInt64.le_of_lt (UInt64.not_le.mp h)))
      rw [epoch, origin.targetEpoch] at targetLt
      have strict := UInt64.lt_iff_toNat_lt.mp targetLt
      simp only [computeEpochAtSlot, UInt64.toNat_div] at strict
      omega
    exact UInt64.le_trans floor slotLe

/-- A receiver's latest vote of an honest voter, at or above its duty vote's rank, is no older.

It bounds each vote of the voter signed in the receiver's record with that latest message.

The voter is honest at the receiver's step, and no crash may cut a reaction. -/
theorem VoteAt.slot_le_of_latest_rank_direct
    {x : Framework.RealStsMulticastMultisetLog.Exec
      (honestNode config checks sources anchorState anchorBlock assignment genesisTimeMs anchor)}
    (unforgeable : UnforgeableOnRun x)
    (noCut : Framework.RealStsMulticastMultisetLog.NoCrashDuring x.toObservedRun)
    (slots : 0 < config.SLOT_DURATION_MS)
    (anchored : getForkchoiceStore config anchorState anchorBlock = .ok anchor)
    {v w : ValidatorIndex} {slot : Slot} {committee : CommitteeIndex} {deadline n : ℕ}
    {l : Framework.RealStsMulticastMultisetLog.Local _ _ _}
    {attestation : Attestation preset fork} {indexed : IndexedAttestation preset fork}
    (vote : VoteAt x v slot committee deadline n l attestation indexed)
    (dataSlot : attestation.data.slot = slot)
    (dataEpoch : attestation.data.target.epoch = computeEpochAtSlot preset slot) {k : ℕ}
    {lw : Framework.RealStsMulticastMultisetLog.Local _ _ _}
    (receiverKnown : (x.cfg k).nodes w = some lw) (honest : v ∉ (x.cfg k).adv)
    {message : LatestMessage fork}
    (latest : lw.st.state.latestMessages[v]? = some message)
    (rank : (LatestMessage.ofAttestation attestation).rank ≤ message.rank)
    {other : Attestation preset fork} {signedIn : Message preset fork}
    (seen : signedIn ∈ lw.st.view)
    (signed : (v, other.data) ∈ statements config checks anchorState anchorBlock signedIn)
    (latestEq : message = LatestMessage.ofAttestation other) : slot ≤ other.data.slot := by
  by_cases gloas : .glamsterdam ≤ fork
  · -- From Gloas the latest vote ranks by its slot, at least the duty slot.
    rw [latestEq, LatestMessage.ofAttestation_rank_of_gloas gloas,
      LatestMessage.ofAttestation_rank_of_gloas gloas, dataSlot] at rank
    exact rank
  have preGloas : fork < .glamsterdam := Nat.lt_of_not_le gloas
  rw [LatestMessage.ofAttestation_rank_of_lt preGloas] at rank
  obtain ⟨origin, originIn, originSeen, originEq, originSigned, originVote⟩ :=
    exists_signed_origin_of_latestMessages_direct x anchored receiverKnown latest
  -- The two signed votes share the target epoch of the latest vote, so they carry one data.
  have sameData := data_eq_of_signed_of_target_epoch_direct x unforgeable noCut slots
    (view_subset_sentOf x receiverKnown originSeen) (view_subset_sentOf x receiverKnown seen)
    originSigned signed honest honest (by
      have both := originEq.symm.trans latestEq
      have ranks := congrArg LatestMessage.rank both
      rw [LatestMessage.ofAttestation_rank_of_lt preGloas,
        LatestMessage.ofAttestation_rank_of_lt preGloas] at ranks
      exact ranks)
  -- The duty vote is on the wire after its step, in a message that signs its own data.
  obtain ⟨dutySent, dutySigned⟩ := vote.signed_sent_direct anchored
  -- The voter is honest after its own tick, since it is known before it.
  have honestAfter : v ∉ (x.cfg (n + 1)).adv := by
    have kept : (x.cfg (n + 1)).adv = (x.cfg n).adv :=
      (x.step_at n).adv_eq (by rw [vote.tick]; intro q; simp)
    rw [kept]
    intro corrupted
    have none : (x.cfg n).nodes v = none := x.getElem_eq_none_of_mem_adv n v corrupted
    rw [vote.known] at none
    cases none
  have floor := latest_slot_floor_of_signed_rank_direct x unforgeable noCut slots preGloas
    honestAfter honest dutySent (view_subset_sentOf x receiverKnown originSeen) dutySigned
    originSigned originVote (by rw [dataEpoch, dataSlot]) (by rw [← originEq]; exact rank)
    (UInt64.le_of_eq dataSlot.symm)
  rwa [sameData] at floor

end Honest

end EthLib.Consensus.Models.Network.Direct
