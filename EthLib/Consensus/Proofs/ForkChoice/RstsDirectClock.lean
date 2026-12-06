module

public import EthLib.Consensus.Proofs.ForkChoice.RstsNodes
public import EthLib.Consensus.Proofs.Models.Network.RstsMap
public import EthLib.Consensus.Proofs.ForkChoice.Network

/-!
# Proofs: the time of a store and its validator's clock, directly on the runs of the rsts framework

The time of a validator's store is the time of its start store, or a reading of its own clock.

It holds on every run, with crashes, crashes during a reaction, restarts and corruptions.

No theorem takes a condition on runs.
-/

@[expose] public section

namespace EthLib.Consensus.Models.Network.Direct

open Base Uint64 Models Serialization.Ssz

variable {preset : Preset} {fork : Fork}

variable {ν κ : Type} [DecidableEq ν] {config : Config} {checks : SignatureChecks}
  {sources : BlockSources preset fork} {signed : Message preset fork → Set (ν × κ)}
  {sends : ν → ℕ → Set (Message preset fork) → Store preset fork → Message preset fork → Prop}
  {initial : ν → Store preset fork}

/-- A known store's time is its start store's time, or a reading of its validator's clock.

That reading is the clock's at an earlier tick of the validator.

The move of that tick ran the store's own tick at the reading. -/
theorem timeMs_start_or_tick_direct
    (x : Framework.RealStsMulticastMultisetLog.Exec
      ((forkChoice config checks sources signed sends).toRsts initial))
    {v : ν} {n : ℕ} {l : Framework.RealStsMulticastMultisetLog.Local _ _ _}
    (isKnown : (x.cfg n).nodes v = some l) :
    l.st.state.timeMs = (initial v).timeMs ∨
      ∃ i < n, ∃ t lᵢ lᵢ', x.lbl i = .tick v ∧ (x.cfg i).nodes v = some lᵢ ∧
        (x.cfg (i + 1)).nodes v = some lᵢ' ∧ (x.cfg i).clock v = some t ∧
        lᵢ.st.state.onTick config t.toUInt64 = .ok lᵢ'.st.state ∧ l.st.state.timeMs.toNat = t := by
  -- A move keeps the store's time, or is a tick that sets it to the reading of the move.
  have tickOrSame {time : ℕ} {view} {s s' : Store preset fork}
      (h : Handles config checks sources time view s s') :
      s'.timeMs = s.timeMs ∨ s.onTick config time.toUInt64 = .ok s' ∧ s'.timeMs.toNat = time := by
    cases h with
    | tick _ fits ticked =>
      refine .inr ⟨ticked, ?_⟩
      rw [(Store.onTick_frame ticked).1]
      exact UInt64.toNat_ofNat_of_lt' fits
    | block _ h => exact .inl (Store.onBlock_sameClock h).1
    | blockAttestation _ _ _ _ h => exact .inl (Store.onAttestation_sameClock h).1
    | blockAttesterSlashing _ _ _ _ h => exact .inl (Store.onAttesterSlashing_sameClock h).1
    | attestation _ h => exact .inl (Store.onAttestation_sameClock h).1
    | attesterSlashing _ h => exact .inl (Store.onAttesterSlashing_sameClock h).1
    | payloadAttestation _ h => exact .inl (Store.onPayloadAttestationMessage_sameClock h).1
    | envelope _ h => exact .inl (Store.onExecutionPayloadEnvelope_sameClock h).1
    | inclusionList _ h => exact .inl (Store.onInclusionList_sameClock h).1
  obtain ⟨m, hm, l₀, h₀, first⟩ := exists_start_of_nodes x n v l isKnown
  -- From the step with the start store on, each store's time is the start's or a tick's reading.
  have key : ∀ j, m ≤ j → j ≤ n → ∀ lj, (x.cfg j).nodes v = some lj →
      lj.st.state.timeMs = (initial v).timeMs ∨
        ∃ i < j, ∃ t lᵢ lᵢ', x.lbl i = .tick v ∧ (x.cfg i).nodes v = some lᵢ ∧
          (x.cfg (i + 1)).nodes v = some lᵢ' ∧ (x.cfg i).clock v = some t ∧
          lᵢ.st.state.onTick config t.toUInt64 = .ok lᵢ'.st.state ∧
          lj.st.state.timeMs.toNat = t := by
    intro j hmj
    induction j, hmj using Nat.le_induction with
    | base =>
      intro _ lj hlj
      rw [h₀] at hlj
      cases hlj
      exact .inl (by rw [first])
    | succ j hmj ih =>
      intro hjn lj hlj
      obtain ⟨lk, hlk⟩ := Option.ne_none_iff_exists'.mp
        (nodes_ne_none_between x (q := v) hmj (Nat.le_of_succ_le hjn) (by simp [h₀])
          (by simp [isKnown]))
      have earlier := ih (Nat.le_of_succ_le hjn) lk hlk
      -- A step that keeps the store's time keeps what the step before it gives.
      have keep (same : lj.st.state.timeMs = lk.st.state.timeMs) :
          lj.st.state.timeMs = (initial v).timeMs ∨
            ∃ i < j + 1, ∃ t lᵢ lᵢ', x.lbl i = .tick v ∧ (x.cfg i).nodes v = some lᵢ ∧
              (x.cfg (i + 1)).nodes v = some lᵢ' ∧ (x.cfg i).clock v = some t ∧
              lᵢ.st.state.onTick config t.toUInt64 = .ok lᵢ'.st.state ∧
              lj.st.state.timeMs.toNat = t := by
        rw [same]
        rcases earlier with h | ⟨i, hi, rest⟩
        · exact .inl h
        · exact .inr ⟨i, Nat.lt_succ_of_lt hi, rest⟩
      rcases state_eq_or_ticks_at_clock x hlk hlj with same | ⟨tick, t, hclock, moved⟩
      · exact keep (by rw [same])
      · rcases tickOrSame moved with same | ⟨ticked, time⟩
        · exact keep same
        · exact .inr ⟨j, Nat.lt_succ_self j, t, lk, lj, tick, hlk, hlj, hclock, ticked, time⟩
  exact key n hm le_rfl l isKnown

/-- A move of a store at a time with a view is a move with any larger view.

Each move other than a tick reads its view only through one of its messages. -/
theorem Handles.mono_view {time : ℕ} {view view' : Set (Message preset fork)}
    {store after : Store preset fork} (sub : view ⊆ view')
    (moved : Handles config checks sources time view store after) :
    Handles config checks sources time view' store after := by
  cases moved with
  | tick fits small ticked => exact .tick fits small ticked
  | block mem handled => exact .block (sub mem) handled
  | blockAttestation mem rooted holds carried handled =>
    exact .blockAttestation (sub mem) rooted holds carried handled
  | blockAttesterSlashing mem rooted holds carried handled =>
    exact .blockAttesterSlashing (sub mem) rooted holds carried handled
  | attestation mem handled => exact .attestation (sub mem) handled
  | attesterSlashing mem handled => exact .attesterSlashing (sub mem) handled
  | payloadAttestation mem handled => exact .payloadAttestation (sub mem) handled
  | envelope mem handled => exact .envelope (sub mem) handled
  | inclusionList mem handled => exact .inclusionList (sub mem) handled

/-- A store up to date at a time with a view is up to date at that time with any smaller view. -/
theorem UpToDate.of_view_subset {time : ℕ} {view view' : Set (Message preset fork)}
    {store : Store preset fork} (sub : view ⊆ view')
    (upToDate : UpToDate config checks sources time view' store) :
    UpToDate config checks sources time view store :=
  ⟨upToDate.1, fun after moved => upToDate.2 after (Handles.mono_view sub moved)⟩

/-- A store up to date at its clock's reading was up to date at it right after its last tick.

The reading must be later than the time of the validator's start store.

That tick is the validator's last before the step, and leaves the same store at the same reading.

The validator's record of its view right after that tick is within its record at the step. -/
theorem upToDate_at_last_tick_direct
    (x : Framework.RealStsMulticastMultisetLog.Exec
      ((forkChoice config checks sources signed sends).toRsts initial))
    {i : ℕ} {a : ν} {l : Framework.RealStsMulticastMultisetLog.Local _ _ _} {t : ℕ}
    (isKnown : (x.cfg i).nodes a = some l) (clock : (x.cfg i).clock a = some t)
    (afterStart : (initial a).timeMs.toNat < t)
    (upToDate : UpToDate config checks sources t l.st.view l.st.state) :
    ∃ m < i, x.lbl m = .tick a ∧ (∀ j, m < j → j < i → x.lbl j ≠ .tick a) ∧
      ∃ l', (x.cfg (m + 1)).nodes a = some l' ∧ (x.cfg (m + 1)).clock a = some t ∧
        l'.st.state = l.st.state ∧ l'.st.view ⊆ l.st.view ∧
        UpToDate config checks sources t l'.st.view l'.st.state := by
  -- The store's time is the reading `t`, so it is not the start store's: a tick read it.
  have timeEq : l.st.state.timeMs.toNat = t := upToDate.1
  obtain ⟨i', earlier, t', -, -, tick', -, -, clock', -, read⟩ : ∃ i' < i, ∃ t' lᵢ lᵢ',
      x.lbl i' = .tick a ∧ (x.cfg i').nodes a = some lᵢ ∧ (x.cfg (i' + 1)).nodes a = some lᵢ' ∧
      (x.cfg i').clock a = some t' ∧ lᵢ.st.state.onTick config t'.toUInt64 = .ok lᵢ'.st.state ∧
      l.st.state.timeMs.toNat = t' := by
    rcases timeMs_start_or_tick_direct x isKnown with atStart | ticked
    · rw [atStart] at timeEq
      omega
    · exact ticked
  -- The last tick of the validator before the step is no earlier than that tick.
  rcases start_or_last_tick x isKnown with ⟨-, noTick⟩ | ⟨m, mi, tick, last, l', hl', same, sub,
      clockEq⟩
  · exact absurd tick' (noTick i' earlier)
  have later : i' ≤ m := by
    by_contra before
    exact last i' (Nat.lt_of_not_le before) earlier tick'
  -- The clock reads `t` at that tick: at least `t'` from the first tick, at most `t` up to `i`.
  obtain ⟨s, clockS⟩ := clock_of_known x (i := m + 1) (q := a) (by simp [hl'])
  have atLeast : t' ≤ s := own_clock_mono x clock' (clockEq.symm.trans clockS) later
  have atMost : s ≤ t := own_clock_mono x clockS clock mi
  have reads : s = t := by omega
  subst reads
  refine ⟨m, mi, tick, last, l', hl', clockS, same, sub, ?_⟩
  -- The same store, with a smaller record of its view.
  rw [same]
  exact UpToDate.of_view_subset sub upToDate

end EthLib.Consensus.Models.Network.Direct
