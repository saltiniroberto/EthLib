module

public import EthLib.Consensus.Proofs.ForkChoice.RstsDirectTime
public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.HistoricalStatements
public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.QuorumReserve

/-!
# Proofs: the conditions of the fast confirmation rule, read on the runs of the rsts framework

These are the run conditions and the counts of honest stake that the fast confirmation rule reads.

A validator's time is the reading of its own clock at the step where its state is read.

Where only the wire is read at a step, its time is the real time of that step.

A validator whose state is read at a step is honest there when its state is known there.

A counted validator or a signer is honest at a step when not corrupted, or up throughout a window.
-/

@[expose] public section

namespace EthLib.Consensus.Models.Network.Direct

open Base Uint64 Models Serialization.Ssz

variable {preset : Preset} {fork : Fork}

variable {config : Config} {checks : SignatureChecks} {sources : BlockSources preset fork}
  {anchorState : BeaconState preset fork} {anchorBlock : BeaconBlock preset fork}
  {assignment : Assignment preset} {genesisTimeMs : UInt64} {anchor : Store preset fork}

/-! ## Validators up and honest throughout a window -/

/-- The validators up and honest throughout a window of real time, from `first` to `last`.

Each is known, not crashed and not corrupted in every configuration in force in the window.

The two ends are clock readings in milliseconds, taken as real times. -/
def UpHonest
    (x : Framework.RealStsMulticastMultisetLog.Exec
      (honestNode config checks sources anchorState anchorBlock assignment genesisTimeMs anchor))
    (first last : ℕ) : Set ValidatorIndex :=
  {v | Framework.RealStsMulticastMultisetLog.UpAndHonestThroughout x.toObservedRun
    (first : ℝ) (last : ℝ) v}

/-- A validator up and honest throughout a window is not corrupted at a step that the window meets.

The step is taken at the window's start or later, and entered by its end. -/
theorem UpHonest.not_adv_of_le
    {x : Framework.RealStsMulticastMultisetLog.Exec
      (honestNode config checks sources anchorState anchorBlock assignment genesisTimeMs anchor)}
    {first last k : ℕ} {v : ValidatorIndex} (mem : v ∈ UpHonest x first last)
    (started : (first : ℝ) ≤ x.stamp (k + 1)) (ended : x.stamp k ≤ last) :
    v ∉ (x.cfg k).adv :=
  (mem k started ended).2.2

/-- A validator up and honest throughout a window is not corrupted at a step entered by its end.

The window's start is at most its end; corruption is never undone. -/
theorem UpHonest.not_adv
    {x : Framework.RealStsMulticastMultisetLog.Exec
      (honestNode config checks sources anchorState anchorBlock assignment genesisTimeMs anchor)}
    {first last k : ℕ} {v : ValidatorIndex} (mem : v ∈ UpHonest x first last)
    (ordered : first ≤ last) (ended : x.stamp k ≤ last) : v ∉ (x.cfg k).adv := by
  by_cases started : (first : ℝ) ≤ x.stamp (k + 1)
  · exact UpHonest.not_adv_of_le mem started ended
  have exists_step : ∃ i, (first : ℝ) ≤ x.stamp (i + 1) := by
    obtain ⟨i, hi⟩ := x.progress first
    exact ⟨i, hi.trans (x.mono i)⟩
  classical
  obtain ⟨hi, hmin⟩ := (Nat.find_eq_iff exists_step).mp rfl
  set i := Nat.find exists_step
  have later : k < i := by
    by_contra low
    exact started (hi.trans (x.stamp_mono (Nat.succ_le_succ (Nat.le_of_not_lt low))))
  have before : x.stamp i < first := by
    obtain ⟨j, hj⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
    rw [hj]
    exact lt_of_not_ge (hmin j (by omega))
  have cast : (first : ℝ) ≤ last := by exact_mod_cast ordered
  have honest := UpHonest.not_adv_of_le mem hi (by linarith)
  exact fun bad =>
    honest (Framework.RealStsMulticastMultisetLog.Execution.adv_mono x later.le bad)

/-- A window that starts no earlier and ends no later keeps every validator up and honest. -/
theorem UpHonest.mono
    {x : Framework.RealStsMulticastMultisetLog.Exec
      (honestNode config checks sources anchorState anchorBlock assignment genesisTimeMs anchor)}
    {first last first' last' : ℕ} {v : ValidatorIndex} (mem : v ∈ UpHonest x first last)
    (start : first ≤ first') (finish : last' ≤ last) : v ∈ UpHonest x first' last' := by
  intro i low high
  have startCast : (first : ℝ) ≤ first' := by exact_mod_cast start
  have finishCast : (last' : ℝ) ≤ last := by exact_mod_cast finish
  exact mem i (startCast.trans low) (high.trans finishCast)

/-- A member of the honest set, read at a tick of its own in the window, restarted long before it.

The reading is at least `ΔW` after the set's start and after `GST`, and at most its end. -/
private theorem restartsBefore_of_upHonest
    (x : Framework.RealStsMulticastMultisetLog.Exec
      (honestNode config checks sources anchorState anchorBlock assignment genesisTimeMs anchor))
    (hclock : Framework.RealStsMulticastMultisetLog.ClockAtTime x.toObservedRun)
    (hacts : Framework.RealStsMulticastMultisetLog.ActsWithinSkew 0 x.toObservedRun)
    {GST ΔW lo hi m t : ℕ} {v : ValidatorIndex}
    (mem : v ∈ UpHonest x lo hi)
    (tick : x.lbl m = .tick v) (clock : (x.cfg (m + 1)).clock v = some t)
    (late : lo + ΔW ≤ t) (synced : GST + ΔW ≤ t) (inside : t ≤ hi) :
    RestartsBefore x GST ΔW m v := by
  have clock₀ : (x.cfg m).clock v = some t :=
    ((x.step_at m).clock_eq (by rw [tick]; intro _; simp) (by rw [tick]; simp)).symm.trans clock
  have atTime := tick_at_real_time x hclock hacts clock₀ tick
  intro l keep lt restart
  rw [atTime.1]
  by_cases early : x.stamp (l + 1) < lo
  · have h1 : (lo : ℝ) + ΔW ≤ t := by exact_mod_cast late
    have h2 : (GST : ℝ) + ΔW ≤ t := by exact_mod_cast synced
    rcases max_cases (x.stamp (l + 1)) (GST : ℝ) with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> linarith
  · exfalso
    have ended : x.stamp l ≤ hi := by
      have h3 : x.stamp l ≤ x.stamp m := x.stamp_mono lt.le
      have h4 : (t : ℝ) ≤ hi := by exact_mod_cast inside
      linarith [atTime.2]
    obtain ⟨notCrashed, known, -⟩ := mem l (le_of_not_gt early) ended
    have hstep := x.step l
    rw [restart] at hstep
    obtain ⟨⟨-, down, -⟩, -⟩ := hstep
    rcases down with h | h
    · exact notCrashed h
    · exact known h

/-- A member of the moved honest set restarted long before each of its own ticks in the window. -/
private theorem restartsBefore_of_moved_upHonest
    (x : Framework.RealStsMulticastMultisetLog.Exec
      (honestNode config checks sources anchorState anchorBlock assignment genesisTimeMs anchor))
    (hclock : Framework.RealStsMulticastMultisetLog.ClockAtTime x.toObservedRun)
    (hacts : Framework.RealStsMulticastMultisetLog.ActsWithinSkew 0 x.toObservedRun)
    {ΔW lo hi : ℕ} {v : ValidatorIndex} (room : ΔW ≤ lo)
    (mem : v ∈ UpHonest x (lo - ΔW) hi) :
    ∀ m t, x.lbl m = .tick v → (x.cfg (m + 1)).clock v = some t → lo ≤ t → t < hi →
      RestartsBefore x 0 ΔW m v :=
  fun _ _ tick clock low high =>
    restartsBefore_of_upHonest x hclock hacts mem tick clock (by omega) (by omega) high.le

/-- A member of an honest set came online with a reading at most the set's start. -/
theorem comesOnline_of_upHonest_direct
    (x : Framework.RealStsMulticastMultisetLog.Exec
      (honestNode config checks sources anchorState anchorBlock assignment genesisTimeMs anchor))
    (hclock : Framework.RealStsMulticastMultisetLog.ClockAtTime x.toObservedRun)
    {first last : ℕ} {v : ValidatorIndex} (mem : v ∈ UpHonest x first last)
    (ordered : first ≤ last) :
    ∃ o t, ComesOnlineAt x v o t ∧ t ≤ first := by
  have exists_step : ∃ i, (first : ℝ) ≤ x.stamp (i + 1) := by
    obtain ⟨i, hi⟩ := x.progress first
    exact ⟨i, hi.trans (x.mono i)⟩
  classical
  obtain ⟨hi, hmin⟩ := (Nat.find_eq_iff exists_step).mp rfl
  set i := Nat.find exists_step
  have cast : (first : ℝ) ≤ last := by exact_mod_cast ordered
  have entered : x.stamp i ≤ last := by
    by_cases zero : i = 0
    · rw [zero, x.stamp_zero]
      exact_mod_cast Nat.zero_le last
    · obtain ⟨j, hj⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
      have before : x.stamp i < first := by
        rw [hj]
        exact lt_of_not_ge (hmin j (by omega))
      linarith
  obtain ⟨-, known, -⟩ := mem i hi entered
  obtain ⟨m, lt, t, online⟩ := exists_comesOnlineAt_of_nodes x i v known
  refine ⟨m, t, online, ?_⟩
  have h1 := clock_le_stamp x hclock online.2.2
  obtain ⟨j, hj⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
  have before : x.stamp i < first := by
    rw [hj]
    exact lt_of_not_ge (hmin j (by omega))
  have h2 : x.stamp m ≤ x.stamp i := x.stamp_mono lt.le
  exact_mod_cast (by linarith : (t : ℝ) ≤ first)

/-- A member of an honest set, read at its own tick inside the window, meets the receiver condition.

The set starts `ΔW` before `lo`, with `lo` at most `since` and the reading; row d is asked of it. -/
theorem receiverCondition_of_member
    (x : Framework.RealStsMulticastMultisetLog.Exec
      (honestNode config checks sources anchorState anchorBlock assignment genesisTimeMs anchor))
    (hclock : Framework.RealStsMulticastMultisetLog.ClockAtTime x.toObservedRun)
    (hacts : Framework.RealStsMulticastMultisetLog.ActsWithinSkew 0 x.toObservedRun)
    {ΔW lo since hi m t : ℕ} {v : ValidatorIndex} (room : ΔW ≤ lo) (loSince : lo ≤ since)
    (mem : v ∈ UpHonest x (lo - ΔW) hi)
    (tick : x.lbl m = .tick v) (clock : (x.cfg (m + 1)).clock v = some t)
    (low : lo ≤ t) (high : t ≤ hi) (up : UpAtSlotStarts x v since t) :
    ReceiverCondition x 0 ΔW v since m t := by
  refine ⟨?_, ?_, ?_, up⟩
  · exact restartsBefore_of_upHonest x hclock hacts mem tick clock (by omega) (by omega) high
  · intro slot start _ after le j tickJ clockJ
    exact restartsBefore_of_upHonest x hclock hacts mem tickJ clockJ (by omega) (by omega)
      (le.trans high)
  · obtain ⟨o, t₁, online, started⟩ :=
      comesOnline_of_upHonest_direct x hclock mem (by omega : lo - ΔW ≤ hi)
    exact ⟨o, t₁, online, by omega⟩

/-- A member of the moved honest set restarted long before its last tick before each signing.

The signings are those with a reading in the window. -/
private theorem signerRestarts_of_upHonest
    (x : Framework.RealStsMulticastMultisetLog.Exec
      (honestNode config checks sources anchorState anchorBlock assignment genesisTimeMs anchor))
    (hclock : Framework.RealStsMulticastMultisetLog.ClockAtTime x.toObservedRun)
    (hacts : Framework.RealStsMulticastMultisetLog.ActsWithinSkew 0 x.toObservedRun)
    {ΔW lo hi : ℕ} {v : ValidatorIndex} (room : ΔW ≤ lo)
    (mem : v ∈ UpHonest x (lo - ΔW) hi) :
    ∀ n (l : Framework.RealStsMulticastMultisetLog.Local _ _ _) t data,
      (x.cfg n).nodes v = some l → (x.cfg n).clock v = some t →
      MaySign config checks sources anchorState anchorBlock assignment genesisTimeMs v t
        l.st.view l.st.state data →
      lo ≤ t → t < hi →
      ∀ m < n, x.lbl m = .tick v → (∀ j, m < j → j < n → x.lbl j ≠ .tick v) →
        ∀ lm : Framework.RealStsMulticastMultisetLog.Local _ _ _,
          (x.cfg (m + 1)).nodes v = some lm → (x.cfg (m + 1)).clock v = some t →
          lm.st.state = l.st.state → lm.st.view ⊆ l.st.view → RestartsBefore x 0 ΔW m v :=
  fun _ _ t _ _ _ _ low high m _ tick _ _ _ clock _ _ =>
    restartsBefore_of_moved_upHonest x hclock hacts room mem m t tick clock low high

/-- A member of the moved honest set restarted long before its last tick before each vote.

The votes are those with a reading in the window. -/
private theorem voterRestarts_of_upHonest
    (x : Framework.RealStsMulticastMultisetLog.Exec
      (honestNode config checks sources anchorState anchorBlock assignment genesisTimeMs anchor))
    (hclock : Framework.RealStsMulticastMultisetLog.ClockAtTime x.toObservedRun)
    (hacts : Framework.RealStsMulticastMultisetLog.ActsWithinSkew 0 x.toObservedRun)
    {ΔW lo hi : ℕ} {v : ValidatorIndex} (room : ΔW ≤ lo)
    (mem : v ∈ UpHonest x (lo - ΔW) hi) :
    ∀ n slot committeeIndex t l attestation indexed,
      VoteAt x v slot committeeIndex t n l attestation indexed → lo ≤ t → t < hi →
      ∀ m < n, x.lbl m = .tick v → (∀ j, m < j → j < n → x.lbl j ≠ .tick v) →
        ∀ lm : Framework.RealStsMulticastMultisetLog.Local _ _ _,
          (x.cfg (m + 1)).nodes v = some lm → (x.cfg (m + 1)).clock v = some t →
          lm.st.state = l.st.state → lm.st.view ⊆ l.st.view → RestartsBefore x 0 ΔW m v :=
  fun _ _ _ t _ _ _ _ low high m _ tick _ _ _ clock _ _ =>
    restartsBefore_of_moved_upHonest x hclock hacts room mem m t tick clock low high

/-- A member of the moved honest set, up at its slot starts, meets the condition before signings.

The signings are those with a reading in the window. -/
private theorem signerCondition_of_upHonest
    (x : Framework.RealStsMulticastMultisetLog.Exec
      (honestNode config checks sources anchorState anchorBlock assignment genesisTimeMs anchor))
    (hclock : Framework.RealStsMulticastMultisetLog.ClockAtTime x.toObservedRun)
    (hacts : Framework.RealStsMulticastMultisetLog.ActsWithinSkew 0 x.toObservedRun)
    {ΔW lo since hi : ℕ} {v : ValidatorIndex} (room : ΔW ≤ lo) (loSince : lo ≤ since)
    (mem : v ∈ UpHonest x (lo - ΔW) hi) (up : UpAtSlotStarts x v since hi) :
    ∀ n (l : Framework.RealStsMulticastMultisetLog.Local _ _ _) t data,
      (x.cfg n).nodes v = some l → (x.cfg n).clock v = some t →
      MaySign config checks sources anchorState anchorBlock assignment genesisTimeMs v t
        l.st.view l.st.state data →
      lo ≤ t → t < hi →
      ∀ m < n, x.lbl m = .tick v → (∀ j, m < j → j < n → x.lbl j ≠ .tick v) →
        ∀ lm : Framework.RealStsMulticastMultisetLog.Local _ _ _,
          (x.cfg (m + 1)).nodes v = some lm → (x.cfg (m + 1)).clock v = some t →
          lm.st.state = l.st.state → lm.st.view ⊆ l.st.view →
          ReceiverCondition x 0 ΔW v since m t :=
  fun _ _ _ _ _ _ _ low high _ _ tick _ _ _ clock _ _ =>
    receiverCondition_of_member x hclock hacts room loSince mem tick clock low high.le
      (up.mono le_rfl high.le)

/-- A member of the moved honest set, up at its slot starts, meets the condition before each vote.

The votes are those with a reading in the window. -/
private theorem voterCondition_of_upHonest
    (x : Framework.RealStsMulticastMultisetLog.Exec
      (honestNode config checks sources anchorState anchorBlock assignment genesisTimeMs anchor))
    (hclock : Framework.RealStsMulticastMultisetLog.ClockAtTime x.toObservedRun)
    (hacts : Framework.RealStsMulticastMultisetLog.ActsWithinSkew 0 x.toObservedRun)
    {ΔW lo since hi : ℕ} {v : ValidatorIndex} (room : ΔW ≤ lo) (loSince : lo ≤ since)
    (mem : v ∈ UpHonest x (lo - ΔW) hi) (up : UpAtSlotStarts x v since hi) :
    ∀ n slot committeeIndex t l attestation indexed,
      VoteAt x v slot committeeIndex t n l attestation indexed → lo ≤ t → t < hi →
      ∀ m < n, x.lbl m = .tick v → (∀ j, m < j → j < n → x.lbl j ≠ .tick v) →
        ∀ lm : Framework.RealStsMulticastMultisetLog.Local _ _ _,
          (x.cfg (m + 1)).nodes v = some lm → (x.cfg (m + 1)).clock v = some t →
          lm.st.state = l.st.state → lm.st.view ⊆ l.st.view →
          ReceiverCondition x 0 ΔW v since m t :=
  fun _ _ _ _ _ _ _ _ low high _ _ tick _ _ _ clock _ _ =>
    receiverCondition_of_member x hclock hacts room loSince mem tick clock low high.le
      (up.mono le_rfl high.le)

/-! ## Slot starts -/

/-- The start time of a slot, as a number. -/
theorem slot_start_toNat {slot : Slot} {start : UInt64}
    (startOk : computeTimeAtSlotMs config genesisTimeMs slot = .ok start) :
    start.toNat = genesisTimeMs.toNat + slot.toNat * config.SLOT_DURATION_MS.toNat := by
  obtain ⟨start', startOk', value, -⟩ :=
    exists_timeAtSlotMs_of_le (UInt64.le_iff_toNat_le.mpr (Nat.le_refl slot.toNat)) startOk
  rw [startOk, Except.ok.injEq] at startOk'
  subst startOk'
  exact value

/-- A slot start is strictly before the start of each later slot. -/
theorem slot_start_lt {early late : Slot} {earlyTime lateTime : UInt64}
    (slots : 0 < config.SLOT_DURATION_MS)
    (earlyOk : computeTimeAtSlotMs config genesisTimeMs early = .ok earlyTime)
    (lateOk : computeTimeAtSlotMs config genesisTimeMs late = .ok lateTime)
    (lt : early.toNat < late.toNat) : earlyTime.toNat < lateTime.toNat := by
  have e := slot_start_toNat earlyOk
  have l := slot_start_toNat lateOk
  have positive : 0 < config.SLOT_DURATION_MS.toNat := by
    have := UInt64.lt_iff_toNat_lt.mp slots
    simpa using this
  have step : (early.toNat + 1) * config.SLOT_DURATION_MS.toNat ≤
      late.toNat * config.SLOT_DURATION_MS.toNat := Nat.mul_le_mul_right _ lt
  rw [Nat.succ_mul] at step
  omega

/-- A slot start is at most the start of each slot from it on. -/
theorem slot_start_le {early late : Slot} {earlyTime lateTime : UInt64}
    (earlyOk : computeTimeAtSlotMs config genesisTimeMs early = .ok earlyTime)
    (lateOk : computeTimeAtSlotMs config genesisTimeMs late = .ok lateTime)
    (le : early ≤ late) : earlyTime.toNat ≤ lateTime.toNat := by
  rw [slot_start_toNat earlyOk, slot_start_toNat lateOk]
  have := Nat.mul_le_mul_right config.SLOT_DURATION_MS.toNat (UInt64.le_iff_toNat_le.mp le)
  omega

/-- The start of the slot after a slot before `next` is at most the start of `next`. -/
theorem next_slot_start_le {slot following next : Slot} {followingTime endTime : UInt64}
    (lt : slot < next) (nextOk : addChecked slot 1 = .ok following)
    (followingOk : computeTimeAtSlotMs config genesisTimeMs following = .ok followingTime)
    (endOk : computeTimeAtSlotMs config genesisTimeMs next = .ok endTime) :
    followingTime.toNat ≤ endTime.toNat := by
  have followingNat := (addChecked_ok_iff.mp nextOk).2
  simp only [UInt64.toNat_one] at followingNat
  have ltNat := UInt64.lt_iff_toNat_lt.mp lt
  rw [slot_start_toNat followingOk, slot_start_toNat endOk]
  have := Nat.mul_le_mul_right config.SLOT_DURATION_MS.toNat
    (show following.toNat ≤ next.toNat by omega)
  omega

/-- The start of a slot is strictly before the start of the slot after each slot from it on. -/
theorem slot_start_lt_next {early slot following : Slot} {earlyTime followingTime : UInt64}
    (slots : 0 < config.SLOT_DURATION_MS)
    (earlyOk : computeTimeAtSlotMs config genesisTimeMs early = .ok earlyTime)
    (le : early ≤ slot) (nextOk : addChecked slot 1 = .ok following)
    (followingOk : computeTimeAtSlotMs config genesisTimeMs following = .ok followingTime) :
    earlyTime.toNat < followingTime.toNat := by
  have followingNat := (addChecked_ok_iff.mp nextOk).2
  simp only [UInt64.toNat_one] at followingNat
  have leNat := UInt64.le_iff_toNat_le.mp le
  exact slot_start_lt slots earlyOk followingOk (by omega)

/-! ## Votes on the wire -/

/-- A validator signs a vote with a target, in a message on the wire by a real time.

The bound is on the real time of a step whose wire carries the message. -/
def SignsTarget
    (x : Framework.RealStsMulticastMultisetLog.Exec
      (honestNode config checks sources anchorState anchorBlock assignment genesisTimeMs anchor))
    (v : ValidatorIndex) (target : Checkpoint) (last : ℝ) : Prop :=
  ∃ k, x.stamp k ≤ last ∧ ∃ m ∈ sentOf (x.cfg k), ∃ data,
    (v, data) ∈ statements config checks anchorState anchorBlock m ∧ data.target = target

/-- The assumed honest count for a head, read in a validator's store at a step.

Each counted validator is active in the pulled-up state, up and honest from `first` to `last`.

It is up at each slot start after `since`, and signs the target by then or is not a participant.

Three times their stake covers three times the computed support plus `margin`. -/
def HonestTargetVotes
    (x : Framework.RealStsMulticastMultisetLog.Exec
      (honestNode config checks sources anchorState anchorBlock assignment genesisTimeMs anchor))
    (since first last : ℕ) (margin : ℕ) (u : ValidatorIndex) (n : ℕ) (head : Root) : Prop :=
  ∀ l t, (x.cfg n).nodes u = some l → (x.cfg n).clock u = some t →
  ∀ state support target slot epochStart lastSlot participants,
    l.st.state.getPulledUpHeadState config head = .ok state →
    l.st.state.computeHonestFfgSupportForCurrentTarget config head = .ok support →
    l.st.state.getCurrentTarget config head = .ok target →
    l.st.state.getCurrentSlot config = .ok slot →
    computeStartSlotAtEpoch preset (computeEpochAtSlot preset slot) = .ok epochStart →
    subChecked slot 1 = .ok lastSlot →
    l.st.state.getCommitteesBetweenSlots head epochStart lastSlot = .ok participants →
    ∃ voters : Finset ValidatorIndex,
      (∀ v ∈ voters, v ∈ UpHonest x first last ∧ UpAtSlotStarts x v since last ∧
        v ∈ (getActiveValidatorIndices state (getCurrentEpoch state)).toFinset ∧
        (SignsTarget x v target (x.stamp n) ∨ v ∉ participants)) ∧
      3 * support.toNat + margin ≤ 3 * stake (fun v => balanceAt state v.toNat) voters

/-- Each up-to-date honest store whose justified checkpoint is after an epoch has an honest signer.

The stores are read right after a tick of their own, their clocks from the first time to the last.

The signer is up and honest from the set's start, and up at each slot start after `since`.

It is not corrupted where the wire has its vote, at a step no later than the store's. -/
def JustifiedHonestlySigned
    (x : Framework.RealStsMulticastMultisetLog.Exec
      (honestNode config checks sources anchorState anchorBlock assignment genesisTimeMs anchor))
    (epoch : Epoch) (lo since first last : ℕ) : Prop :=
  ∀ w k l t (slot : Slot), x.lbl k = .tick w → (x.cfg (k + 1)).nodes w = some l →
    (x.cfg (k + 1)).clock w = some t → first ≤ t → t ≤ last →
    UpToDate config checks sources t l.st.view l.st.state →
    l.st.state.getCurrentSlot config = .ok slot →
    epoch < l.st.state.justifiedCheckpoint.epoch →
    -- A validator not corrupted there signed a vote with that checkpoint as its target.
    --
    -- The vote is of a slot before the store's current slot, in a message on the wire by then.
    ∃ v ∈ UpHonest x lo last, UpAtSlotStarts x v since last ∧
      ∃ i, v ∉ (x.cfg i).adv ∧ x.stamp i ≤ x.stamp (k + 1) ∧
      ∃ m ∈ sentOf (x.cfg i), ∃ data,
        (v, data) ∈ statements config checks anchorState anchorBlock m ∧
        data.target = l.st.state.justifiedCheckpoint ∧ data.slot < slot

/-! ## Stake counted by honest stores -/

open Classical in
/-- Byzantine stake is below two thirds of the total in each state that counts later votes.

The states are those where an up-to-date honest store counts votes, its clock within the interval.

The Byzantine validators are those not up and honest throughout a window, or skipping a slot start.

The window runs from `windowFirst` to `last`, the slot starts from `since` to `last`. -/
def ByzantineCountedStake
    (x : Framework.RealStsMulticastMultisetLog.Exec
      (honestNode config checks sources anchorState anchorBlock assignment genesisTimeMs anchor))
    (epoch : Epoch) (windowFirst since first last : ℕ) : Prop :=
  ∀ w k l t (state : BeaconState preset fork) (total : Gwei),
    (x.cfg k).nodes w = some l → (x.cfg k).clock w = some t → first ≤ t → t ≤ last →
    UpToDate config checks sources t l.st.view l.st.state →
    -- The states are those where the store counts votes, of an epoch after the given one.
    CountedState l.st.state config state → epoch < getCurrentEpoch state →
    -- The total is the active balance of the state's epoch.
    getTotalActiveBalance state = .ok total →
    -- The Byzantine stake is that of the quorum voters not up and honest throughout the window.
    --
    -- The quorum voters are the unslashed validators active in the state's epoch or the one before.
    3 * stake (fun v => balanceAt state v.toNat)
        {v ∈ quorumVoters state |
          ¬ (v ∈ UpHonest x windowFirst last ∧ UpAtSlotStarts x v since last)} <
      2 * total.toNat

/-- Every honest checkpoint state read up to a time has active stake at most the cap.

The states are read by stores at steps where their own clocks read at most the time. -/
def CheckpointStakeCeiling
    (x : Framework.RealStsMulticastMultisetLog.Exec
      (honestNode config checks sources anchorState anchorBlock assignment genesisTimeMs anchor))
    (cap last : ℕ) : Prop :=
  ∀ w k l t, (x.cfg k).nodes w = some l → (x.cfg k).clock w = some t → t ≤ last →
    ∀ checkpoint state, l.st.state.checkpointState checkpoint = .ok state →
      ActiveStakeAtMost cap state

/-- An honest voter set of a call keeps its stake in each counting state, up to the quorum reserve.

Both stores are read at steps where their own clocks read at most the time. -/
def QuorumDriftWithin
    (x : Framework.RealStsMulticastMultisetLog.Exec
      (honestNode config checks sources anchorState anchorBlock assignment genesisTimeMs anchor))
    (horizon : Epoch) (last : ℕ) : Prop :=
  ∀ u n lu tu (head : Root) (pulled anc : BeaconState preset fork) (target : Checkpoint),
    (x.cfg n).nodes u = some lu → (x.cfg n).clock u = some tu → tu ≤ last →
    -- The call reads the pulled-up head state and the current target of an honest store.
    lu.st.state.getPulledUpHeadState config head = .ok pulled →
    lu.st.state.getCurrentTarget config head = .ok target →
    lu.st.state.blockStates[target.root]? = some anc →
    ∀ w k lw tw (root : Root) (rootState state : BeaconState preset fork),
    (x.cfg k).nodes w = some lw → (x.cfg k).clock w = some tw → tw ≤ last →
    lw.st.state.blockStates[root]? = some rootState →
    -- The counting state belongs to an honest store whose chain reads that target.
    lw.st.state.getCheckpointBlock root target.epoch = .ok target.root →
    -- It is the state of that chain's block or a later slot of it.
    --
    -- Its epoch is the target's epoch or the next.
    (state = rootState ∨ ∃ slot, processSlots config checks rootState slot = .ok state) →
    target.epoch ≤ getCurrentEpoch state →
    (getCurrentEpoch state).toNat ≤ target.epoch.toNat + 1 → getCurrentEpoch state ≤ horizon →
    ∀ (voters : Finset ValidatorIndex) (total pulledTotal : Gwei),
    (∀ v ∈ voters, v ∈ activeVoters pulled ∧ (slashedFlagAt state v.toNat).getD false = false) →
    getTotalActiveBalance state = .ok total → getTotalActiveBalance pulled = .ok pulledTotal →
    -- Then the stake of unslashed active voters of the call drifts by at most the call's reserve.
    2 * total.toNat + 3 * stake (fun v => balanceAt pulled v.toNat) voters ≤
        2 * pulledTotal.toNat + 3 * stake (fun v => balanceAt state v.toNat) voters +
          quorumReserve config pulled anc ∨
      -- The reserve reads the call's block at the target root.
      --
      -- So two honest stores may collide instead.
      HonestCollision x last

/-! ## Windows of committees read by honest stores -/

/-- From the first time to the last, each voter below the parent is in each honest head's window.

The heads are those of stores whose own clocks read within the interval at their steps. -/
def VotersInHeadWindow
    (x : Framework.RealStsMulticastMultisetLog.Exec
      (honestNode config checks sources anchorState anchorBlock assignment genesisTimeMs anchor))
    (parentRoot : Root) (first last : ℕ) : Prop :=
  ∀ w k l t, (x.cfg k).nodes w = some l → (x.cfg k).clock w = some t → first ≤ t → t ≤ last →
    ∀ parent members v attestation,
    VoteInHeadWindow config l.st.state parentRoot parent members v attestation → v ∈ members

/-- The voters activated at the target of a vote two epochs after the parent are in the window.

The windows are those of stores whose own clocks read within the interval at their steps. -/
def NewlyActiveVotersInHeadWindow
    (x : Framework.RealStsMulticastMultisetLog.Exec
      (honestNode config checks sources anchorState anchorBlock assignment genesisTimeMs anchor))
    (parentRoot : Root) (first last : ℕ) : Prop :=
  ∀ w k l t, (x.cfg k).nodes w = some l → (x.cfg k).clock w = some t → first ≤ t → t ≤ last →
    ∀ parent members v attestation (targetState : BeaconState preset fork) (voter : Validator),
    VoteInHeadWindow config l.st.state parentRoot parent members v attestation →
    (computeEpochAtSlot preset parent.slot).toNat + 2 = attestation.data.target.epoch.toNat →
    l.st.state.checkpointStates[attestation.data.target]? = some targetState →
    targetState.validators.data[v.toNat]? = some voter →
    voter.activationEpoch = attestation.data.target.epoch →
    v ∈ members

/-- A voter for the target of the current epoch is in the committees that the rule reads.

This is the premise for a head with an old block, read in stores whose clocks read at most the time.

It buys the honest target count for such a head; for any other head the fact is proved. -/
def StaleHeadVotersInWindow
    (x : Framework.RealStsMulticastMultisetLog.Exec
      (honestNode config checks sources anchorState anchorBlock assignment genesisTimeMs anchor))
    (last : ℕ) : Prop :=
  -- Limitation: runs where those committees miss a voter for the head's target are not covered.
  ∀ w k l t, (x.cfg k).nodes w = some l → (x.cfg k).clock w = some t → t ≤ last →
    ∀ (head : ForkChoiceNode) (headBlock : BeaconBlock preset fork)
      (slot first lastSlot : Slot) (participants : Std.TreeSet ValidatorIndex)
      (v : ValidatorIndex) (attestation : Attestation preset fork),
    l.st.state.getHead config = .ok head →
    l.st.state.blocks[head.root]? = some headBlock →
    l.st.state.getCurrentSlot config = .ok slot →
    computeStartSlotAtEpoch preset (computeEpochAtSlot preset slot) = .ok first →
    -- The block of such a head is before the start of the current epoch.
    headBlock.slot < first →
    -- It is also at least two epochs before the current epoch.
    (computeEpochAtSlot preset headBlock.slot).toNat + 1 <
      (computeEpochAtSlot preset slot).toNat →
    subChecked slot 1 = .ok lastSlot →
    -- The rule reads the committees of the current epoch from the state of the head.
    --
    -- That state has not processed the epochs in between.
    l.st.state.getCommitteesBetweenSlots head.root first lastSlot = .ok participants →
    l.st.state.getCurrentTarget config head.root = .ok attestation.data.target →
    l.st.state.VoteOrigin config v attestation →
    -- An assumption on the run: the committees that this state gives still hold the voter.
    v ∈ participants

/-- Each near honest head of the interval omits at most the reserve per full window epoch.

The heads are those of up-to-date stores whose own clocks read within the interval at their steps.

A receiver is near when its store epoch is at most two epochs after `parentEpoch`.

The window starts at the given slot and ends at the slot before the store's current slot. -/
def ReceiverWindowExitsNearWith
    (x : Framework.RealStsMulticastMultisetLog.Exec
      (honestNode config checks sources anchorState anchorBlock assignment genesisTimeMs anchor))
    (ΔW : ℕ) (parentEpoch : Epoch) (source : BeaconState preset fork) (firstSlot : Slot)
    (since first last : ℕ) (reserve : ℕ) : Prop :=
  ∀ w k l t (head : ForkChoiceNode) (current finish : Slot) (receiverEpoch : Epoch),
    (x.cfg k).nodes w = some l → (x.cfg k).clock w = some t → first ≤ t → t ≤ last →
    (∀ m < k, x.lbl m = .tick w → (∀ j, m < j → j < k → x.lbl j ≠ .tick w) →
      ∀ lm, (x.cfg (m + 1)).nodes w = some lm → (x.cfg (m + 1)).clock w = some t →
      lm.st.state = l.st.state → lm.st.view ⊆ l.st.view → ReceiverCondition x 0 ΔW w since m t) →
    UpToDate config checks sources t l.st.view l.st.state →
    l.st.state.getHead config = .ok head →
    l.st.state.getCurrentSlot config = .ok current → subChecked current 1 = .ok finish →
    l.st.state.getCurrentStoreEpoch config = .ok receiverEpoch →
    receiverEpoch.toNat ≤ parentEpoch.toNat + 2 →
    WindowExitBoundWith l.st.state source head.root firstSlot finish reserve

/-- The receiver can relate the root to each earlier finalized checkpoint in its store at a step.

The earlier checkpoints are those of its stores at earlier steps, up to date at its own clock. -/
def ReceiverFinalityCovers
    (x : Framework.RealStsMulticastMultisetLog.Exec
      (honestNode config checks sources anchorState anchorBlock assignment genesisTimeMs anchor))
    (w : ValidatorIndex) (k : ℕ) (root : Root) (block : BeaconBlock preset fork) : Prop :=
  ∀ l, (x.cfg k).nodes w = some l → ∀ k' ≤ k, ∀ l' t', (x.cfg k').nodes w = some l' →
    (x.cfg k').clock w = some t' → UpToDate config checks sources t' l'.st.view l'.st.state →
    (∃ boundary,
      computeStartSlotAtEpoch preset l'.st.state.finalizedCheckpoint.epoch = .ok boundary ∧
      boundary ≤ block.slot ∧
      l.st.state.getCheckpointBlock root l'.st.state.finalizedCheckpoint.epoch =
        .ok l'.st.state.finalizedCheckpoint.root) ∨
    l.st.state.isAncestor ⟨l'.st.state.finalizedCheckpoint.root, .pending⟩ ⟨root, .pending⟩ =
      .ok true

end EthLib.Consensus.Models.Network.Direct
