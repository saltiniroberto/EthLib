module

public import EthLib.Consensus.Proofs.ForkChoice.RstsDirectObligations
public import EthLib.Consensus.Proofs.ForkChoice.RstsDirectDuties
public import EthLib.Consensus.Proofs.ForkChoice.RstsDirectSigned
public import EthLib.Consensus.Proofs.ForkChoice.RstsDirectViews
public import EthLib.Consensus.Proofs.ForkChoice.VoteDelivery
public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.SourceWindowMargin
import all EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.SourceWindowMargin

/-!
# Proofs: the duties of honest validators and the horizons of the reads, directly on rsts runs

A duty asks a vote or a prompt read of a validator up at a step with the duty's reading.

The votes that a duty asks are found in slot intervals and from votes signed on the wire.

The reads after a call, and the prompt reads, up to a horizon hold up to any earlier one.

Each theorem holds on every run, with crashes, crashes during a reaction, restarts and corruptions.
-/

@[expose] public section

namespace EthLib.Consensus.Models.Network.Direct

open Base Uint64 Models Serialization.Ssz

variable {preset : Preset} {fork : Fork}

variable {config : Config} {checks : SignatureChecks} {sources : BlockSources preset fork}
  {anchorState : BeaconState preset fork} {anchorBlock : BeaconBlock preset fork}
  {assignment : Assignment preset} {genesisTimeMs : UInt64} {anchor : Store preset fork}

/-! ## Earlier horizons -/

/-- The source reads above a parent up to a horizon hold up to any earlier horizon. -/
theorem SourceWindowReadsAbove.of_le_direct
    {x : Framework.RealStsMulticastMultisetLog.Exec
      (honestNode config checks sources anchorState anchorBlock assignment genesisTimeMs anchor)}
    {parentRoot : Root} {parent : BeaconBlock preset fork} {u : ValidatorIndex}
    {call last earlier : ℕ} {source : BeaconState preset fork}
    (reads : SourceWindowReadsAbove x parentRoot parent u call last source)
    (le : earlier ≤ last) :
    SourceWindowReadsAbove x parentRoot parent u call earlier source :=
  fun tu callClock w k l t head state current first finish maximum known clock low high =>
    reads tu callClock w k l t head state current first finish maximum known clock low
      (high.trans le)

/-- The drift bound above a parent up to a horizon holds up to any earlier horizon.

The window of the honest stakes is the same on both. -/
theorem WindowMarginDriftNear.of_le_direct
    {x : Framework.RealStsMulticastMultisetLog.Exec
      (honestNode config checks sources anchorState anchorBlock assignment genesisTimeMs anchor)}
    {parentRoot : Root} {parent : BeaconBlock preset fork} {u : ValidatorIndex}
    {call windowFirst windowLast last earlier : ℕ} {checkpoint : Checkpoint}
    {source : BeaconState preset fork} {shift : ℕ}
    (drift : WindowMarginDriftNear x parentRoot parent u call windowFirst windowLast last
      checkpoint source shift)
    (le : earlier ≤ last) :
    WindowMarginDriftNear x parentRoot parent u call windowFirst windowLast earlier checkpoint
      source shift :=
  fun tu callClock w k l t head state score sourceScore current epoch first finish maximum
    sourceMaximum tick known clock low high => drift tu callClock w k l t head state score
    sourceScore current epoch first finish maximum sourceMaximum tick known clock low
    (high.trans le)

/-- With no collision up to a horizon, the reads hold up to any earlier horizon. -/
theorem NearJustifiedReadsSource.of_le_direct
    {x : Framework.RealStsMulticastMultisetLog.Exec
      (honestNode config checks sources anchorState anchorBlock assignment genesisTimeMs anchor)}
    {parentRoot : Root} {parent : BeaconBlock preset fork} {u : ValidatorIndex}
    {call last earlier : ℕ} {checkpoint : Checkpoint} {bound : Epoch}
    (reads : NearJustifiedReadsSource x parentRoot parent u call last checkpoint bound)
    (le : earlier ≤ last) (clear : ¬HonestCollision x last) :
    NearJustifiedReadsSource x parentRoot parent u call earlier checkpoint bound :=
  fun tu callClock w k l t head epoch known clock low high upToDate headOk parentOk descends
    epochOk near boundLe =>
    .inl ((reads tu callClock w k l t head epoch known clock low (high.trans le) upToDate headOk
      parentOk descends epochOk near boundLe).resolve_right clear)

/-- Processing through a time supplies processing through every earlier time. -/
theorem Prompt.of_le_direct
    {x : Framework.RealStsMulticastMultisetLog.Exec
      (honestNode config checks sources anchorState anchorBlock assignment genesisTimeMs anchor)}
    {last later : ℕ} (prompt : Prompt x later) (le : last ≤ later) : Prompt x last :=
  fun w slot start startOk m t₀ online started bounded =>
    prompt w slot start startOk m t₀ online started (bounded.trans le)

/-! ## The prompt reads around a duty -/

/-- Prompt processing supplies both receiver reads around a duty's next slot boundary.

The receiver came online by the duty's deadline, and is up where its clock reads either time.

Each read is right after a tick of the receiver.

Before the boundary, its clock reads at least the deadline plus the delay. -/
theorem exists_duty_boundaries_direct
    {x : Framework.RealStsMulticastMultisetLog.Exec
      (honestNode config checks sources anchorState anchorBlock assignment genesisTimeMs anchor)}
    {Δ : ℕ} {slot next : Slot} {start following : UInt64} {time : ℕ}
    (fits : DelayFits fork config genesisTimeMs Δ) (prompt : Prompt x following.toNat)
    {w : ValidatorIndex} {m t₀ : ℕ} (online : ComesOnlineAt x w m t₀)
    (nextOk : addChecked slot 1 = .ok next)
    (startOk : computeTimeAtSlotMs config genesisTimeMs slot = .ok start)
    (followingOk : computeTimeAtSlotMs config genesisTimeMs next = .ok following)
    (deadline : IsAttestationDeadline fork config genesisTimeMs slot time)
    (started : t₀ ≤ time)
    (upBefore : ∃ i t, (x.cfg i).clock w = some t ∧ t + 1 = following.toNat ∧
      (x.cfg i).nodes w ≠ none ∧ w ∉ (x.cfg i).crashed)
    (upAt : ∃ i, (x.cfg i).clock w = some following.toNat ∧ (x.cfg i).nodes w ≠ none ∧
      w ∉ (x.cfg i).crashed) :
    (∃ k l t, x.lbl k = .tick w ∧ (x.cfg (k + 1)).nodes w = some l ∧
      (x.cfg (k + 1)).clock w = some t ∧ t + 1 = following.toNat ∧ time + Δ ≤ t ∧
      UpToDate config checks sources t l.st.view l.st.state) ∧
    (∃ k l, x.lbl k = .tick w ∧ (x.cfg (k + 1)).nodes w = some l ∧
      (x.cfg (k + 1)).clock w = some following.toNat ∧
      UpToDate config checks sources following.toNat l.st.view l.st.state) := by
  have before := fits.before_boundary nextOk startOk followingOk deadline
  have startedBefore : t₀ < following.toNat := by omega
  obtain ⟨boundary, preboundary⟩ :=
    prompt w next following followingOk m t₀ online startedBefore.le (Nat.le_refl _)
  obtain ⟨k, l, t, tick, known, clock, atTime, current⟩ := preboundary startedBefore upBefore
  exact ⟨⟨k, l, t, tick, known, clock, atTime, by omega, current⟩, boundary upAt⟩

/-! ## The votes that duties ask -/

/-- The duty votes give a vote for every assigned slot in the interval, with its timing.

The voter came online by the first time, and is up where its clock reads the slot's deadline.

The deadline is at least the first time, its delivery precedes the next slot's start.

That start is no later than the given time; the vote also passes the committee check. -/
theorem exists_voteAt_of_duty_interval_direct
    {x : Framework.RealStsMulticastMultisetLog.Exec
      (honestNode config checks sources anchorState anchorBlock assignment genesisTimeMs anchor)}
    {Δ : ℕ} {first time : ℕ} {begin last slot : Slot}
    (votes : VotesInSlots x begin last)
    (fits : DelayFits fork config genesisTimeMs Δ)
    {beginTime endTime : UInt64}
    (beginOk : computeTimeAtSlotMs config genesisTimeMs begin = .ok beginTime)
    (endOk : computeTimeAtSlotMs config genesisTimeMs last = .ok endTime)
    (fresh : first ≤ beginTime.toNat) (complete : endTime.toNat ≤ time)
    {v : ValidatorIndex} {m t₀ : ℕ} (online : ComesOnlineAt x v m t₀) (started : t₀ ≤ first)
    {committeeIndex : CommitteeIndex}
    (afterBegin : begin ≤ slot) (beforeEnd : slot < last)
    (duty : assignment.committee v slot = some committeeIndex)
    (up : ∀ deadline, IsAttestationDeadline fork config genesisTimeMs slot deadline →
      ∃ i, (x.cfg i).clock v = some deadline ∧ (x.cfg i).nodes v ≠ none ∧
        v ∉ (x.cfg i).crashed) :
    ∃ next start following deadline n l attestation indexed,
      addChecked slot 1 = .ok next ∧
      computeTimeAtSlotMs config genesisTimeMs slot = .ok start ∧
      computeTimeAtSlotMs config genesisTimeMs next = .ok following ∧
      IsAttestationDeadline fork config genesisTimeMs slot deadline ∧
      first ≤ deadline ∧ deadline + Δ < following.toNat ∧ following.toNat ≤ time ∧
      VoteAt x v slot committeeIndex deadline n l attestation indexed ∧
      VoteCommittees (config := config) (checks := checks) l.st.state attestation := by
  have slotLt := UInt64.lt_iff_toNat_lt.mp beforeEnd
  have lastBound := last.toNat_lt
  have nextBound : slot.toNat + (1 : UInt64).toNat < 2 ^ 64 := by simp; omega
  have nextOk := addChecked_of_lt nextBound
  have nextNat := (addChecked_ok_iff.mp nextOk).2
  have nextLe : slot + 1 ≤ last := UInt64.le_iff_toNat_le.mpr (by
    simp only [UInt64.toNat_one] at nextNat; omega)
  obtain ⟨startTime, startOk, startNat, _⟩ :=
    exists_timeAtSlotMs_of_le (UInt64.le_of_lt beforeEnd) endOk
  obtain ⟨following, followingOk, _, followingLe⟩ :=
    exists_timeAtSlotMs_of_le nextLe endOk
  obtain ⟨beginTime', beginOk', _, beginLe⟩ := exists_timeAtSlotMs_of_le afterBegin startOk
  rw [beginOk, Except.ok.injEq] at beginOk'
  subst beginTime'
  obtain ⟨due, dueOk⟩ := fits.1
  have deadline : IsAttestationDeadline fork config genesisTimeMs slot
      (startTime.toNat + due.toNat) := ⟨startTime, due, startOk, dueOk, rfl⟩
  have beginLe := UInt64.le_iff_toNat_le.mp beginLe
  have followingLe := UInt64.le_iff_toNat_le.mp followingLe
  have firstLe : first ≤ startTime.toNat + due.toNat := by omega
  obtain ⟨n, l, attestation, indexed, vote, committees⟩ :=
    votes v slot committeeIndex _ afterBegin beforeEnd duty deadline m t₀ online
      (started.trans firstLe) (up _ deadline)
  exact ⟨slot + 1, startTime, following, _, n, l, attestation, indexed,
    nextOk, startOk, followingOk, deadline, firstLe,
    fits.before_boundary nextOk startOk followingOk deadline, by omega, vote, committees⟩

/-- Validated duty votes through a slot's end time give the duty votes of a slot range.

The range ends when its last slot does, and the votes of that slot are due before then. -/
theorem ValidatedDutyVotes.votesInSlots_direct
    {x : Framework.RealStsMulticastMultisetLog.Exec
      (honestNode config checks sources anchorState anchorBlock assignment genesisTimeMs anchor)}
    {Δ last : ℕ}
    (votes : ValidatedDutyVotes x last) (fits : DelayFits fork config genesisTimeMs Δ)
    {begin next : Slot} {endTime : UInt64}
    (endTimeOk : computeTimeAtSlotMs config genesisTimeMs next = .ok endTime)
    (complete : endTime.toNat ≤ last) :
    VotesInSlots x begin next := by
  intro a dutySlot committee deadline _ before assigned deadlineOk m t₀ online begun up
  have nextFits : dutySlot.toNat + (1 : UInt64).toNat < 2 ^ 64 := by
    have lt := UInt64.lt_iff_toNat_lt.mp before
    have bound := next.toNat_lt
    simp only [UInt64.toNat_one]
    omega
  have nextOk := addChecked_of_lt nextFits
  have nextLe : dutySlot + 1 ≤ next := by
    have lt := UInt64.lt_iff_toNat_lt.mp before
    have value := (addChecked_ok_iff.mp nextOk).2
    rw [UInt64.le_iff_toNat_le, value]
    simp only [UInt64.toNat_one]
    omega
  obtain ⟨following, followingOk, _, followingLe⟩ :=
    exists_timeAtSlotMs_of_le nextLe endTimeOk
  obtain ⟨startTime, startOk, _, _⟩ :=
    exists_timeAtSlotMs_of_le (UInt64.le_of_lt before) endTimeOk
  have dueBound := fits.before_boundary nextOk startOk followingOk deadlineOk
  refine votes a dutySlot committee deadline assigned deadlineOk m t₀ online begun ?_ up
  have followingLe := UInt64.le_iff_toNat_le.mp followingLe
  omega

/-- A statement of a validator honest at a step, on the wire there, was signed at an up step.

The validator signed it at an earlier step where it was up, at its own clock's reading there.

It may sign it there with its record and its store. -/
private theorem exists_maySign_up_of_signed_direct
    (x : Framework.RealStsMulticastMultisetLog.Exec
      (honestNode config checks sources anchorState anchorBlock assignment genesisTimeMs anchor))
    (unforgeable : UnforgeableOnRun x) {n : ℕ} {m : Message preset fork}
    (sent : m ∈ sentOf (x.cfg n)) {v : ValidatorIndex} {data : AttestationData}
    (signed : (v, data) ∈ statements config checks anchorState anchorBlock m)
    (honest : v ∉ (x.cfg n).adv) :
    ∃ k < n, ∃ l t, (x.cfg k).nodes v = some l ∧ (x.cfg k).clock v = some t ∧
      v ∉ (x.cfg k).crashed ∧
      MaySign config checks sources anchorState anchorBlock assignment genesisTimeMs v t
        l.st.view l.st.state data := by
  obtain ⟨k, before, e, fresh, -, carries, label, first⟩ :=
    exists_first_send_direct x unforgeable n m sent (v, data) signed honest
  have up := (Framework.RealStsMulticastMultisetLog.Step.up_honest (x.step k) (v := v)
    (label.elim .inl fun ⟨j, crash⟩ => .inr (.inr ⟨.tick, j, crash⟩))).2.1
  obtain ⟨l, t, known, clock, allowed⟩ := honestSends_of_tick x label fresh
  rcases allowed (v, data) carries rfl with ⟨earlier, seen, carried⟩ | duty
  · exact (first earlier (view_subset_sentOf x known seen) carried).elim
  · exact ⟨k, before, l, t, known, clock, up, duty⟩

/-- An honest signer's vote on the wire gives its duty vote, with its slot time and deadline.

The signer is not corrupted at the step of the wire read, and no envelope forges a vote.

The signer came online by the deadline; the vote is at the deadline, before the next slot starts. -/
private theorem exists_dutyVote_of_signed_direct
    (x : Framework.RealStsMulticastMultisetLog.Exec
      (honestNode config checks sources anchorState anchorBlock assignment genesisTimeMs anchor))
    (unforgeable : UnforgeableOnRun x) {Δ time : ℕ}
    (votes : ValidatedDutyVotes x time) (fits : DelayFits fork config genesisTimeMs Δ)
    {v : ValidatorIndex} {j : ℕ} (honest : v ∉ (x.cfg j).adv) {message : Message preset fork}
    {attestation : Attestation preset fork} (sent : message ∈ sentOf (x.cfg j))
    (signed : (v, attestation.data) ∈ statements config checks anchorState anchorBlock message)
    {next : Slot} {nextTime : UInt64}
    (nextOk : addChecked attestation.data.slot 1 = .ok next)
    (nextTimeOk : computeTimeAtSlotMs config genesisTimeMs next = .ok nextTime)
    (bound : nextTime.toNat ≤ time) :
    ∃ slotTime deadline,
      computeTimeAtSlotMs config genesisTimeMs attestation.data.slot = .ok slotTime ∧
      IsAttestationDeadline fork config genesisTimeMs attestation.data.slot deadline ∧
      (∃ m t₀, ComesOnlineAt x v m t₀ ∧ t₀ ≤ deadline) ∧
      attestation.data.target.epoch = computeEpochAtSlot preset attestation.data.slot ∧
      ∃ n l committee duty indexed,
        VoteAt x v attestation.data.slot committee deadline n l duty indexed ∧
        ∀ withTarget targetState,
          l.st.state.storeTargetCheckpointState config checks duty.data.target =
            .ok withTarget →
          withTarget.checkpointState duty.data.target = .ok targetState →
          checkAttestationCommittees targetState duty = .ok () := by
  -- The signer signed at the deadline of a duty of the slot of the vote, up at that step.
  obtain ⟨signer, -, l, t, known, clock, up, committee, assigned, deadlineOk, -, -, honestData,
    -⟩ := exists_maySign_up_of_signed_direct x unforgeable sent signed honest
  obtain ⟨_, _, _, _, _, _, _, _, made⟩ := honestData
  -- The duty's deadline is before the next slot starts, so the duty vote exists.
  have nextNat := (addChecked_ok_iff.mp nextOk).2
  simp only [UInt64.toNat_one] at nextNat
  obtain ⟨slotTime, slotTimeOk, -, -⟩ := exists_timeAtSlotMs_of_le
    (slot := attestation.data.slot) (UInt64.le_iff_toNat_le.mpr (by omega)) nextTimeOk
  have beforeBoundary := fits.before_boundary nextOk slotTimeOk nextTimeOk deadlineOk
  -- The signer came online before signing, at a reading no later than the deadline.
  obtain ⟨m, mLt, t₀, online⟩ := exists_comesOnlineAt_of_nodes x signer v (by simp [known])
  have started : t₀ ≤ t := le_clock_of_comesOnlineAt online mLt.le clock
  obtain ⟨n, l', duty, indexed, vote, committees⟩ := votes v _ committee _ assigned deadlineOk
    m t₀ online started (by omega) ⟨signer, clock, by simp [known], up⟩
  exact ⟨slotTime, _, slotTimeOk, deadlineOk, ⟨m, t₀, online, started⟩,
    target_epoch_eq_of_getAttestationData made, n, l', committee, duty, indexed, vote,
    committees⟩

/-- A latest vote held by a caller at a slot start gives the store of genesis to every validator.

The vote's signer is not corrupted at the caller's step, and no envelope forges a vote.

The vote is before the caller's slot, so the signer's duty vote has passed, on its own clock. -/
private theorem genesis_of_honest_latest_direct
    (x : Framework.RealStsMulticastMultisetLog.Exec
      (honestNode config checks sources anchorState anchorBlock assignment genesisTimeMs anchor))
    (unforgeable : UnforgeableOnRun x) {Δ time : ℕ}
    (votes : ValidatedDutyVotes x time) (fits : DelayFits fork config genesisTimeMs Δ)
    (anchored : getForkchoiceStore config anchorState anchorBlock = .ok anchor)
    {u v : ValidatorIndex} {n : ℕ} {lu : Framework.RealStsMulticastMultisetLog.Local _ _ _}
    (callerKnown : (x.cfg n).nodes u = some lu) {tu : ℕ}
    (_callerClock : (x.cfg n).clock u = some tu) (honest : v ∉ (x.cfg n).adv)
    (callerTime : tu ≤ time) {slot : Slot} {begin : UInt64}
    (slotOk : lu.st.state.getCurrentSlot config = .ok slot)
    (beginOk : computeTimeAtSlotMs config genesisTimeMs slot = .ok begin)
    (timeEq : tu = begin.toNat) {message : LatestMessage fork}
    (latest : lu.st.state.latestMessages[v]? = some message) (w : ValidatorIndex) :
    ∀ k lw, (x.cfg k).nodes w = some lw → lw.st.state.genesisTimeMs = genesisTimeMs := by
  obtain ⟨attestation, signedIn, seen, -, signed, _, past⟩ :=
    signed_origin_before_slot_direct x anchored callerKnown latest slotOk
  obtain ⟨nextOk, nextTime, nextTimeOk, nextLeNat⟩ := successor_time_of_past past beginOk
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, vote, _⟩ := exists_dutyVote_of_signed_direct x
    unforgeable votes fits honest (view_subset_sentOf x callerKnown seen) signed nextOk
    nextTimeOk (by omega)
  exact genesisTimeMs_eq_of_honest_direct x vote.known vote.genesis w

end EthLib.Consensus.Models.Network.Direct
