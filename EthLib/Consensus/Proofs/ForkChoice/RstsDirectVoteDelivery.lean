module

public import EthLib.Consensus.Proofs.ForkChoice.RstsDirectBlockDelivery
public import EthLib.Consensus.Proofs.ForkChoice.RstsDirectObligations
public import EthLib.Consensus.Proofs.ForkChoice.RstsDirectSigned
import all EthLib.Consensus.Proofs.ForkChoice.VoteDelivery

/-!
# Proofs: the delivery and the record of honest duty votes, on the runs of the rsts framework

A duty vote reaches a later honest receiver, which records it, or two honest stores collide.

The vote's tick and the receiver's tick are read at their real times, a delay apart.

The receiver is read at its ticks, after its restarts by the catch-up bound.

Its state and clock are read right after each of those ticks.

A voter honest at the last step read is honest at every earlier one, as corruption is permanent.
-/

@[expose] public section

namespace EthLib.Consensus.Models.Network.Direct

open Base Uint64 Models Serialization.Ssz

variable {preset : Preset} {fork : Fork}

variable {config : Config} {checks : SignatureChecks} {sources : BlockSources preset fork}
  {anchorState : BeaconState preset fork} {anchorBlock : BeaconBlock preset fork}
  {assignment : Assignment preset} {genesisTimeMs : UInt64} {anchor : Store preset fork}

/-! ## The record of a delivered duty vote -/

open Framework.RealStsMulticastMultisetLog in
/-- A delivered duty is recorded and retained at a receiver whose slot is in the recency window.

The recorded vote ranks at least as high as the duty vote, or bounded honest stores collide.

The receiver's current slot is past the vote's slot, and the vote's target epoch is recent there.

From Gloas, the anchor block must be at or before the slot of the anchor state. -/
theorem VoteAt.recorded_at_slot_direct
    {x : Exec (honestNode config checks sources anchorState anchorBlock assignment genesisTimeMs
      anchor)} {Δ ΔW ΔR : ℕ} (pos : 0 < Δ) (delivery : Delivery x 0 Δ ΔW)
    (hclock : ClockAtTime x.toObservedRun) (hacts : ActsWithinSkew 0 x.toObservedRun)
    (relays : RelaysWithin IsBlockOrEnvelope ΔR x)
    (anchorSlot : .glamsterdam ≤ fork → anchorBlock.slot ≤ anchorState.slot)
    (anchored : getForkchoiceStore config anchorState anchorBlock = .ok anchor) {last : ℕ}
    {v w : ValidatorIndex} {slot current : Slot} {committeeIndex : CommitteeIndex}
    {deadline n arrival endpoint : ℕ} {l : Local _ _ _}
    {attestation : Attestation preset fork} {indexed : IndexedAttestation preset fork}
    (vote : VoteAt x v slot committeeIndex deadline n l attestation indexed)
    (committees : ∀ withTarget targetState,
      l.st.state.storeTargetCheckpointState config checks attestation.data.target =
        .ok withTarget →
      withTarget.checkpointState attestation.data.target = .ok targetState →
      checkAttestationCommittees targetState attestation = .ok ())
    -- The receiver is read right after a tick, after its restarts by the catch-up bound.
    (acts : x.lbl arrival = .tick w) (restarts : RestartsBefore x 0 ΔW arrival w)
    {lw₀ lw : Local _ _ _} (receiverBefore : (x.cfg arrival).nodes w = some lw₀)
    (receiverKnown : (x.cfg (arrival + 1)).nodes w = some lw) {ta : ℕ}
    (receiverClock : (x.cfg (arrival + 1)).clock w = some ta)
    (currentOk : lw.st.state.getCurrentSlot config = .ok current)
    (recent : attestation.data.target.epoch = computeEpochAtSlot preset current ∨
      attestation.data.target.epoch = saturatingSub (computeEpochAtSlot preset current) 1)
    (past : attestation.data.slot < current)
    (late : max (x.stamp (n + 1)) 0 + (ΔR + Δ) ≤ x.stamp (arrival + 1))
    -- Its store right after the tick is up to date with its record right before it.
    (upToDate : UpToDate config checks sources ta lw₀.st.view lw.st.state)
    (counted : v ∉ lw.st.state.equivocatingIndices)
    -- The later step is a tick of the receiver too, after its restarts by the catch-up bound.
    --
    -- The receiver is read right after that tick too.
    (later : arrival ≤ endpoint) (endpointActs : x.lbl endpoint = .tick w)
    (endpointRestarts : RestartsBefore x 0 ΔW endpoint w) {le : Local _ _ _}
    (endpointKnown : (x.cfg (endpoint + 1)).nodes w = some le) (arrivalBound : ta ≤ last)
    {voted : BeaconBlock preset fork}
    (votedKnown : lw.st.state.blocks[attestation.data.beaconBlockRoot]? = some voted)
    (notFuture : voted.slot ≤ attestation.data.slot)
    (checkpoint : lw.st.state.getCheckpointBlock attestation.data.beaconBlockRoot
      attestation.data.target.epoch = .ok attestation.data.target.root) :
    (∃ message, le.st.state.latestMessages[v]? = some message ∧
      (LatestMessage.ofAttestation attestation).rank ≤ message.rank) ∨
    HonestCollision x last := by
  -- The voter's reading at its tick is at most the receiver's reading at its tick.
  have late₀ : max (x.stamp (n + 1)) ((0 : ℕ) : ℝ) + (ΔR + Δ) ≤ x.stamp (arrival + 1) := by
    rw [Nat.cast_zero]
    exact late
  have receiverClock₀ : (x.cfg arrival).clock w = some ta :=
    ((x.step_at arrival).clock_eq (by rw [acts]; intro _; simp) (by rw [acts]; simp)).symm.trans
      receiverClock
  have nBound : deadline ≤ last := (clock_le_of_stamp_le x hclock hacts vote.atTime acts
    receiverClock₀ (stamp_le_of_late x (Nat.le_succ n) late₀)).trans arrivalBound
  have voteLate : max (x.stamp (n + 1)) 0 + Δ ≤ x.stamp (arrival + 1) := by
    have : (0 : ℝ) ≤ ΔR := by positivity
    linarith
  -- From Gloas the payload check of the vote passes, as the receiver is a fixed point.
  have accepted : ((∃ after, lw.st.state.onAttestation config checks attestation false =
        .ok after) ∧ ReadsAttestation config checks lw.st.state attestation indexed) ∨
      HonestCollision x last := by
    by_cases gloas : .glamsterdam ≤ fork
    · rcases vote.validatePayloadVote_or_collision_direct pos delivery hclock hacts relays gloas
          (anchorSlot gloas) anchored acts restarts receiverBefore receiverKnown receiverClock late
          arrivalBound
          (fun _ _ mem accepted => upToDate.2 _ (.envelope mem accepted) ▸
            Store.onExecutionPayloadEnvelope_verified accepted) votedKnown with checked | collision
      · exact vote.accepted_at_slot_of_payloadVote_direct anchored committees receiverKnown
          currentOk recent past vote.atTime receiverClock arrivalBound nBound votedKnown notFuture
          (fun _ => checked) checkpoint
      · exact .inr collision
    · exact vote.accepted_at_slot_of_payloadVote_direct anchored committees receiverKnown currentOk
        recent past vote.atTime receiverClock arrivalBound nBound votedKnown notFuture
        (fun g => absurd g gloas) checkpoint
  rcases accepted with ⟨⟨after, accepted⟩, reads⟩ | collision
  swap
  · exact .inr collision
  exact .inl (vote.recorded_of_le_direct pos delivery acts restarts voteLate receiverBefore
    receiverKnown receiverClock upToDate accepted reads counted later endpointActs endpointRestarts
    endpointKnown)

open Framework.RealStsMulticastMultisetLog in
/-- A delivered duty is recorded and retained at the next slot, or bounded honest stores collide.

The recorded vote ranks at least as high as the duty vote.

From Gloas, the anchor block must be at or before the slot of the anchor state. -/
theorem VoteAt.recorded_at_next_slot_direct
    {x : Exec (honestNode config checks sources anchorState anchorBlock assignment genesisTimeMs
      anchor)} {Δ ΔW ΔR : ℕ} (pos : 0 < Δ) (delivery : Delivery x 0 Δ ΔW)
    (hclock : ClockAtTime x.toObservedRun) (hacts : ActsWithinSkew 0 x.toObservedRun)
    (relays : RelaysWithin IsBlockOrEnvelope ΔR x)
    (anchorSlot : .glamsterdam ≤ fork → anchorBlock.slot ≤ anchorState.slot)
    (anchored : getForkchoiceStore config anchorState anchorBlock = .ok anchor) {last : ℕ}
    {v w : ValidatorIndex} {slot next : Slot} {committeeIndex : CommitteeIndex}
    {deadline n arrival endpoint : ℕ} {l : Local _ _ _}
    {attestation : Attestation preset fork} {indexed : IndexedAttestation preset fork}
    (vote : VoteAt x v slot committeeIndex deadline n l attestation indexed)
    (committees : ∀ withTarget targetState,
      l.st.state.storeTargetCheckpointState config checks attestation.data.target =
        .ok withTarget →
      withTarget.checkpointState attestation.data.target = .ok targetState →
      checkAttestationCommittees targetState attestation = .ok ())
    (dataSlot : attestation.data.slot = slot)
    (nextOk : addChecked slot 1 = .ok next)
    -- The receiver is read right after a tick, after its restarts by the catch-up bound.
    (acts : x.lbl arrival = .tick w) (restarts : RestartsBefore x 0 ΔW arrival w)
    {lw₀ lw : Local _ _ _} (receiverBefore : (x.cfg arrival).nodes w = some lw₀)
    (receiverKnown : (x.cfg (arrival + 1)).nodes w = some lw) {ta : ℕ}
    (receiverClock : (x.cfg (arrival + 1)).clock w = some ta)
    (currentOk : lw.st.state.getCurrentSlot config = .ok next)
    (late : max (x.stamp (n + 1)) 0 + (ΔR + Δ) ≤ x.stamp (arrival + 1))
    -- Its store right after the tick is up to date with its record right before it.
    (upToDate : UpToDate config checks sources ta lw₀.st.view lw.st.state)
    (counted : v ∉ lw.st.state.equivocatingIndices)
    -- The later step is a tick of the receiver too, after its restarts by the catch-up bound.
    --
    -- The receiver is read right after that tick too.
    (later : arrival ≤ endpoint) (endpointActs : x.lbl endpoint = .tick w)
    (endpointRestarts : RestartsBefore x 0 ΔW endpoint w) {le : Local _ _ _}
    (endpointKnown : (x.cfg (endpoint + 1)).nodes w = some le) (arrivalBound : ta ≤ last)
    {voted : BeaconBlock preset fork}
    (votedKnown : lw.st.state.blocks[attestation.data.beaconBlockRoot]? = some voted)
    (notFuture : voted.slot ≤ slot)
    (checkpoint : lw.st.state.getCheckpointBlock attestation.data.beaconBlockRoot
      attestation.data.target.epoch = .ok attestation.data.target.root) :
    (∃ message, le.st.state.latestMessages[v]? = some message ∧
      (LatestMessage.ofAttestation attestation).rank ≤ message.rank) ∨
    HonestCollision x last := by
  have epoch : attestation.data.target.epoch = computeEpochAtSlot preset slot := by
    obtain ⟨_, _, _, _, _, _, _, _, made⟩ := vote.honestData
    exact dataSlot ▸ target_epoch_eq_of_getAttestationData made
  have past : attestation.data.slot < next := UInt64.lt_iff_toNat_lt.mpr (by
    have sum := (addChecked_ok_iff.mp (dataSlot ▸ nextOk)).2
    simp only [UInt64.toNat_one] at sum
    omega)
  exact vote.recorded_at_slot_direct pos delivery hclock hacts relays anchorSlot anchored
    committees acts restarts receiverBefore receiverKnown receiverClock currentOk
    ((epoch.trans (congrArg (computeEpochAtSlot preset) dataSlot).symm) ▸
      epoch_recent_at_next_slot (dataSlot ▸ nextOk))
    past late upToDate counted later endpointActs endpointRestarts endpointKnown arrivalBound
    votedKnown (dataSlot ▸ notFuture) checkpoint

/-! ## The latest vote of an honest duty, from a receiver's slot past the duty slot -/

open Framework.RealStsMulticastMultisetLog in
/-- Later, a receiver's latest message for a duty's validator is a vote from the duty slot or later.

The receiver is up to date right after a tick a delay after the vote, in a slot past the duty slot.

The epoch of that slot is the duty's epoch or the one after it.

Right after each later tick `k` this floor holds, or honest stores up to its reading collide. -/
theorem VoteAt.latest_signed_at_slot_direct
    {x : Exec (honestNode config checks sources anchorState anchorBlock assignment genesisTimeMs
      anchor)} {Δ ΔW ΔR : ℕ} (pos : 0 < Δ) (delivery : Delivery x 0 Δ ΔW)
    (hclock : ClockAtTime x.toObservedRun) (hacts : ActsWithinSkew 0 x.toObservedRun)
    (relays : RelaysWithin IsBlockOrEnvelope ΔR x) (unforgeable : UnforgeableOnRun x)
    (noCut : NoCrashDuring x.toObservedRun) (slots : 0 < config.SLOT_DURATION_MS)
    {k tk : ℕ} (admitted : BlocksAdmitted x 0 (ΔR + Δ) tk)
    (anchored : getForkchoiceStore config anchorState anchorBlock = .ok anchor)
    (anchorSlot : anchorBlock.slot = anchorState.slot)
    (anchorBoundary : isStartSlotAtEpoch preset anchorBlock.slot = .ok true)
    {v w : ValidatorIndex} {s : Slot} {c : CommitteeIndex} {d : ℕ}
    (deadline : IsAttestationDeadline fork config genesisTimeMs s d)
    -- These anchor and preset facts give each receiver the block of its finalized checkpoint.
    (sound : Invariant anchorState) (positive : 0 < preset.SLOTS_PER_EPOCH.toNat)
    (window : 2 * preset.SLOTS_PER_EPOCH.toNat ≤ preset.SLOTS_PER_HISTORICAL_ROOT.toNat)
    {n : ℕ} {l : Local _ _ _} {a : Attestation preset fork} {i : IndexedAttestation preset fork}
    {curr : Slot} (vote : VoteAt x v s c d n l a i)
    (committees : VoteCommittees (config := config) (checks := checks) l.st.state a)
    {due : UInt64} (dueOk : getAttestationDueMs config fork = .ok due)
    (inSlot : due < config.SLOT_DURATION_MS)
    -- No block with a zero state root is in the voter's store.
    (nonzero : ∀ (r : Root) (b : BeaconBlock preset fork), l.st.state.blocks[r]? = some b →
      b.stateRoot ≠ Vector.replicate 32 0)
    -- The receiver is read right after a tick `j`, after its restarts by the catch-up bound.
    {j : ℕ} (acts : x.lbl j = .tick w) (restarts : RestartsBefore x 0 ΔW j w)
    {lj : Local _ _ _} (receiverKnown : (x.cfg (j + 1)).nodes w = some lj) {tj : ℕ}
    (receiverClock : (x.cfg (j + 1)).clock w = some tj)
    (fixed : UpToDate config checks sources tj lj.st.view lj.st.state)
    (current : lj.st.state.getCurrentSlot config = .ok curr)
    -- The receiver's slot is past the duty slot, with the target epoch current or previous.
    (past : s < curr)
    (recent : computeEpochAtSlot preset s = computeEpochAtSlot preset curr ∨
      computeEpochAtSlot preset s = saturatingSub (computeEpochAtSlot preset curr) 1)
    (late : max (x.stamp (n + 1)) 0 + (ΔR + Δ) ≤ x.stamp (j + 1))
    -- The later step `k` is a tick of the receiver too, after its restarts by the catch-up bound.
    --
    -- The receiver is read right after that tick too.
    (later : j ≤ k) (laterActs : x.lbl k = .tick w) (laterRestarts : RestartsBefore x 0 ΔW k w)
    {lk : Local _ _ _} (laterKnown : (x.cfg (k + 1)).nodes w = some lk)
    (laterClock : (x.cfg (k + 1)).clock w = some tk)
    -- The voter is not corrupted at that step, so at no earlier one.
    (honest : v ∉ (x.cfg k).adv)
    -- The voter's store reads the receiver's held finalized checkpoint at the vote's block root.
    (compat : l.st.state.getCheckpointBlock a.data.beaconBlockRoot
      lj.st.state.finalizedCheckpoint.epoch = .ok lj.st.state.finalizedCheckpoint.root) :
    (∃ (a' : Attestation preset fork) (m : Message preset fork), m ∈ lk.st.view ∧
      (v, a'.data) ∈ statements config checks anchorState anchorBlock m ∧
      lk.st.state.latestMessages[v]? = some (LatestMessage.ofAttestation a') ∧ s ≤ a'.data.slot) ∨
    HonestCollision x tk := by
  have late₀ : max (x.stamp (n + 1)) ((0 : ℕ) : ℝ) + (ΔR + Δ) ≤ x.stamp (j + 1) := by
    rw [Nat.cast_zero]
    exact late
  have jBound : tj ≤ tk := own_clock_mono x receiverClock laterClock (Nat.succ_le_succ later)
  -- The voter's reading at its tick is at most the receiver's reading at its tick.
  have receiverClock₀ : (x.cfg j).clock w = some tj :=
    ((x.step_at j).clock_eq (by rw [acts]; intro _; simp) (by rw [acts]; simp)).symm.trans
      receiverClock
  have nBound : d ≤ tk := (clock_le_of_stamp_le x hclock hacts vote.atTime acts receiverClock₀
    (stamp_le_of_late x (Nat.le_succ n) late₀)).trans jBound
  -- The voter is not corrupted right after the later tick, which corrupts no one.
  have honestAfter : v ∉ (x.cfg (k + 1)).adv := by
    have kept : (x.cfg (k + 1)).adv = (x.cfg k).adv :=
      (x.step_at k).adv_eq (by rw [laterActs]; intro _; simp)
    rwa [kept]
  rcases blocksAgree_or_collision_direct x tk with agree | collision
  swap
  · exact .inr collision
  have forward := forwardReachable_direct x (fun _ => Store.ForwardReachable.anchor anchored)
  -- The voter holds the anchor block, so its state root is not zero.
  obtain ⟨_, -, anchorHeld⟩ := (forward n v l vote.known).1.reachable.anchor_known
  -- So the receiver holds the block of its finalized checkpoint.
  have known := (forward (j + 1) w lj receiverKnown).1.reachable.finalized_known sound
    (UInt64.le_of_eq anchorSlot) positive window (nonzero _ _ anchorHeld)
  -- The duty vote names a block that its voter holds, at the duty slot or earlier.
  obtain ⟨dataSlot, dataEpoch, head, headBlock, -, headKnown, dataRoot, notFuture⟩ :=
    vote.data_head_direct anchored (UInt64.le_of_eq anchorSlot) deadline dueOk inSlot
  -- Delayed admission delivers that block to the receiver.
  rcases blocks_of_partiallySynchronous_of_anchorSlot_direct x pos delivery hclock hacts relays
      (fun _ => UInt64.le_of_eq anchorSlot) admitted anchored vote.known acts restarts
      (known_before_tick_direct x acts).choose_spec receiverKnown receiverClock late₀ jBound
      (store_upToDate_with_record_before_of_after_direct x
        (known_before_tick_direct x acts).choose_spec receiverKnown fixed)
      known (dataRoot ▸ headKnown) compat with
    ⟨votedKnown, -⟩ | collision
  swap
  · exact .inr collision
  -- The receiver reads the vote's target as the voter does.
  have targetRead := vote.data_target_direct anchored anchorSlot anchorBoundary nonzero
  obtain ⟨targetBoundary, targetBlock, targetBoundaryOk, targetKnown, targetLe, _⟩ :=
    Store.isAncestor_of_getCheckpointBlock targetRead
  have targetAbove := (forward n v l vote.known).1.reachable.anchorSlot_le
    (UInt64.le_of_eq anchorSlot) targetKnown
  have receiverRead := Store.getCheckpointBlock_of_same_blocks
    (forward (j + 1) w lj receiverKnown).1.reachable
    (agree v w n (j + 1) l lj d tj vote.known vote.atTime nBound receiverKnown receiverClock
      jBound)
    targetBoundaryOk (UInt64.le_trans targetAbove targetLe) ⟨headBlock, votedKnown⟩ targetRead
  -- No honest store counts an honest validator as an equivocator.
  have anchorEmpty := Store.getForkchoiceStore_equivocatingIndices anchored
  have counted : v ∉ lj.st.state.equivocatingIndices := fun member =>
    honestAfter (x.adv_mono (Nat.succ_le_succ later) (equivocatingIndices_honest_direct x
      unforgeable noCut slots (fun _ => by simp [anchorEmpty]) (j + 1) receiverKnown v member))
  rcases vote.recorded_at_slot_direct pos delivery hclock hacts relays
      (fun _ => UInt64.le_of_eq anchorSlot) anchored committees acts restarts
      (known_before_tick_direct x acts).choose_spec receiverKnown
      receiverClock current (by rw [dataEpoch]; exact recent) (by rw [dataSlot]; exact past) late
      (store_upToDate_with_record_before_of_after_direct x
        (known_before_tick_direct x acts).choose_spec receiverKnown fixed)
      counted later laterActs laterRestarts laterKnown jBound votedKnown
      (by rw [dataSlot]; exact notFuture) receiverRead with
    ⟨latest, latestOk, rank⟩ | collision
  swap
  · exact .inr collision
  -- The latest vote has a signed origin, whose slot is at least the duty slot.
  obtain ⟨origin, m, seen, originEq, originSigned, -⟩ :=
    exists_signed_origin_of_latestMessages_direct x anchored laterKnown latestOk
  subst originEq
  exact .inl ⟨origin, m, seen, originSigned, latestOk, vote.slot_le_of_latest_rank_direct
    unforgeable noCut slots anchored dataSlot dataEpoch laterKnown honestAfter latestOk rank seen
    originSigned rfl⟩

open Framework.RealStsMulticastMultisetLog in
/-- Later, a receiver's latest message for a duty's validator is a vote from the duty slot or later.

The receiver is up to date right after a tick in the next slot, a delay after the vote's tick.

Right after each later tick `k` this floor holds, or honest stores up to its reading collide. -/
theorem VoteAt.latest_signed_at_next_slot_direct
    {x : Exec (honestNode config checks sources anchorState anchorBlock assignment genesisTimeMs
      anchor)} {Δ ΔW ΔR : ℕ} (pos : 0 < Δ) (delivery : Delivery x 0 Δ ΔW)
    (hclock : ClockAtTime x.toObservedRun) (hacts : ActsWithinSkew 0 x.toObservedRun)
    (relays : RelaysWithin IsBlockOrEnvelope ΔR x) (unforgeable : UnforgeableOnRun x)
    (noCut : NoCrashDuring x.toObservedRun) (slots : 0 < config.SLOT_DURATION_MS)
    {k tk : ℕ} (admitted : BlocksAdmitted x 0 (ΔR + Δ) tk)
    (anchored : getForkchoiceStore config anchorState anchorBlock = .ok anchor)
    (anchorSlot : anchorBlock.slot = anchorState.slot)
    (anchorBoundary : isStartSlotAtEpoch preset anchorBlock.slot = .ok true)
    {v w : ValidatorIndex} {s : Slot} {c : CommitteeIndex} {d : ℕ}
    {next : Slot} (nextOk : addChecked s 1 = .ok next)
    (deadline : IsAttestationDeadline fork config genesisTimeMs s d)
    -- These anchor and preset facts give each receiver the block of its finalized checkpoint.
    (sound : Invariant anchorState) (positive : 0 < preset.SLOTS_PER_EPOCH.toNat)
    (window : 2 * preset.SLOTS_PER_EPOCH.toNat ≤ preset.SLOTS_PER_HISTORICAL_ROOT.toNat)
    {n : ℕ} {l : Local _ _ _} {a : Attestation preset fork} {i : IndexedAttestation preset fork}
    (vote : VoteAt x v s c d n l a i)
    (committees : VoteCommittees (config := config) (checks := checks) l.st.state a)
    {due : UInt64} (dueOk : getAttestationDueMs config fork = .ok due)
    (inSlot : due < config.SLOT_DURATION_MS)
    -- No block with a zero state root is in the voter's store.
    (nonzero : ∀ (r : Root) (b : BeaconBlock preset fork), l.st.state.blocks[r]? = some b →
      b.stateRoot ≠ Vector.replicate 32 0)
    -- The receiver is read right after a tick `j`, after its restarts by the catch-up bound.
    {j : ℕ} (acts : x.lbl j = .tick w) (restarts : RestartsBefore x 0 ΔW j w)
    {lj : Local _ _ _} (receiverKnown : (x.cfg (j + 1)).nodes w = some lj) {tj : ℕ}
    (receiverClock : (x.cfg (j + 1)).clock w = some tj)
    (fixed : UpToDate config checks sources tj lj.st.view lj.st.state)
    (current : lj.st.state.getCurrentSlot config = .ok next)
    (late : max (x.stamp (n + 1)) 0 + (ΔR + Δ) ≤ x.stamp (j + 1))
    -- The later step `k` is a tick of the receiver too, after its restarts by the catch-up bound.
    --
    -- The receiver is read right after that tick too.
    (later : j ≤ k) (laterActs : x.lbl k = .tick w) (laterRestarts : RestartsBefore x 0 ΔW k w)
    {lk : Local _ _ _} (laterKnown : (x.cfg (k + 1)).nodes w = some lk)
    (laterClock : (x.cfg (k + 1)).clock w = some tk)
    -- The voter is not corrupted at that step, so at no earlier one.
    (honest : v ∉ (x.cfg k).adv)
    -- The voter's store reads the receiver's held finalized checkpoint at the vote's block root.
    (compat : l.st.state.getCheckpointBlock a.data.beaconBlockRoot
      lj.st.state.finalizedCheckpoint.epoch = .ok lj.st.state.finalizedCheckpoint.root) :
    (∃ (a' : Attestation preset fork) (m : Message preset fork), m ∈ lk.st.view ∧
      (v, a'.data) ∈ statements config checks anchorState anchorBlock m ∧
      lk.st.state.latestMessages[v]? = some (LatestMessage.ofAttestation a') ∧ s ≤ a'.data.slot) ∨
    HonestCollision x tk :=
  vote.latest_signed_at_slot_direct pos delivery hclock hacts relays unforgeable noCut slots
    admitted anchored anchorSlot anchorBoundary deadline sound positive window committees dueOk
    inSlot nonzero acts restarts receiverKnown receiverClock fixed current
    (UInt64.lt_iff_toNat_lt.mpr (by
      have sum := (addChecked_ok_iff.mp nextOk).2
      simp only [UInt64.toNat_one] at sum
      omega))
    (epoch_recent_at_next_slot nextOk) late later laterActs laterRestarts laterKnown laterClock
    honest compat

/-! ## The latest vote of an honest duty, in the window of its epoch -/

open Framework.RealStsMulticastMultisetLog in
/-- Up to date right after a tick in the two-epoch window, a receiver's latest message has the vote.

The duty is asked of a voter that came online by its deadline and is up where its clock reads it.

The receiver's tick `j` is past the duty slot, a delay after the deadline on the receiver's clock.

Right after each later tick `k` this floor holds, or honest stores up to its reading collide. -/
theorem latest_signed_in_window_direct
    {x : Exec (honestNode config checks sources anchorState anchorBlock assignment genesisTimeMs
      anchor)} {Δ ΔW ΔR : ℕ} (pos : 0 < Δ) (delivery : Delivery x 0 Δ ΔW)
    (hclock : ClockAtTime x.toObservedRun) (hacts : ActsWithinSkew 0 x.toObservedRun)
    (relays : RelaysWithin IsBlockOrEnvelope ΔR x) (unforgeable : UnforgeableOnRun x)
    (noCut : NoCrashDuring x.toObservedRun) (slots : 0 < config.SLOT_DURATION_MS)
    {k tk : ℕ} (admitted : BlocksAdmitted x 0 (ΔR + Δ) tk)
    (anchored : getForkchoiceStore config anchorState anchorBlock = .ok anchor)
    (anchorSlot : anchorBlock.slot = anchorState.slot)
    (anchorBoundary : isStartSlotAtEpoch preset anchorBlock.slot = .ok true)
    {v w : ValidatorIndex} {s : Slot} {c : CommitteeIndex} {d : ℕ}
    {next : Slot} (nextOk : addChecked s 1 = .ok next)
    (deadline : IsAttestationDeadline fork config genesisTimeMs s d)
    -- These anchor and preset facts give each receiver the block of its finalized checkpoint.
    (sound : Invariant anchorState) (positive : 0 < preset.SLOTS_PER_EPOCH.toNat)
    (window : 2 * preset.SLOTS_PER_EPOCH.toNat ≤ preset.SLOTS_PER_HISTORICAL_ROOT.toNat)
    (votes : VotesInSlots x s next) (duty : assignment.committee v s = some c)
    -- The voter came online by the deadline, and is up at a step where its clock reads it.
    {o t₀ : ℕ} (online : ComesOnlineAt x v o t₀) (started : t₀ ≤ d)
    (up : ∃ i, (x.cfg i).clock v = some d ∧ (x.cfg i).nodes v ≠ none ∧ v ∉ (x.cfg i).crashed)
    {following : UInt64}
    (followingOk : computeTimeAtSlotMs config genesisTimeMs next = .ok following)
    (fits : DelayFits fork config genesisTimeMs (ΔR + Δ))
    -- The receiver is read right after a tick `j`, after its restarts by the catch-up bound.
    {j : ℕ} (acts : x.lbl j = .tick w) (restarts : RestartsBefore x 0 ΔW j w)
    {lj : Local _ _ _} (receiverKnown : (x.cfg (j + 1)).nodes w = some lj) {tj : ℕ}
    (receiverClock : (x.cfg (j + 1)).clock w = some tj)
    (fixed : UpToDate config checks sources tj lj.st.view lj.st.state)
    {curr : Slot} (atSlot : lj.st.state.getCurrentSlot config = .ok curr)
    (past : s < curr)
    (recent : computeEpochAtSlot preset s = computeEpochAtSlot preset curr ∨
      computeEpochAtSlot preset s = saturatingSub (computeEpochAtSlot preset curr) 1)
    -- The receiver's clock reads at least the deadline plus the delay.
    (late : d + (ΔR + Δ) ≤ tj)
    -- The later step `k` is a tick of the receiver too, after its restarts by the catch-up bound.
    --
    -- The receiver is read right after that tick too.
    (later : j ≤ k) (laterActs : x.lbl k = .tick w) (laterRestarts : RestartsBefore x 0 ΔW k w)
    {lk : Local _ _ _} (laterKnown : (x.cfg (k + 1)).nodes w = some lk)
    (laterClock : (x.cfg (k + 1)).clock w = some tk)
    -- The voter is not corrupted at that step, so at no earlier one.
    (honest : v ∉ (x.cfg k).adv)
    -- Each duty vote's voter reads the finalized checkpoint the receiver holds after its tick `j`.
    (compat : ∀ n (l : Local _ _ _) a i, VoteAt x v s c d n l a i →
      l.st.state.getCheckpointBlock (Attestation.data a).beaconBlockRoot
        lj.st.state.finalizedCheckpoint.epoch = .ok lj.st.state.finalizedCheckpoint.root)
    -- No block with a zero state root is in the store of a duty vote's voter.
    (nonzero : ∀ n (l : Local _ _ _) a i, VoteAt x v s c d n l a i →
      ∀ (r : Root) (b : BeaconBlock preset fork), l.st.state.blocks[r]? = some b →
        b.stateRoot ≠ Vector.replicate 32 0) :
    (∃ (a' : Attestation preset fork) (m : Message preset fork), m ∈ lk.st.view ∧
      (v, a'.data) ∈ statements config checks anchorState anchorBlock m ∧
      lk.st.state.latestMessages[v]? = some (LatestMessage.ofAttestation a') ∧ s ≤ a'.data.slot) ∨
    HonestCollision x tk := by
  have below : s < next := UInt64.lt_iff_toNat_lt.mpr (by
    have sum := (addChecked_ok_iff.mp nextOk).2
    simp only [UInt64.toNat_one] at sum
    omega)
  obtain ⟨n, l, a, i, vote, committees⟩ :=
    votes v s c d (UInt64.le_refl s) below duty deadline o t₀ online started up
  have ⟨startTime, due, startOk, dueOk, _⟩ := deadline
  have inSlot := fits.due_lt_slot nextOk startOk followingOk dueOk
  -- The bound on the receiver's clock gives it in real time, from the vote's tick at the deadline.
  have lateReal : max (x.stamp (n + 1)) 0 + (ΔR + Δ) ≤ x.stamp (j + 1) := by
    have receiverClock₀ : (x.cfg j).clock w = some tj :=
      ((x.step_at j).clock_eq (by rw [acts]; intro _; simp) (by rw [acts]; simp)).symm.trans
        receiverClock
    have converted := deadline_le_of_clocks x hclock hacts (GST := 0) (Δ := ΔR + Δ) vote.atTime
      vote.tick receiverClock₀ (by simpa using late)
    push_cast at converted
    exact converted
  exact vote.latest_signed_at_slot_direct pos delivery hclock hacts relays unforgeable noCut slots
    admitted anchored anchorSlot anchorBoundary deadline sound positive window committees dueOk
    inSlot (nonzero n l a i vote) acts restarts receiverKnown receiverClock fixed atSlot past recent
    lateReal later laterActs laterRestarts laterKnown laterClock honest (compat n l a i vote)

end EthLib.Consensus.Models.Network.Direct
