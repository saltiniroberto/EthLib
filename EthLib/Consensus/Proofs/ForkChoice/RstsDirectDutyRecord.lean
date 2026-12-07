module

public import EthLib.Consensus.Proofs.ForkChoice.RstsDirectVoteDelivery
public import EthLib.Consensus.Proofs.ForkChoice.RstsDirectPins

/-!
# Proofs: the latest vote of an honest duty from the next slot start, on rsts runs

A duty vote reaches a receiver up to date at the next slot start, which records it.

Otherwise two honest stores collide.

The vote's tick and the receiver's tick are read at their real times, a delay apart.

The receiver is read right after its ticks, after its restarts by the catch-up bound.
-/

@[expose] public section

namespace EthLib.Consensus.Models.Network.Direct

open Base Uint64 Models Serialization.Ssz

variable {preset : Preset} {fork : Fork}

variable {config : Config} {checks : SignatureChecks} {sources : BlockSources preset fork}
  {anchorState : BeaconState preset fork} {anchorBlock : BeaconBlock preset fork}
  {assignment : Assignment preset} {genesisTimeMs : UInt64} {anchor : Store preset fork}

/-! ## The latest vote of an honest duty at the next slot -/

open Framework.RealStsMulticastMultisetLog in
/-- Up to date at the next slot start, a receiver's latest message is a vote from the duty slot on.

The duty is asked of a voter that came online by its deadline and is up where its clock reads it.

The receiver is read right after a tick where its clock reads the next slot start.

Right after each later tick `k` this floor holds, or honest stores up to its reading collide. -/
theorem latest_signed_of_duty_direct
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
    -- The receiver is read right after a tick `j` where its clock reads the next slot start.
    --
    -- Each duty vote's voter reads the finalized checkpoint the receiver then holds.
    (boundary : ∃ (j : ℕ) (lj : Local _ _ _), j ≤ k ∧ x.lbl j = .tick w ∧
      RestartsBefore x 0 ΔW j w ∧ (x.cfg (j + 1)).nodes w = some lj ∧
      (x.cfg (j + 1)).clock w = some following.toNat ∧
      UpToDate config checks sources following.toNat lj.st.view lj.st.state ∧
      ∀ n (l : Local _ _ _) a i, VoteAt x v s c d n l a i →
        l.st.state.getCheckpointBlock (Attestation.data a).beaconBlockRoot
          lj.st.state.finalizedCheckpoint.epoch = .ok lj.st.state.finalizedCheckpoint.root)
    -- The later step `k` is a tick of the receiver too, after its restarts by the catch-up bound.
    --
    -- The receiver is read right after that tick too.
    (laterActs : x.lbl k = .tick w) (laterRestarts : RestartsBefore x 0 ΔW k w)
    {lk : Local _ _ _} (laterKnown : (x.cfg (k + 1)).nodes w = some lk)
    (laterClock : (x.cfg (k + 1)).clock w = some tk)
    -- The voter is not corrupted at that step, so at no earlier one.
    (honest : v ∉ (x.cfg k).adv)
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
  obtain ⟨j, lj, later, acts, restarts, receiverKnown, receiverClock, fixed, compat⟩ := boundary
  have ⟨startTime, due, startOk, dueOk, _⟩ := deadline
  have inSlot := fits.due_lt_slot nextOk startOk followingOk dueOk
  have current := getCurrentSlot_of_slot_start_direct x slots receiverKnown receiverClock
    (genesisTimeMs_eq_of_honest_direct x vote.known vote.genesis w (j + 1) lj receiverKnown)
    followingOk rfl fixed
  have beforeBoundary := fits.before_boundary nextOk startOk followingOk deadline
  -- The deadline on the voter's clock and the slot start on the receiver's are real times.
  have lateReal : max (x.stamp (n + 1)) 0 + (ΔR + Δ) ≤ x.stamp (j + 1) := by
    have receiverClock₀ : (x.cfg j).clock w = some following.toNat :=
      ((x.step_at j).clock_eq (by rw [acts]; intro _; simp) (by rw [acts]; simp)).symm.trans
        receiverClock
    have converted := deadline_le_of_clocks x hclock hacts (GST := 0) (Δ := ΔR + Δ) vote.atTime
      vote.tick receiverClock₀ (by simpa using beforeBoundary.le)
    push_cast at converted
    exact converted
  exact vote.latest_signed_at_next_slot_direct pos delivery hclock hacts relays unforgeable noCut
    slots admitted anchored anchorSlot anchorBoundary nextOk deadline sound positive window
    committees dueOk inSlot (nonzero n l a i vote) acts restarts receiverKnown receiverClock fixed
    current lateReal later laterActs laterRestarts laterKnown laterClock honest
    (compat n l a i vote)

open Framework.RealStsMulticastMultisetLog in
/-- Under prompt processing, a later receiver's latest message is a vote from the duty slot on.

The receiver came online by the next slot start and is up at a step where its clock reads it.

It is restarted long enough before its ticks at slot starts after `since`, up to its later tick `k`.

Right after that tick this floor holds, or honest stores up to its reading collide. -/
theorem latest_signed_of_prompt_direct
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
    (fits : DelayFits fork config genesisTimeMs (ΔR + Δ)) (prompt : Prompt x tk)
    -- The receiver came online by the next slot start, and is up where its clock reads it.
    {m t₁ : ℕ} (receiverOnline : ComesOnlineAt x w m t₁) (receiverStarted : t₁ ≤ following.toNat)
    (upAt : ∃ i, (x.cfg i).clock w = some following.toNat ∧ (x.cfg i).nodes w ≠ none ∧
      w ∉ (x.cfg i).crashed)
    -- The receiver is read right after a later tick `k`, after its restarts by the catch-up bound.
    (laterActs : x.lbl k = .tick w) (laterRestarts : RestartsBefore x 0 ΔW k w)
    {lk : Local _ _ _} (laterKnown : (x.cfg (k + 1)).nodes w = some lk)
    (laterClock : (x.cfg (k + 1)).clock w = some tk) (after : following.toNat < tk)
    -- It is restarted long enough before its ticks at the slot starts after `since`, up to then.
    --
    -- The next slot start is after `since`.
    {since : ℕ} (restartsSlots : RestartsFromSlots x 0 ΔW w since tk)
    (sinceBefore : since < following.toNat)
    -- The voter is not corrupted at that step, so at no earlier one.
    (honest : v ∉ (x.cfg k).adv)
    -- Each duty vote's voter reads the finalized checkpoint the receiver holds at the slot start.
    --
    -- The receiver is read right after a tick where its clock reads the next slot start.
    (compat : ∀ j (lj : Local _ _ _), x.lbl j = .tick w → RestartsBefore x 0 ΔW j w →
      (x.cfg (j + 1)).nodes w = some lj → (x.cfg (j + 1)).clock w = some following.toNat →
      UpToDate config checks sources following.toNat lj.st.view lj.st.state →
      ∀ n (l : Local _ _ _) a i, VoteAt x v s c d n l a i →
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
  -- The receiver is up to date right after a tick at the start of the next slot.
  obtain ⟨j, lj, acts, receiverKnown, receiverClock, fixed⟩ :=
    prompt w next following followingOk m t₁ receiverOnline receiverStarted after.le upAt
  -- That tick is before `k`, since its own clock reads less there.
  have later : j ≤ k := by
    by_contra! beyond
    have back := own_clock_mono x laterClock receiverClock (by omega)
    omega
  -- It is a tick at a slot start up to the later reading, so its restarts are early enough.
  have restarts := restartsSlots next following followingOk sinceBefore after.le j acts
    receiverClock
  exact latest_signed_of_duty_direct pos delivery hclock hacts relays unforgeable noCut slots
    admitted anchored anchorSlot anchorBoundary nextOk deadline sound positive window votes duty
    online started up followingOk fits
    ⟨j, lj, later, acts, restarts, receiverKnown, receiverClock, fixed,
      compat j lj acts restarts receiverKnown receiverClock fixed⟩
    laterActs laterRestarts laterKnown laterClock honest nonzero

end EthLib.Consensus.Models.Network.Direct
