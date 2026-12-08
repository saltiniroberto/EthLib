module

public import EthLib.Consensus.Proofs.ForkChoice.RstsDirectWitnessRuns
public import EthLib.Consensus.Proofs.ForkChoice.RstsDirectBlockDelivery
public import EthLib.Consensus.Proofs.ForkChoice.RstsDirectDelivery
public import EthLib.Consensus.Proofs.ForkChoice.RstsDirectObligations
public import EthLib.Consensus.Proofs.ForkChoice.RstsDirectTime
public import EthLib.Consensus.Proofs.ForkChoice.RstsDirectStore
public import Mathlib.Data.FinEnum
import EthLib.Consensus.Proofs.HonestAggregation
import EthLib.Consensus.Proofs.Signing
import EthLib.Consensus.Proofs.Time
import EthLib.Consensus.Proofs.ForkChoice.BlockStates
import EthLib.Consensus.Proofs.ForkChoice.StoreEntries
import EthLib.Consensus.Proofs.Transition.Block
import EthLib.Consensus.Proofs.Transition.PayloadInputs
import EthLib.Consensus.Proofs.Transition.Slot
import all EthLib.Consensus.Proofs.ForkChoice.HonestProposal

/-!
# Proofs: runs of the rsts framework that meet the premises of the end results on runs

Honest validators that vote, propose and receive have runs that meet the premises on runs.

The premises are those of the end results stated directly on runs of the rsts framework.

In each run one honest validator acts, and every other validator is corrupted from the start.

The validator comes online at time zero, and its clock moves on before it acts.
-/

@[expose] public section

namespace EthLib.Consensus.Models.Network.Direct

open Base Uint64 Models Serialization.Ssz Framework.RealStsMulticastMultisetLog

variable {preset : Preset} {fork : Fork} {config : Config} {sources : BlockSources preset fork}

/-! ## A run where an honest validator votes -/

/-- The slot at a time inside the first slot after genesis is zero. -/
private theorem computeSlotAtTimeMs_inside {config : Config} {genesisTimeMs due : UInt64}
    (inSlot : due < config.SLOT_DURATION_MS)
    (fits : genesisTimeMs.toNat + due.toNat < 2 ^ 64) :
    computeSlotAtTimeMs config genesisTimeMs (genesisTimeMs.toNat + due.toNat).toUInt64 =
      .ok 0 := by
  have round : (genesisTimeMs.toNat + due.toNat).toUInt64.toNat =
      genesisTimeMs.toNat + due.toNat := by
    simp only [Nat.toUInt64_eq, UInt64.toNat_ofNat']
    exact Nat.mod_eq_of_lt fits
  exact EthLib.Consensus.computeSlotAtTimeMs_inside
    (by simp [computeTimeAtSlotMs, Uint64.mulChecked, Uint64.addChecked,
      bind, Except.bind, genesisTimeMs.toNat_lt]) round inSlot

/-- Before Electra, a store reads a vote with the first seat of a committee as that seat alone.

The store holds the state of the target, and the committee is that of the data there. -/
private theorem readsAttestation_firstSeat {config : Config} {store : Store preset fork}
    {state : BeaconState preset fork} (before : fork < .pectra)
    {attestation : Attestation preset fork}
    (stored : store.checkpointStates[attestation.data.target]? = some state)
    {committee : Array ValidatorIndex}
    (committeeOk : getBeaconCommittee state 0 0 = .ok committee)
    (slotZero : attestation.data.slot = 0) (indexZero : attestation.data.index = 0)
    {v : ValidatorIndex} (first : committee[0]? = some v)
    (bits : attestation.aggregationBits.bits =
      Array.ofFn fun seat : Fin committee.size => decide (seat.val = 0)) :
    ∃ indexed, ReadsAttestation config .acceptAll store attestation indexed ∧
      indexed.attestingIndices.data.toList = [v] := by
  have notElectra : ¬ .pectra ≤ fork := Nat.not_le_of_lt before
  have notGloas : fork < .glamsterdam := Nat.lt_trans before (by decide)
  -- The store holds the state of the target, so it keeps itself.
  have contains : store.checkpointStates.contains attestation.data.target := by
    rw [Std.TreeMap.contains_eq_isSome_getElem?, stored]
    rfl
  have targetOk :
      store.storeTargetCheckpointState config .acceptAll attestation.data.target = .ok store := by
    simp [Store.storeTargetCheckpointState, contains, pure, Except.pure]
  have stateOk : store.checkpointState attestation.data.target = .ok state := by
    simp [Store.checkpointState, stored, pure, Except.pure]
  -- The bits set the first seat alone, which the validator holds.
  obtain ⟨seated, member⟩ := Array.getElem?_eq_some_iff.mp first
  obtain ⟨attesters, attestersOk⟩ :=
    committeeAttesters_ok (bits := attestation.aggregationBits.bits) (committee := committee)
      (by simp [bits])
  have attestersEq : sortedSet attesters = [v] := by
    refine eq_singleton_of_pairwise_lt (sortedSet_sorted _) fun index => ?_
    rw [mem_sortedSet, mem_committeeAttesters_iff attestersOk, bits]
    constructor
    · rintro ⟨seat, inside, rfl, set⟩
      simp only [Array.getD_eq_getD_getElem?, Array.getElem?_ofFn, inside, ↓reduceDIte,
        Option.getD_some, decide_eq_true_eq, Nat.zero_add] at set
      subst set
      exact member
    · rintro rfl
      exact ⟨0, seated, member, by simp [seated]⟩
  have indicesOk : getAttestingIndices state attestation = .ok [v] := by
    rw [getAttestingIndices_of_lt_electra before]
    simp only [slotZero, indexZero, committeeOk, attestersOk, bind, Except.bind, pure,
      Except.pure, attestersEq]
  obtain ⟨indexed, indexedOk, indices, -, -⟩ :=
    getIndexedAttestation_of_getAttestingIndices indicesOk
  have single : indexed.attestingIndices.data.toList = [v] := by
    rw [indices]
  refine ⟨indexed, ⟨store, state, targetOk, stateOk, indexedOk, ?_⟩, single⟩
  -- The validator sits in a committee, so it is in the registry, and every signature passes.
  obtain ⟨validator, found, -⟩ :=
    (mem_getActiveValidatorIndices (BeaconState.registryWithinLimit_of_lt notGloas state)).mp
      (mem_getActiveValidatorIndices_of_getBeaconCommittee committeeOk
        (member ▸ Array.getElem_mem seated))
  obtain ⟨domain, domainOk⟩ := computeDomain_total config DOMAIN_BEACON_ATTESTER
    (state.forkVersions.versionAt indexed.data.target.epoch)
    state.genesisValidatorsRoot
  obtain ⟨root, rootOk⟩ := computeSigningRoot_total indexed.data domain
  have sortedOne : sortedSet [v] = [v] := by
    simp [sortedSet, keepNew]
  have notGloas' : ¬ .glamsterdam ≤ fork := Nat.not_le_of_lt notGloas
  simp [isValidIndexedAttestation, single, sortedOne, notGloas', getValidator, found, getDomain,
    domainOk, rootOk, liftAccessor, liftSsz, SignatureChecks.acceptAll, bind, Except.bind, pure,
    Except.pure, Except.mapError]

/-- Before Electra, a state passes the committee check of a vote of the first committee of slot 0.

The vote is of index zero, its target is in the epoch of slot zero, its bits fit the committee. -/
private theorem checkAttestationCommittees_firstCommittee {state : BeaconState preset fork}
    (before : fork < .pectra) {attestation : Attestation preset fork}
    {committee : Array ValidatorIndex}
    (committeeOk : getBeaconCommittee state 0 0 = .ok committee)
    (slotZero : attestation.data.slot = 0) (indexZero : attestation.data.index = 0)
    (targetEpoch : attestation.data.target.epoch = computeEpochAtSlot preset 0)
    (bits : attestation.aggregationBits.bits.size = committee.size) :
    checkAttestationCommittees state attestation = .ok () := by
  have notElectra : ¬ .pectra ≤ fork := Nat.not_le_of_lt before
  obtain ⟨active, shuffled, shuffleOk⟩ := attesterShuffle_ok_of_getBeaconCommittee committeeOk
  have checked := getActiveValidatorIndicesChecked_of_attesterShuffle shuffleOk
  simp only [attesterShuffle, bind_ok_iff] at shuffleOk
  obtain ⟨_, _, indices, indicesOk, rest⟩ := shuffleOk
  rw [checked] at indicesOk
  cases indicesOk
  simp only [liftArith, mapError_ok_iff, pure, Except.pure, Except.ok.injEq,
    Prod.mk.injEq] at rest
  obtain ⟨count, countOk, -⟩ := rest
  have countOk' : Uint64.ofNatChecked
      (getActiveValidatorIndices state (computeEpochAtSlot preset 0)).length = .ok count := by
    simpa using countOk
  have positive : (0 : UInt64) < committeeCountOf preset count := by
    rw [committeeCountOf]
    generalize min preset.MAX_COMMITTEES_PER_SLOT
      (count / preset.SLOTS_PER_EPOCH / preset.TARGET_COMMITTEE_SIZE) = q
    show 0 < (if 1 ≤ q then q else 1)
    split
    · exact UInt64.lt_of_lt_of_le (by decide : (0 : UInt64) < 1) ‹_›
    · decide
  simp [checkAttestationCommittees, notElectra, getCommitteeCountPerSlotChecked, targetEpoch,
    checked, countOk', liftAccessor, liftArith, slotZero, indexZero, committeeOk, bits, positive,
    ensure, bind, Except.bind, pure, Except.pure, Except.mapError]

/-- A slot's start is at least the time of genesis, so it is not zero when genesis is not. -/
private theorem computeTimeAtSlotMs_ne_zero {genesisTimeMs : UInt64}
    (positive : 0 < genesisTimeMs.toNat) {slot : Slot} {start : UInt64}
    (startOk : computeTimeAtSlotMs config genesisTimeMs slot = .ok start) : start.toNat ≠ 0 := by
  simp only [computeTimeAtSlotMs, bind_ok_iff] at startOk
  obtain ⟨_, -, summed⟩ := startOk
  have sum := (addChecked_ok_iff.mp summed).2
  omega

/-- Honest validators that vote have a run of the rsts framework that meets the premises on runs.

In it one honest validator comes online at time zero, then votes at the deadline of slot zero.

Every other validator is corrupted from the start. The validator's duty is asked, and done.

It is witnessed for every delay, and for every delay after a restart up to the deadline. -/
theorem exists_votes_execution_direct {anchorState : BeaconState preset fork}
    {anchorBlock : BeaconBlock preset fork} {store : Store preset fork}
    -- The store starts from an anchor.
    (anchored : getForkchoiceStore config anchorState anchorBlock = .ok store)
    -- The block and the state of the anchor sit at slot zero.
    (stateZero : anchorState.slot = 0) (blockZero : anchorBlock.slot = 0)
    -- The fork is before Electra.
    (before : fork < .pectra)
    -- The anchor block does not name its own root as its parent.
    (parent : ∀ root, SszType.hashTreeRoot anchorBlock = .ok root → anchorBlock.parentRoot ≠ root)
    {committee : Array ValidatorIndex}
    -- The committee is the first committee of slot zero, in the anchor state.
    (committeeOk : getBeaconCommittee anchorState 0 0 = .ok committee) {v : ValidatorIndex}
    -- The validator `v` holds the first seat of that committee.
    --
    -- That committee fits in the bits of an attestation.
    (first : committee[0]? = some v) (small : committee.size ≤ maxAttesters preset fork)
    (slots : 0 < config.SLOT_DURATION_MS) {due : UInt64}
    -- The attestation deadline of slot zero falls inside the slot.
    (dueOk : getAttestationDueMs config fork = .ok due) (inSlot : due < config.SLOT_DURATION_MS)
    -- That deadline fits in 64 bits.
    (fits : store.genesisTimeMs.toNat + due.toNat < 2 ^ 64)
    -- Genesis is after time zero, when the validator comes online.
    (genesisLater : 0 < store.genesisTimeMs.toNat)
    -- The delay after a restart is at most the deadline.
    {Δ ΔW : ℕ} (room : ΔW ≤ store.genesisTimeMs.toNat + due.toNat) :
    ∃ x : Exec (honestNode config .acceptAll sources anchorState anchorBlock
        (Assignment.single v 0 0) store.genesisTimeMs store),
      -- Every validator but `v` is corrupted from the start.
      (∀ k, (x.cfg k).adv = Finset.univ.erase v) ∧
      -- The run meets the delivery, one shared clock and no crash during a reaction.
      Delivery x 0 Δ ΔW ∧ ClockAtTime x.toObservedRun ∧ ActsWithinSkew 0 x.toObservedRun ∧
      NoCrashDuring x.toObservedRun ∧
      -- No statement of an honest validator is forged, and every held block is admitted.
      UnforgeableOnRun x ∧ (∀ D last, BlocksAdmitted x 0 D last) ∧
      -- The validator does its duty to vote, its vote passes the committee check.
      Votes 0 x ∧ VotesInSlots x 0 1 ∧
      -- The validator is up to date at each slot start up to the deadline.
      Prompt x (store.genesisTimeMs.toNat + due.toNat) ∧
      ValidatedDutyVotes x (store.genesisTimeMs.toNat + due.toNat) ∧
      -- The duty is asked: the validator comes online a delay after a restart before the deadline.
      (∃ o t₀, ComesOnlineAt x v o t₀ ∧ t₀ + ΔW ≤ store.genesisTimeMs.toNat + due.toNat) ∧
      -- The validator is up at a step where its clock reads the deadline.
      (∃ i, (x.cfg i).clock v = some (store.genesisTimeMs.toNat + due.toNat) ∧
        (x.cfg i).nodes v ≠ none ∧ v ∉ (x.cfg i).crashed) ∧
      -- The validator votes at the deadline, a delay after its restart.
      (∃ n l attestation indexed, VoteAt x v 0 0 (store.genesisTimeMs.toNat + due.toNat) n l
        attestation indexed ∧ RestartsBefore x 0 ΔW n v) ∧
      -- The stores stay reachable.
      ∀ k l, (x.cfg k).nodes v = some l →
        Store.Reachable config anchorState anchorBlock l.st.state := by
  obtain ⟨anchorRoot, blockRooted, checkpoints⟩ := getForkchoiceStore_checkpointStates anchored
  have stored : store.checkpointStates[(⟨getCurrentEpoch anchorState, anchorRoot⟩ : Checkpoint)]? =
      some anchorState := by
    simp [checkpoints]
  -- The anchor sits at slot zero, so the clock of the store starts at genesis.
  have clock : store.timeMs = store.genesisTimeMs := by
    have timeOk := (getForkchoiceStore_timeMs anchored).2
    have bounded := UInt64.toNat_lt store.genesisTimeMs
    simp [stateZero, computeTimeAtSlotMs, Uint64.mulChecked, Uint64.addChecked, bind,
      Except.bind, bounded] at timeOk
    exact timeOk.symm
  obtain ⟨anchorRoot', blockRooted', blocks, states⟩ := getForkchoiceStore_maps anchored
  obtain ⟨anchorRoot'', blockRooted'', -, -, justified, finalized, -, -⟩ :=
    getForkchoiceStore_anchor anchored
  rw [blockRooted, Except.ok.injEq] at blockRooted' blockRooted''
  subst blockRooted' blockRooted''
  have notGloas : fork < .glamsterdam := Nat.lt_trans before (by decide)
  have epochZero : getCurrentEpoch anchorState = 0 := by
    simp [getCurrentEpoch, computeEpochAtSlot, stateZero]
  -- The validator ticks its store to the deadline, which stays in slot zero.
  set deadline := store.genesisTimeMs.toNat + due.toNat with deadlineDef
  set ticked : Store preset fork := { store with timeMs := deadline.toUInt64 } with tickedDef
  have startSlot : store.getCurrentSlot config = .ok 0 :=
    stateZero ▸ getCurrentSlot_getForkchoiceStore slots anchored
  have slotted : computeSlotAtTimeMs config store.genesisTimeMs deadline.toUInt64 = .ok 0 :=
    computeSlotAtTimeMs_inside inSlot fits
  have tickedSlot : ticked.getCurrentSlot config = .ok 0 := by
    rw [Store.getCurrentSlot, show ticked.timeMs = deadline.toUInt64 from rfl,
      show ticked.genesisTimeMs = store.genesisTimeMs from rfl, slotted]
    rfl
  have onTicked : store.onTick config deadline.toUInt64 = .ok ticked :=
    onTick_sameSlot startSlot slotted
  have tickedTime : ticked.timeMs.toNat = deadline := by
    simp only [ticked, Nat.toUInt64_eq, UInt64.toNat_ofNat']
    exact Nat.mod_eq_of_lt fits
  have upToDate : UpToDate config .acceptAll sources deadline ∅ ticked := by
    refine ⟨tickedTime, fun after handles => ?_⟩
    cases handles with
    | tick _ _ ticks =>
      rw [show deadline.toUInt64 = ticked.timeMs from rfl, onTick_timeMs tickedSlot] at ticks
      exact (Except.ok.inj ticks).symm
    | _ => simp_all
  -- The head of the ticked store is the anchor, and the vote follows from it.
  have head : ticked.getHead config = .ok ⟨anchorRoot, .pending⟩ :=
    getHead_anchor notGloas blocks states justified finalized tickedSlot stateZero blockZero
      (parent _ blockRooted)
  let data : AttestationData :=
    { slot := 0, index := 0, beaconBlockRoot := anchorRoot
      source := anchorState.currentJustifiedCheckpoint
      target := ⟨getCurrentEpoch anchorState, anchorRoot⟩ }
  have honestData : HonestVoteData config .acceptAll ticked 0 0 data := by
    refine ⟨_, anchorBlock, anchorState, anchorState, head, by simp [ticked, blocks], ?_,
      by simp [lookaheadState, stateZero, pure, Except.pure], ?_⟩
    · simp [Store.blockState, ticked, states, pure, Except.pure]
    · have notElectra : ¬ .pectra ≤ fork := Nat.not_le_of_lt before
      have notGloas' : ¬ .glamsterdam ≤ fork := Nat.not_le_of_lt notGloas
      simp [getAttestationData, attestationDataIndex, notElectra, notGloas',
        getEpochBoundaryBlockRoot, computeStartSlotAtEpoch, epochZero, stateZero, data,
        Uint64.mulChecked, bind, Except.bind, pure, Except.pure, Except.mapError]
  -- The attestation sets the bit of the first seat of the committee.
  let attestation : Attestation preset fork :=
    { aggregationBits :=
        ⟨Array.ofFn fun seat : Fin committee.size => decide (seat.val = 0),
          fun _ => by simpa using small⟩
      data, signature := default
      committeeBits := fun electra => absurd electra (Nat.not_le_of_lt before) }
  obtain ⟨indexed, reads, single⟩ : ∃ indexed,
      ReadsAttestation config .acceptAll ticked attestation indexed ∧
        indexed.attestingIndices.data.toList = [v] :=
    readsAttestation_firstSeat (config := config) (store := ticked) (attestation := attestation)
      before stored committeeOk rfl rfl first rfl
  have statementData : ∀ x ∈ statements config .acceptAll anchorState anchorBlock
      (.attestation attestation), x.2 = data := by
    intro x mem
    obtain ⟨_, read, -, ⟨_, targetState, -, -, readIndexed, -⟩, member⟩ := mem
    rw [member.2]
    -- The read succeeds, so the signers have a value, and the indexed form keeps the data.
    cases computed : getAttestingIndices targetState attestation with
    | error failure =>
      rw [← getIndexedAttestation_eq_error_iff, readIndexed] at computed
      cases computed
    | ok attesters =>
      obtain ⟨indexed', indexedOk, -, sameData, -⟩ :=
        getIndexedAttestation_of_getAttestingIndices computed
      rw [readIndexed, Except.ok.injEq] at indexedOk
      rw [indexedOk, sameData]
  have deadlineOk : IsAttestationDeadline fork config store.genesisTimeMs 0 deadline := by
    refine ⟨store.genesisTimeMs, due, ?_, dueOk, rfl⟩
    have bounded := UInt64.toNat_lt store.genesisTimeMs
    simp [computeTimeAtSlotMs, Uint64.mulChecked, Uint64.addChecked, bind, Except.bind, bounded]
  have maySign : MaySign config .acceptAll sources anchorState anchorBlock
      (Assignment.single v 0 0) store.genesisTimeMs v deadline ∅
      ticked data :=
    ⟨0, by simp [data, Assignment.single], deadlineOk, rfl, upToDate, honestData, by simp⟩
  -- The store reads the target state of the vote as the anchor state, which passes the check.
  have committees :
      VoteCommittees (config := config) (checks := .acceptAll) ticked attestation := by
    intro withTarget targetState targetOk stateOk
    have contains : ticked.checkpointStates.contains attestation.data.target := by
      rw [Std.TreeMap.contains_eq_isSome_getElem?]
      change (store.checkpointStates[
        (⟨getCurrentEpoch anchorState, anchorRoot⟩ : Checkpoint)]?).isSome
      rw [stored]
      rfl
    simp only [Store.storeTargetCheckpointState, contains, ↓reduceIte, pure, Except.pure,
      Except.ok.injEq] at targetOk
    subst targetOk
    have read : ticked.checkpointState attestation.data.target = .ok anchorState := by
      simp [Store.checkpointState, ticked, attestation, data, stored, pure, Except.pure]
    rw [read, Except.ok.injEq] at stateOk
    subst stateOk
    exact checkAttestationCommittees_firstCommittee before committeeOk rfl rfl
      (by simp [attestation, data, getCurrentEpoch, stateZero]) (by simp [attestation])
  -- The run sets the clock, starts the voter, sets the clock to the deadline, ticks, votes.
  have notMem : v ∉ (Finset.univ.erase v : Finset ValidatorIndex) := Finset.notMem_erase v _
  have honest : ∀ u, u ∉ (Finset.univ.erase v : Finset ValidatorIndex) → u = v := by
    intro u outside
    by_contra other
    exact outside (Finset.mem_erase.mpr ⟨other, Finset.mem_univ u⟩)
  have moves : Handles config .acceptAll sources deadline ∅ store ticked :=
    .tick (by rw [clock]; omega) fits onTicked
  have sends : HonestSends config .acceptAll sources anchorState anchorBlock
      (Assignment.single v 0 0) store.genesisTimeMs v deadline ∅ ticked
      (.attestation attestation) := by
    intro x mem _
    refine .inr ?_
    rw [statementData x mem]
    simpa using maySign
  have later : 0 < deadline := by omega
  let x := upRun (honestForkChoice config .acceptAll sources anchorState anchorBlock
    (Assignment.single v 0 0) store.genesisTimeMs) (fun _ => store) (Finset.univ.erase v) v
    0 deadline ticked (.attestation attestation) notMem later moves sends
  have f := fun n => upCfg_fields (P := honestForkChoice config .acceptAll sources anchorState
    anchorBlock (Assignment.single v 0 0) store.genesisTimeMs) (start := fun _ => store)
    (A := Finset.univ.erase v) (v := v) (t₀ := 0) (d := deadline) (s₁ := ticked)
    (m := .attestation attestation) n
  obtain ⟨atTick, atSend, atClock⟩ := upRun_send (P := honestForkChoice config .acceptAll sources
    anchorState anchorBlock (Assignment.single v 0 0) store.genesisTimeMs) (start := fun _ => store)
    (hv := notMem) (later := later) (moves := moves) (sends := sends)
  have known : (x.cfg 4).nodes v = some ⟨⟨ticked, ∅⟩, ⟨ticked, ∅⟩⟩ := by
    change (upCfg _ _ _ v 0 deadline ticked _ 4).nodes v = _
    simp [(f 4).2.2.2.2.2.2]
  have vote : VoteAt x v 0 0 deadline 4 ⟨⟨ticked, ∅⟩, ⟨ticked, ∅⟩⟩ attestation indexed :=
    { tick := atTick
      known := known
      sends := ⟨_, atSend, rfl⟩
      atTime := atClock
      genesis := rfl
      upToDate := upToDate
      honestData := honestData
      reads := reads
      alone := single }
  -- A duty asked of a validator is the duty of `v` at the deadline of slot zero.
  have asked : ∀ u slot committeeIndex time,
      (Assignment.single v 0 0 : Assignment preset).committee u slot = some committeeIndex →
      IsAttestationDeadline fork config store.genesisTimeMs slot time →
      u = v ∧ slot = 0 ∧ committeeIndex = 0 ∧ time = deadline := by
    intro u slot committeeIndex time assigned atDeadline
    simp only [Assignment.single] at assigned
    split_ifs at assigned with zero
    obtain ⟨rfl, rfl⟩ := zero
    obtain ⟨start, due', started, dued, rfl⟩ := atDeadline
    obtain ⟨start', due'', started', dued', atTime'⟩ := deadlineOk
    rw [started, Except.ok.injEq] at started'
    rw [dued, Except.ok.injEq] at dued'
    subst started' dued'
    exact ⟨rfl, rfl, (Option.some.inj assigned).symm, atTime'.symm⟩
  refine ⟨x, fun k => (f k).1, upRun_delivery 0 Δ ΔW, upRun_clockAtTime, upRun_actsWithinSkew,
    upRun_noCrashDuring, ?_, ?_, ?_, ?_, ?_, ?_, ⟨1, 0, upRun_comesOnlineAt, by omega⟩,
    ⟨4, atClock, by simp [known], by
      change v ∉ (upCfg _ _ _ v 0 deadline ticked _ 4).crashed
      simp [(f 4).2.1]⟩,
    ⟨4, _, attestation, indexed, vote, upRun_restartsBefore (by omega) (.inr rfl)⟩,
    fun k l hl => (reachable_direct x (fun _ => .anchor anchored) k v l hl).1⟩
  · -- The only send is the vote of `v`, whose statements are its own.
    intro i e he s _ hs hne
    obtain ⟨-, rfl⟩ := upRun_sent_new he
    rw [show (x.cfg i).adv = Finset.univ.erase v from (f i).1] at hs
    exact absurd (honest _ hs) hne
  · -- No record on the run holds a block.
    intro _ _ u _ n _ lv _ _ hn _ _ _ signedBlock _ _ held
    by_cases same : v = u
    · subst same
      change (upCfg _ _ _ v 0 deadline ticked _ n).nodes v = _ at hn
      rw [(f n).2.2.2.2.2.2] at hn
      split_ifs at hn <;> cases hn <;> simp at held
    · change (upCfg _ _ _ v 0 deadline ticked _ n).nodes u = _ at hn
      rw [((f n).2.2.2.1 u same).1] at hn
      cases hn
  · intro u slot committeeIndex time assigned atDeadline _ _ _ _ _ _
    obtain ⟨rfl, rfl, rfl, rfl⟩ := asked u slot committeeIndex time assigned atDeadline
    exact ⟨4, _, attestation, indexed, vote⟩
  · intro u slot committeeIndex time _ _ assigned atDeadline _ _ _ _ _
    obtain ⟨rfl, rfl, rfl, rfl⟩ := asked u slot committeeIndex time assigned atDeadline
    exact ⟨4, _, attestation, indexed, vote, committees⟩
  · -- The only slot start where `v` is up, up to the deadline, is the deadline, after its tick.
    intro w slot start startOk o t₀' _ _ le ⟨i, hc, hn, _⟩
    by_cases same : v = w
    · subst same
      change (upCfg _ _ _ v 0 deadline ticked _ i).clock v = _ at hc
      rw [(f i).2.2.2.2.2.1] at hc
      have nonzero := computeTimeAtSlotMs_ne_zero genesisLater startOk
      split_ifs at hc with h0 h2
      · simp only [Option.some.injEq] at hc
        omega
      · simp only [Option.some.injEq] at hc
        refine ⟨3, ⟨⟨ticked, ∅⟩, ⟨ticked, ∅⟩⟩, rfl, known, ?_, ?_⟩
        · change (upCfg _ _ _ v 0 deadline ticked _ 4).clock v = _
          simp only [(f 4).2.2.2.2.2.1]
          simp only [OfNat.ofNat_ne_zero, ↓reduceIte, Nat.reduceLeDiff, Option.some.injEq]
          omega
        · have : start.toNat = deadline := by omega
          rw [this]
          exact upToDate
    · exact absurd ((f i).2.2.2.1 w same).1 hn
  · intro u slot committeeIndex time assigned atDeadline _ _ _ _ _ _
    obtain ⟨rfl, rfl, rfl, rfl⟩ := asked u slot committeeIndex time assigned atDeadline
    exact ⟨4, _, attestation, indexed, vote, committees⟩

end EthLib.Consensus.Models.Network.Direct
