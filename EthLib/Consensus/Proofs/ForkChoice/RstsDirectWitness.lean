module

public import EthLib.Consensus.Proofs.ForkChoice.RstsDirectWitnessRuns
public import EthLib.Consensus.Proofs.ForkChoice.RstsDirectBlockDelivery
public import EthLib.Consensus.Proofs.ForkChoice.RstsDirectDelivery
public import EthLib.Consensus.Proofs.ForkChoice.RstsDirectObligations
public import EthLib.Consensus.Proofs.ForkChoice.RstsDirectProposes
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

Honest validators that vote, propose, receive or run the fork choice have such runs.

The premises are those of the end results stated directly on runs of the rsts framework.

In each run one honest validator acts, and no other validator is ever up.

The validator comes online at time zero, and acts at the readings its duties name.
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

/-- A slot's start is at least the time of genesis. -/
private theorem genesis_le_computeTimeAtSlotMs {genesisTimeMs : UInt64} {slot : Slot}
    {start : UInt64} (startOk : computeTimeAtSlotMs config genesisTimeMs slot = .ok start) :
    genesisTimeMs.toNat ≤ start.toNat := by
  simp only [computeTimeAtSlotMs, bind_ok_iff] at startOk
  obtain ⟨_, -, summed⟩ := startOk
  have sum := (addChecked_ok_iff.mp summed).2
  omega

/-- The anchor store's clock is at genesis, in slot zero, and up to date there with an empty view.
-/
private theorem anchor_stores {anchorState : BeaconState preset fork}
    {anchorBlock : BeaconBlock preset fork} {store : Store preset fork}
    (anchored : getForkchoiceStore config anchorState anchorBlock = .ok store)
    (stateZero : anchorState.slot = 0) (slots : 0 < config.SLOT_DURATION_MS) :
    store.timeMs = store.genesisTimeMs ∧ store.getCurrentSlot config = .ok 0 ∧
      IsSlotStart config store.genesisTimeMs 0 store.genesisTimeMs.toNat ∧
      UpToDate config .acceptAll sources store.genesisTimeMs.toNat ∅ store := by
  -- The anchor sits at slot zero, so the clock of the store starts at genesis.
  have clock : store.timeMs = store.genesisTimeMs := by
    have timeOk := (getForkchoiceStore_timeMs anchored).2
    have bounded := UInt64.toNat_lt store.genesisTimeMs
    simp [stateZero, computeTimeAtSlotMs, Uint64.mulChecked, Uint64.addChecked, bind,
      Except.bind, bounded] at timeOk
    exact timeOk.symm
  have startSlot : store.getCurrentSlot config = .ok 0 :=
    stateZero ▸ getCurrentSlot_getForkchoiceStore slots anchored
  refine ⟨clock, startSlot, ⟨store.genesisTimeMs, ?_, rfl⟩, by rw [clock], fun after handles => ?_⟩
  · have bounded := UInt64.toNat_lt store.genesisTimeMs
    simp [computeTimeAtSlotMs, Uint64.mulChecked, Uint64.addChecked, bind, Except.bind, bounded]
  · cases handles with
    | tick _ _ ticks =>
      rw [Nat.toUInt64_eq, UInt64.ofNat_toNat, ← clock, onTick_timeMs startSlot] at ticks
      exact (Except.ok.inj ticks).symm
    | _ => simp_all

/-- The stores of a validator that votes at the deadline of slot zero, from the anchor store.

It ticks its store to the deadline, and its vote there passes the committee check. -/
private theorem vote_stores {anchorState : BeaconState preset fork}
    {anchorBlock : BeaconBlock preset fork} {store : Store preset fork}
    (anchored : getForkchoiceStore config anchorState anchorBlock = .ok store)
    (stateZero : anchorState.slot = 0) (blockZero : anchorBlock.slot = 0)
    (before : fork < .pectra)
    (parent : ∀ root, SszType.hashTreeRoot anchorBlock = .ok root → anchorBlock.parentRoot ≠ root)
    {committee : Array ValidatorIndex}
    (committeeOk : getBeaconCommittee anchorState 0 0 = .ok committee) {v : ValidatorIndex}
    (first : committee[0]? = some v) (small : committee.size ≤ maxAttesters preset fork)
    (slots : 0 < config.SLOT_DURATION_MS) {due : UInt64}
    (dueOk : getAttestationDueMs config fork = .ok due) (inSlot : due < config.SLOT_DURATION_MS)
    (fits : store.genesisTimeMs.toNat + due.toNat < 2 ^ 64) :
    ∃ (ticked : Store preset fork) (attestation : Attestation preset fork)
      (indexed : IndexedAttestation preset fork),
      ticked.genesisTimeMs = store.genesisTimeMs ∧
      UpToDate config .acceptAll sources (store.genesisTimeMs.toNat + due.toNat) ∅ ticked ∧
      HonestVoteData config .acceptAll ticked 0 0 attestation.data ∧
      ReadsAttestation config .acceptAll ticked attestation indexed ∧
      indexed.attestingIndices.data.toList = [v] ∧
      Handles config .acceptAll sources (store.genesisTimeMs.toNat + due.toNat) ∅ store ticked ∧
      HonestSends config .acceptAll sources anchorState anchorBlock (Assignment.single v 0 0)
        store.genesisTimeMs v (store.genesisTimeMs.toNat + due.toNat) ∅ ticked
        (.attestation attestation) ∧
      VoteCommittees (config := config) (checks := .acceptAll) ticked attestation ∧
      IsAttestationDeadline fork config store.genesisTimeMs 0
        (store.genesisTimeMs.toNat + due.toNat) := by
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
  have moves : Handles config .acceptAll sources deadline ∅ store ticked :=
    .tick (by rw [clock]; omega) fits onTicked
  have sends : HonestSends config .acceptAll sources anchorState anchorBlock
      (Assignment.single v 0 0) store.genesisTimeMs v deadline ∅ ticked
      (.attestation attestation) := by
    intro x mem _
    refine .inr ?_
    rw [statementData x mem]
    simpa using maySign
  exact ⟨ticked, attestation, indexed, rfl, upToDate, honestData, reads, single, moves, sends,
    committees, deadlineOk⟩

/-- With the deadline inside its slot, slot zero's start is the only slot start up to the deadline.
-/
private theorem only_slot_zero {genesis due : UInt64}
    (inSlot : due < config.SLOT_DURATION_MS) (slot : Slot) (start : UInt64)
    (hs : computeTimeAtSlotMs config genesis slot = .ok start)
    (le : start.toNat ≤ genesis.toNat + due.toNat) : start.toNat = genesis.toNat := by
  have hd : due.toNat < config.SLOT_DURATION_MS.toNat := UInt64.lt_iff_toNat_lt.mp inSlot
  by_cases hm : slot.toNat * config.SLOT_DURATION_MS.toNat < 18446744073709551616
  · have hmul : (slot * config.SLOT_DURATION_MS).toNat =
        slot.toNat * config.SLOT_DURATION_MS.toNat := by
      rw [UInt64.toNat_mul]
      exact Nat.mod_eq_of_lt hm
    by_cases ha :
        genesis.toNat + slot.toNat * config.SLOT_DURATION_MS.toNat % 18446744073709551616 <
          18446744073709551616
    · simp [computeTimeAtSlotMs, Uint64.mulChecked, Uint64.addChecked, bind, Except.bind, hm, ha]
        at hs
      subst hs
      have hadd : (genesis + slot * config.SLOT_DURATION_MS).toNat =
          genesis.toNat + slot.toNat * config.SLOT_DURATION_MS.toNat := by
        rw [Nat.mod_eq_of_lt hm] at ha
        rw [UInt64.toNat_add, hmul]
        exact Nat.mod_eq_of_lt ha
      rw [hadd] at le ⊢
      rcases Nat.eq_zero_or_pos slot.toNat with h0 | hpos
      · simp [h0]
      · have := Nat.le_mul_of_pos_left config.SLOT_DURATION_MS.toNat hpos
        omega
    · simp [computeTimeAtSlotMs, Uint64.mulChecked, Uint64.addChecked, bind, Except.bind, hm, ha]
        at hs
  · simp [computeTimeAtSlotMs, Uint64.mulChecked, bind, Except.bind, hm] at hs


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
  obtain ⟨ticked, attestation, indexed, genesis, upToDateT, honestData, reads, single, moves,
    sends, committees, deadlineOk⟩ := vote_stores (sources := sources) anchored stateZero
    blockZero before parent committeeOk first small slots dueOk inSlot fits
  obtain ⟨-, -, -, upToDate⟩ := anchor_stores (sources := sources) anchored stateZero slots
  set deadline := store.genesisTimeMs.toNat + due.toNat with deadlineDef
  have notMem : v ∉ (Finset.univ.erase v : Finset ValidatorIndex) := Finset.notMem_erase v _
  have honest : ∀ u, u ∉ (Finset.univ.erase v : Finset ValidatorIndex) → u = v := by
    intro u outside
    by_contra other
    exact outside (Finset.mem_erase.mpr ⟨other, Finset.mem_univ u⟩)
  have later : 0 ≤ deadline := Nat.zero_le _
  -- The run sets the clock, starts the voter and ticks, reaches the deadline, ticks, votes.
  let x := upRun (honestForkChoice config .acceptAll sources anchorState anchorBlock
    (Assignment.single v 0 0) store.genesisTimeMs) (fun _ => store) (Finset.univ.erase v) v 0
    deadline ticked (.attestation attestation) notMem later moves sends
  have f := fun n => upCfg_fields (P := honestForkChoice config .acceptAll sources anchorState
    anchorBlock (Assignment.single v 0 0) store.genesisTimeMs) (start := fun _ => store)
    (A := Finset.univ.erase v) (v := v) (t₀ := 0) (d := deadline) (s₁ := ticked)
    (m := .attestation attestation) n
  obtain ⟨-, first, firstClock⟩ := upRun_first (P := honestForkChoice config .acceptAll sources
    anchorState anchorBlock (Assignment.single v 0 0) store.genesisTimeMs)
    (start := fun _ => store) (hv := notMem) (later := later) (moves := moves) (sends := sends)
  obtain ⟨atTick, atSend, atClock⟩ := upRun_send (P := honestForkChoice config .acceptAll sources
    anchorState anchorBlock (Assignment.single v 0 0) store.genesisTimeMs)
    (start := fun _ => store) (hv := notMem) (later := later) (moves := moves) (sends := sends)
  have known : (x.cfg 5).nodes v = some ⟨⟨ticked, ∅⟩, ⟨ticked, ∅⟩⟩ := by
    change (upCfg _ _ _ v 0 deadline ticked _ 5).nodes v = _
    simp [(f 5).2.2.2.2.2.2]
  have vote : VoteAt x v 0 0 deadline 5 ⟨⟨ticked, ∅⟩, ⟨ticked, ∅⟩⟩ attestation indexed :=
    { tick := atTick
      known := known
      sends := ⟨_, atSend, rfl⟩
      atTime := atClock
      genesis := genesis
      upToDate := upToDateT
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
    ⟨5, atClock, by simp [known], by
      change v ∉ (upCfg _ _ _ v 0 deadline ticked _ 5).crashed
      simp [(f 5).2.1]⟩,
    ⟨5, _, attestation, indexed, vote, upRun_restartsBefore (by omega) (.inr rfl)⟩,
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
    exact ⟨5, _, attestation, indexed, vote⟩
  · intro u slot committeeIndex time _ _ assigned atDeadline _ _ _ _ _
    obtain ⟨rfl, rfl, rfl, rfl⟩ := asked u slot committeeIndex time assigned atDeadline
    exact ⟨5, _, attestation, indexed, vote, committees⟩
  · -- The only slot start up to the deadline is genesis.
    --
    -- Its clock reads it at zero, after the tick from the anchor store, or at the deadline.
    intro w slot start startOk o t₀' _ _ le ⟨i, hc, hn, _⟩
    by_cases same : v = w
    · subst same
      have atGenesis := only_slot_zero inSlot slot start startOk le
      change (upCfg _ _ _ v 0 deadline ticked _ i).clock v = _ at hc
      rw [(f i).2.2.2.2.2.1] at hc
      have reading : start.toNat = 0 ∨ deadline ≤ start.toNat := by
        split_ifs at hc <;> simp only [Option.some.injEq] at hc <;> omega
      rcases reading with zero | late
      · refine ⟨2, ⟨⟨store, ∅⟩, ⟨store, ∅⟩⟩, rfl, first, by rw [firstClock, zero], ?_⟩
        rw [atGenesis]
        exact upToDate
      · have atDeadline : start.toNat = deadline := by omega
        refine ⟨4, ⟨⟨ticked, ∅⟩, ⟨ticked, ∅⟩⟩, rfl, known, by rw [atClock, atDeadline], ?_⟩
        rw [atDeadline]
        exact upToDateT
    · exact absurd ((f i).2.2.2.1 w same).1 hn
  · intro u slot committeeIndex time assigned atDeadline _ _ _ _ _ _
    obtain ⟨rfl, rfl, rfl, rfl⟩ := asked u slot committeeIndex time assigned atDeadline
    exact ⟨5, _, attestation, indexed, vote, committees⟩

/-! ## Runs where an honest validator proposes -/

/-- The stores of an honest proposer of slot one, as in the witness of a proposal on executions.

It ticks its store to the start of slot one, where its store names it the proposer.

The block handler accepts its block there. The facts are those of that witness's proof. -/
private theorem proposal_stores {anchorState : BeaconState preset fork}
    {anchorBlock : BeaconBlock preset fork} {store : Store preset fork}
    (anchored : getForkchoiceStore config anchorState anchorBlock = .ok store)
    (stateZero : anchorState.slot = 0) (blockZero : anchorBlock.slot = 0)
    (before : fork < .bellatrix) {signed : SignedBeaconBlock preset fork}
    (slotOne : signed.message.slot = 1)
    (onAnchor : SszType.hashTreeRoot anchorBlock = .ok signed.message.parentRoot)
    (parent : anchorBlock.parentRoot ≠ signed.message.parentRoot) {root : Root}
    (rooted : SszType.hashTreeRoot signed.message = .ok root)
    (fresh : root ≠ signed.message.parentRoot) {post : BeaconState preset fork}
    (transition : stateTransition config .acceptAll sources.engine anchorState signed = .ok post)
    (noAttestations : signed.message.body.attestations.data = #[])
    (noSlashings : signed.message.body.attesterSlashings.data = #[])
    (slots : 0 < config.SLOT_DURATION_MS) (epochs : 1 < preset.SLOTS_PER_EPOCH) {due : UInt64}
    (dueOk : getAttestationDueMs config fork = .ok due) {start : ℕ}
    (startDef : start = store.genesisTimeMs.toNat + config.SLOT_DURATION_MS.toNat)
    (fits : start < 2 ^ 64) :
    ∃ ticked taken : Store preset fork,
      computeTimeAtSlotMs config store.genesisTimeMs 1 = .ok start.toUInt64 ∧
      store.getCurrentSlot config = .ok 0 ∧ store.timeMs.toNat = store.genesisTimeMs.toNat ∧
      store.onTick config start.toUInt64 = .ok ticked ∧
      ticked.timeMs.toNat = start ∧ ticked.genesisTimeMs = store.genesisTimeMs ∧
      ticked.getCurrentSlot config = .ok 1 ∧
      UpToDate config .acceptAll sources start ∅ ticked ∧
      IsProposer config .acceptAll ticked 1 signed.message.proposerIndex ∧
      (∃ head parentBlock, ticked.getHead config = .ok head ∧
        head.root = signed.message.parentRoot ∧
        ticked.blocks[signed.message.parentRoot]? = some parentBlock ∧
        Store.parentPayloadStatus signed.message parentBlock = head.payloadStatus ∧
        ticked.getShufflingDependentRoot head.root (computeEpochAtSlot preset 1) =
          .ok signed.message.parentRoot ∧
        ticked.getShufflingDependentRoot signed.message.parentRoot
          (computeEpochAtSlot preset 1) = .ok signed.message.parentRoot) ∧
      ticked.blocks.contains root = false ∧
      ticked.onBlock config .acceptAll sources signed = .ok taken ∧
      Store.SameClock ticked taken ∧ taken.blocks[root]? = some signed.message ∧
      (∀ other block, taken.blocks[other]? = some block → block.slot = 1 → other = root) ∧
      statements config .acceptAll anchorState anchorBlock (.block signed) = ∅ := by
  subst startDef
  have notGloas : fork < .glamsterdam := Nat.lt_trans before (by decide)
  have notGloas' : ¬ .glamsterdam ≤ fork := Nat.not_le_of_lt notGloas
  have notBellatrix : ¬ .bellatrix ≤ fork := Nat.not_le_of_lt before
  have notDeneb : ¬ .dencun ≤ fork := fun h => notBellatrix (Nat.le_trans (by decide) h)
  set parentRoot := signed.message.parentRoot with parentRootDef
  obtain ⟨anchorRoot, blockRooted, blocks, states⟩ := getForkchoiceStore_maps anchored
  obtain ⟨anchorRoot', blockRooted', -, -, justified, finalized, -, -⟩ :=
    getForkchoiceStore_anchor anchored
  rw [blockRooted, Except.ok.injEq] at blockRooted' onAnchor
  subst blockRooted' onAnchor
  -- The anchor sits at slot zero, so the clock of the store starts at genesis.
  have clock : store.timeMs = store.genesisTimeMs := by
    have timeOk := (getForkchoiceStore_timeMs anchored).2
    have bounded := UInt64.toNat_lt store.genesisTimeMs
    simp [stateZero, computeTimeAtSlotMs, Uint64.mulChecked, Uint64.addChecked, bind,
      Except.bind, bounded] at timeOk
    exact timeOk.symm
  have epochZero : getCurrentEpoch anchorState = 0 := by
    simp [getCurrentEpoch, computeEpochAtSlot, stateZero]
  -- Slot one starts at the time `start`, one slot after genesis.
  set start := store.genesisTimeMs.toNat + config.SLOT_DURATION_MS.toNat with startDef
  have round : start.toUInt64.toNat = start := by
    simp only [Nat.toUInt64_eq, UInt64.toNat_ofNat']
    exact Nat.mod_eq_of_lt fits
  have startOk : computeTimeAtSlotMs config store.genesisTimeMs 1 = .ok start.toUInt64 := by
    have bounded := UInt64.toNat_lt config.SLOT_DURATION_MS
    have sum : store.genesisTimeMs + config.SLOT_DURATION_MS = start.toUInt64 :=
      UInt64.toNat_inj.mp (by rw [UInt64.toNat_add, round]; exact Nat.mod_eq_of_lt fits)
    have fits' : store.genesisTimeMs.toNat + config.SLOT_DURATION_MS.toNat < 2 ^ 64 := fits
    simp [computeTimeAtSlotMs, Uint64.mulChecked, Uint64.addChecked, bind, Except.bind, bounded,
      sum]
    exact fits'
  have slotted : computeSlotAtTimeMs config store.genesisTimeMs start.toUInt64 = .ok 1 :=
    EthLib.Consensus.computeSlotAtTimeMs_inside (due := 0) startOk (by simp [round]) slots
  have startSlot : store.getCurrentSlot config = .ok 0 :=
    stateZero ▸ getCurrentSlot_getForkchoiceStore slots anchored
  -- The validator ticks its store to the start of slot one.
  obtain ⟨ticked, tickedDef⟩ : ∃ ticked : Store preset fork,
      ticked = { store with timeMs := start.toUInt64
                            proposerBoostRoot := Vector.replicate 32 0 } :=
    ⟨_, rfl⟩
  have onTicked : store.onTick config start.toUInt64 = .ok ticked :=
    tickedDef ▸ onTick_slotOne startSlot startOk slotted epochs
  have tickedBlocks : ticked.blocks =
      (∅ : Std.TreeMap Root (BeaconBlock preset fork)).insert parentRoot anchorBlock := by
    rw [tickedDef, ← blocks]
  have tickedStates : ticked.blockStates =
      (∅ : Std.TreeMap Root (BeaconState preset fork)).insert parentRoot anchorState := by
    rw [tickedDef, ← states]
  have tickedGenesis : ticked.genesisTimeMs = store.genesisTimeMs := by rw [tickedDef]
  have tickedTime : ticked.timeMs = start.toUInt64 := by rw [tickedDef]
  have tickedSlot : ticked.getCurrentSlot config = .ok 1 := by
    simp [Store.getCurrentSlot, tickedGenesis, tickedTime, slotted, Except.mapError]
  have tickedEpoch : ticked.getCurrentStoreEpoch config = .ok 0 := by
    simp [Store.getCurrentStoreEpoch, tickedSlot, computeEpochAtSlot_one epochs, bind,
      Except.bind, pure, Except.pure]
  have tickedJustified :
      ticked.justifiedCheckpoint = ⟨getCurrentEpoch anchorState, parentRoot⟩ := by
    rw [tickedDef, ← justified]
  have tickedFinalized :
      ticked.finalizedCheckpoint = ⟨getCurrentEpoch anchorState, parentRoot⟩ := by
    rw [tickedDef, ← finalized]
  have upToDate : UpToDate config .acceptAll sources start ∅ ticked := by
    refine ⟨by rw [tickedTime, round], fun after handles => ?_⟩
    cases handles with
    | tick _ _ ticks =>
      rw [show start.toUInt64 = ticked.timeMs from tickedTime.symm,
        onTick_timeMs tickedSlot] at ticks
      exact (Except.ok.inj ticks).symm
    | _ => simp_all
  -- The head of the ticked store is the anchor.
  have head : ticked.getHead config = .ok ⟨parentRoot, .pending⟩ :=
    getHead_anchor_of_epoch notGloas tickedBlocks tickedStates tickedJustified tickedFinalized
      tickedEpoch stateZero blockZero parent
  have anchorHeld : ticked.blocks[parentRoot]? = some anchorBlock := by
    simp [tickedBlocks]
  -- The transition goes through slot one, whose state names the validator as proposer.
  obtain ⟨advanced, slotsOk, -, -, blockOk, -⟩ := stateTransition_ok transition
  obtain ⟨headed, headedOk⟩ := processBlock_header_of_lt_gloas notGloas blockOk
  obtain ⟨-, -, proposerOk, -⟩ := processBlockHeader_checks headedOk
  rw [slotOne] at slotsOk
  have names : IsProposer config .acceptAll ticked 1 signed.message.proposerIndex :=
    ⟨_, anchorBlock, anchorState, advanced, head, anchorHeld, by simp [blockZero],
      by simp [Store.blockState, tickedStates, pure, Except.pure],
      by simp [lookaheadState, stateZero, slotsOk, Except.mapError], proposerOk⟩
  -- The store holds only the anchor, so the block is new, and the handler accepts it.
  have notHeld : ticked.blocks.contains root = false := by
    simp [tickedBlocks, Ne.symm fresh]
  have anchorAncestor : ticked.getAncestor ⟨parentRoot, .pending⟩ 0 = .ok ⟨parentRoot, .pending⟩ :=
    Store.getAncestor_of_le anchorHeld (by simp [blockZero])
  have dependent : computeShufflingDependentSlot preset 0 = .ok 0 := by
    simp [computeShufflingDependentSlot, computeShufflingLookaheadStartSlot,
      computeStartSlotAtEpoch, Uint64.mulChecked, Uint64.saturatingSub, bind, Except.bind, pure,
      Except.pure]
  have accepted : ∃ after, ticked.onBlock config .acceptAll sources signed = .ok after := by
    -- The block passes its checks, on the anchor state.
    have valid : ticked.validateOnBlock config .acceptAll sources signed root = .ok post := by
      simp [Store.validateOnBlock, Store.blockState, tickedStates, Store.validateParentPayload,
        notGloas', tickedSlot, slotOne, tickedFinalized, epochZero, computeStartSlotAtEpoch,
        Uint64.mulChecked, Store.getCheckpointBlock, anchorAncestor, validateDataAvailability,
        notDeneb, ← parentRootDef, transition, bind, Except.bind, pure, Except.pure,
        Except.mapError]
      -- The merge check runs only at Bellatrix.
      intro same
      subst same
      exact absurd (by decide) notBellatrix
    have postSlot : post.slot = 1 := slotOne ▸ (stateTransition_slot transition).2
    -- With the block, the walk from either node down to slot zero ends at the anchor.
    have anchorFound : ∀ blocks : Std.TreeMap Root (BeaconBlock preset fork),
        blocks = ticked.blocks.insert root signed.message →
        blocks[signed.message.parentRoot]? = some anchorBlock := by
      rintro _ rfl
      rw [← parentRootDef, Std.TreeMap.getElem?_insert]
      split
      · exact absurd (Std.LawfulEqCmp.eq_of_compare ‹_›) fresh
      · exact anchorHeld
    have anchorWalk : ∀ added : Store preset fork,
        added.blocks = ticked.blocks.insert root signed.message →
        added.getAncestor ⟨parentRoot, .pending⟩ 0 = .ok ⟨parentRoot, .pending⟩ :=
      fun _ added => Store.getAncestor_of_le (anchorFound _ added) (by simp [blockZero])
    have blockWalk : ∀ added : Store preset fork,
        added.blocks = ticked.blocks.insert root signed.message →
        added.getAncestor ⟨root, .pending⟩ 0 = .ok ⟨parentRoot, .pending⟩ := by
      intro added addedBlocks
      have found : added.blocks[root]? = some signed.message := by simp [addedBlocks]
      rw [Store.getAncestor_step found (by simp [slotOne]) (anchorFound _ addedBlocks)
        (by simp [blockZero, slotOne]), Store.getAncestor_of_le (anchorFound _ addedBlocks)
          (by simp [blockZero])]
      simp [Store.parentPayloadStatus, notGloas', parentRootDef]
    have notMem : root ∉ ticked.blocks := by
      intro mem
      rw [Std.TreeMap.mem_iff_contains.mp mem] at notHeld
      cases notHeld
    -- The state after the block is in epoch zero, where justification changes nothing.
    have justifiedPost : processJustificationAndFinalization post = .ok post := by
      have low : getCurrentEpoch post ≤ GENESIS_EPOCH + 1 := by
        simp [getCurrentEpoch, postSlot, computeEpochAtSlot_one epochs, GENESIS_EPOCH]
      unfold processJustificationAndFinalization processJustificationAndFinalizationAltair
      split <;> simp [pure, Except.pure]
    simp only [Store.onBlock, rooted]
    unfold Store.addBlock
    simp [valid, head, Store.recordBlockPtcVotes, notGloas', Store.recordBlockTimeliness,
      Store.block, Store.getTimeIntoSlotMs, Store.getCurrentSlot, tickedGenesis, tickedTime,
      slotted, startOk, dueOk, Store.updateProposerBoostRoot, Store.getCurrentStoreEpoch,
      computeEpochAtSlot_one epochs, Store.getShufflingDependentRoot, dependent,
      anchorWalk, blockWalk, notMem, Store.computePulledUpTip, Store.blockState,
      bind, Except.bind, pure, Except.pure, Except.mapError]
    -- Whether or not the block takes the boost, the store then has a pulled-up tip.
    have slotted' : computeSlotAtTimeMs config store.genesisTimeMs (UInt64.ofNat start) = .ok 1 :=
      slotted
    by_cases boosted : (1 = signed.message.slot ∧ 0 < due) ∧
        ticked.proposerBoostRoot = Vector.replicate 32 0 <;>
    · simp only [boosted, ↓reduceIte]
      simp [justifiedPost, slotted', computeEpochAtSlot_one epochs, slotOne]
  have silent : statements config .acceptAll anchorState anchorBlock (.block signed) = ∅ := by
    simp [statements, noAttestations, noSlashings]
  obtain ⟨taken, takenOk⟩ := accepted
  have takenBlocks : taken.blocks = ticked.blocks.insert root signed.message :=
    (Store.onBlock_insert rooted (by simp [notHeld]) takenOk).1
  have tickedDependent : ticked.getShufflingDependentRoot parentRoot
      (computeEpochAtSlot preset 1) = .ok parentRoot := by
    simp [Store.getShufflingDependentRoot, computeEpochAtSlot_one epochs, dependent,
      anchorAncestor, Except.mapError, bind, Except.bind, pure, Except.pure]
  -- The store holds the anchor block at slot zero and the block, so no other block of slot one.
  have unique : ∀ other block, taken.blocks[other]? = some block → block.slot = 1 →
      other = root := by
    intro other block found slot
    rw [takenBlocks, tickedBlocks, Std.TreeMap.getElem?_insert, Std.TreeMap.getElem?_insert]
      at found
    split at found
    · exact (Std.LawfulEqCmp.eq_of_compare ‹_›).symm
    · split at found
      · cases found
        simp [blockZero] at slot
      · simp at found
  refine ⟨ticked, taken, startOk, startSlot, by rw [clock], onTicked, by rw [tickedTime, round],
    tickedGenesis, tickedSlot, upToDate, names,
    ⟨_, anchorBlock, head, rfl, anchorHeld, by simp [Store.parentPayloadStatus, notGloas'],
      tickedDependent, tickedDependent⟩,
    notHeld, takenOk, Store.onBlock_sameClock takenOk, by simp [takenBlocks], unique, silent⟩

section RunProposesLemmas

variable {checks : SignatureChecks} {anchorState : BeaconState preset fork}
  {anchorBlock : BeaconBlock preset fork} {assignment : Assignment preset} {genesisTimeMs : UInt64}
  {anchor : Store preset fork}

/-- A slot in `[1, 2)` is slot one. -/
private theorem slot_eq_one {slot : Slot} (lo : (1 : Slot) ≤ slot) (hi : slot < 2) : slot = 1 := by
  have low := UInt64.le_iff_toNat_le.mp lo
  have high := UInt64.lt_iff_toNat_lt.mp hi
  exact UInt64.toNat_inj.mp (by simp at low high ⊢; omega)

/-- A run meets `Proposes 1 2` when the first part of the duty holds of `v` at slot one.

No other validator ever comes online on it.

Every block a tick puts on its wire is a proposal, and one per slot. -/
private theorem proposes_of_slotOne
    {x : Exec (honestNode config checks sources anchorState anchorBlock assignment genesisTimeMs
      anchor)} {v : ValidatorIndex}
    (duty : ∀ slot start, (1 : Slot) ≤ slot → slot < 2 →
      computeTimeAtSlotMs config genesisTimeMs slot = .ok start →
      ∃ n l, ProposeAt x v slot start.toNat n l)
    (others : ∀ u, u ≠ v → ∀ k, (x.cfg k).nodes u = none)
    (one : ∀ u n m (signed other : SignedBeaconBlock preset fork), SendsBlock x u n signed →
      SendsBlock x u m other → signed.message.slot = other.message.slot → signed = other)
    (only : ∀ u n (signed : SignedBeaconBlock preset fork), SendsBlock x u n signed →
      ∃ slot time l, ProposalAt x u slot time n l signed) :
    Proposes 1 2 x := by
  refine ⟨?_, fun u n m signed other hs ho same => one u n m signed other hs.1 ho.1 same,
    fun u n signed hs => only u n signed hs.1⟩
  intro u slot start lo hi ok m t₀ online _ _
  by_cases same : u = v
  · subst same
    exact duty slot start lo hi ok
  · exact absurd (others u same (m + 1)) online.2.1

/-- The duty to propose in slot one holds on the run where an honest validator proposes there. -/
private theorem upRun_proposes {store ticked : Store preset fork} {A : Finset ValidatorIndex}
    {v : ValidatorIndex} {d : ℕ} {signed : SignedBeaconBlock preset fork} (hv : v ∉ A)
    (later : 0 < d)
    (moves : (honestForkChoice config checks sources anchorState anchorBlock assignment
      genesisTimeMs).Moves v d ∅ store ticked)
    (sends : (honestForkChoice config checks sources anchorState anchorBlock assignment
      genesisTimeMs).Sends v d ∅ ticked (.block signed))
    (startOk : computeTimeAtSlotMs config genesisTimeMs 1 = .ok d.toUInt64)
    (round : d.toUInt64.toNat = d) (notUp : store.timeMs.toNat ≠ d)
    (proposal : ProposalAt (upRun (honestForkChoice config checks sources anchorState anchorBlock
        assignment genesisTimeMs) (fun _ => store) A v 0 d ticked (.block signed) hv later.le moves
        sends) v 1 d 5 ⟨⟨ticked, ∅⟩, ⟨ticked, ∅⟩⟩ signed) :
    let x := upRun (honestForkChoice config checks sources anchorState anchorBlock assignment
      genesisTimeMs) (fun _ => store) A v 0 d ticked (.block signed) hv later.le moves sends
    Proposes 1 2 x := by
  intro x
  have f := fun n => upCfg_fields (P := honestForkChoice config checks sources anchorState
    anchorBlock assignment genesisTimeMs) (start := fun _ => store) (A := A) (v := v) (t₀ := 0)
    (d := d) (s₁ := ticked) (m := .block signed) n
  refine proposes_of_slotOne ?_ (fun u ne k => ((f k).2.2.2.1 u (Ne.symm ne)).1) ?_ ?_
  · intro slot start lo hi ok
    obtain rfl := slot_eq_one lo hi
    rw [startOk, Except.ok.injEq] at ok
    subst ok
    rw [round]
    refine ⟨5, _, proposal.known, proposal.atTime, proposal.genesis, proposal.upToDate, ?_,
      fun _ => ⟨signed, proposal⟩⟩
    intro k lt lk known clock upToDate
    change (upCfg _ _ _ v 0 d ticked _ k).nodes v = _ at known
    change (upCfg _ _ _ v 0 d ticked _ k).clock v = _ at clock
    rw [(f k).2.2.2.2.2.2] at known
    rw [(f k).2.2.2.2.2.1] at clock
    match k, lt with
    | 0, _ => simp at known
    | 1, _ => simp at known
    | 2, _ | 3, _ => simp at clock; omega
    | 4, _ =>
      simp only [show ¬ (4 ≤ 1) by omega, show 4 ≤ 4 by omega, ite_false, ite_true,
        Option.some.injEq] at known
      subst known
      exact notUp upToDate.1
  · intro u n m one other sent sent' _
    obtain ⟨-, e, he, msg⟩ := sent
    obtain ⟨-, e', he', msg'⟩ := sent'
    obtain ⟨-, rfl⟩ := upRun_sent_new he
    obtain ⟨-, rfl⟩ := upRun_sent_new he'
    simp only [Addressed.sign, Message.block.injEq] at msg msg'
    rw [← msg, ← msg']
  · intro u n one sent
    obtain ⟨tick, e, he, msg⟩ := sent
    obtain ⟨rfl, rfl⟩ := upRun_sent_new he
    simp only [Addressed.sign, Message.block.injEq] at msg
    subst msg
    have : u = v := by
      have := upRun_send (P := honestForkChoice config checks sources anchorState anchorBlock
        assignment genesisTimeMs) (start := fun _ => store) (hv := hv) (later := later.le)
        (moves := moves) (sends := sends)
      rw [this.1] at tick
      exact (Action.tick.inj tick).symm
    subst this
    exact ⟨1, d, _, proposal⟩

/-- The duty to propose in slot one holds on the run where an honest validator proposes there.

Its block is then delivered to it, and it ticks again later in the slot. -/
private theorem recvRun_proposes {store ticked taken caught : Store preset fork}
    {A : Finset ValidatorIndex} {v : ValidatorIndex} {d L : ℕ}
    {signed : SignedBeaconBlock preset fork} (hv : v ∉ A) (later : 0 < d) (early : d < L)
    (moves : (honestForkChoice config checks sources anchorState anchorBlock assignment
      genesisTimeMs).Moves v d ∅ store ticked)
    (sends : (honestForkChoice config checks sources anchorState anchorBlock assignment
      genesisTimeMs).Sends v d ∅ ticked (.block signed))
    (takes : (honestForkChoice config checks sources anchorState anchorBlock assignment
      genesisTimeMs).Moves v d {.block signed} ticked taken)
    (last : (honestForkChoice config checks sources anchorState anchorBlock assignment
      genesisTimeMs).Moves v L {.block signed} taken caught ∨ caught = taken)
    (startOk : computeTimeAtSlotMs config genesisTimeMs 1 = .ok d.toUInt64)
    (round : d.toUInt64.toNat = d) (notUp : store.timeMs.toNat ≠ d)
    (proposal : ProposalAt (recvRun (honestForkChoice config checks sources anchorState
        anchorBlock assignment genesisTimeMs) (fun _ => store) A v 0 d L ticked taken caught
        (.block signed) hv later.le early moves sends takes last) v 1 d 5 ⟨⟨ticked, ∅⟩, ⟨ticked, ∅⟩⟩
        signed) :
    let x := recvRun (honestForkChoice config checks sources anchorState anchorBlock assignment
      genesisTimeMs) (fun _ => store) A v 0 d L ticked taken caught (.block signed) hv later.le
      early moves sends takes last
    Proposes 1 2 x := by
  intro x
  have f := fun n => recvCfg_fields (P := honestForkChoice config checks sources anchorState
    anchorBlock assignment genesisTimeMs) (start := fun _ => store) (A := A) (v := v) (t₀ := 0)
    (d := d) (L := L) (s₁ := ticked) (s₂ := taken) (s₃ := caught) (m := .block signed) n
  refine proposes_of_slotOne ?_ (fun u ne k => ((f k).2.2.1 u (Ne.symm ne)).1) ?_ ?_
  · intro slot start lo hi ok
    obtain rfl := slot_eq_one lo hi
    rw [startOk, Except.ok.injEq] at ok
    subst ok
    rw [round]
    refine ⟨5, _, proposal.known, proposal.atTime, proposal.genesis, proposal.upToDate, ?_,
      fun _ => ⟨signed, proposal⟩⟩
    intro k lt lk known clock upToDate
    change (recvCfg _ _ _ v 0 d L ticked taken caught _ k).nodes v = _ at known
    change (recvCfg _ _ _ v 0 d L ticked taken caught _ k).clock v = _ at clock
    rw [(f k).2.2.2.2.2] at known
    rw [(f k).2.2.2.2.1] at clock
    match k, lt with
    | 0, _ => simp at known
    | 1, _ => simp at known
    | 2, _ | 3, _ => simp at clock; omega
    | 4, _ =>
      simp only [show ¬ (4 ≤ 1) by omega, show 4 ≤ 4 by omega, ite_false, ite_true,
        Option.some.injEq] at known
      subst known
      exact notUp upToDate.1
  · intro u n m one other sent sent' _
    obtain ⟨-, e, he, msg⟩ := sent
    obtain ⟨-, e', he', msg'⟩ := sent'
    obtain ⟨-, rfl⟩ := recvRun_sent_new he
    obtain ⟨-, rfl⟩ := recvRun_sent_new he'
    simp only [Addressed.sign, Message.block.injEq] at msg msg'
    rw [← msg, ← msg']
  · intro u n one sent
    obtain ⟨tick, e, he, msg⟩ := sent
    obtain ⟨rfl, rfl⟩ := recvRun_sent_new he
    simp only [Addressed.sign, Message.block.injEq] at msg
    subst msg
    have : u = v := by
      have := recvRun_send (P := honestForkChoice config checks sources anchorState anchorBlock
        assignment genesisTimeMs) (start := fun _ => store) (hv := hv) (later := later.le)
        (early := early) (moves := moves) (sends := sends) (takes := takes) (last := last)
      rw [this.1] at tick
      exact (Action.tick.inj tick).symm
    subst this
    exact ⟨1, d, _, proposal⟩

end RunProposesLemmas

/-- An honest proposer has a run where it proposes, takes its block, receives it and ticks at `L`.

The proposer comes online at time zero, and proposes at the start of slot one.

Its block is delivered to it, and it ticks again at `L`, later in slot one.

Every other validator is corrupted from the start. The proposer has no duty to vote. -/
private theorem exists_takes_execution_direct {anchorState : BeaconState preset fork}
    {anchorBlock : BeaconBlock preset fork} {store : Store preset fork}
    (assignment : Assignment preset)
    (anchored : getForkchoiceStore config anchorState anchorBlock = .ok store)
    (stateZero : anchorState.slot = 0) (blockZero : anchorBlock.slot = 0)
    (before : fork < .bellatrix) {signed : SignedBeaconBlock preset fork}
    (slotOne : signed.message.slot = 1)
    (onAnchor : SszType.hashTreeRoot anchorBlock = .ok signed.message.parentRoot)
    (parent : anchorBlock.parentRoot ≠ signed.message.parentRoot) {root : Root}
    (rooted : SszType.hashTreeRoot signed.message = .ok root)
    (fresh : root ≠ signed.message.parentRoot) {post : BeaconState preset fork}
    (transition : stateTransition config .acceptAll sources.engine anchorState signed = .ok post)
    (noAttestations : signed.message.body.attestations.data = #[])
    (noSlashings : signed.message.body.attesterSlashings.data = #[])
    (slots : 0 < config.SLOT_DURATION_MS) (epochs : 1 < preset.SLOTS_PER_EPOCH) {due : UInt64}
    (dueOk : getAttestationDueMs config fork = .ok due) {Δ : ℕ} (positive : 0 < Δ) {L : ℕ}
    (early : store.genesisTimeMs.toNat + config.SLOT_DURATION_MS.toNat < L)
    (late : L < store.genesisTimeMs.toNat + config.SLOT_DURATION_MS.toNat +
      config.SLOT_DURATION_MS.toNat) (fitsL : L < 2 ^ 64) {ΔW : ℕ} (room : ΔW ≤ L)
    (noDuty : ∀ slot, assignment.committee signed.message.proposerIndex slot = none) :
    ∃ x : Exec (honestNode config .acceptAll sources anchorState anchorBlock assignment
        store.genesisTimeMs store),
      (∀ k, (x.cfg k).adv = Finset.univ.erase signed.message.proposerIndex) ∧
      Delivery x 0 Δ ΔW ∧ ClockAtTime x.toObservedRun ∧ ActsWithinSkew 0 x.toObservedRun ∧
      NoCrashDuring x.toObservedRun ∧ UnforgeableOnRun x ∧
      Prompt x (store.genesisTimeMs.toNat + config.SLOT_DURATION_MS.toNat) ∧
      (∃ o t₀, ComesOnlineAt x signed.message.proposerIndex o t₀ ∧ t₀ + ΔW ≤ L) ∧
      Votes 0 x ∧
      Proposes 1 2 x ∧
      (∃ l, (x.cfg 5).nodes signed.message.proposerIndex = some l ∧
        IsProposer config .acceptAll l.st.state 1 signed.message.proposerIndex ∧
        ProposalAt x signed.message.proposerIndex 1
          (store.genesisTimeMs.toNat + config.SLOT_DURATION_MS.toNat) 5 l signed) ∧
      x.stamp (5 + 1) = ((store.genesisTimeMs.toNat + config.SLOT_DURATION_MS.toNat : ℕ) : ℝ) ∧
      (∀ k l, (x.cfg k).nodes signed.message.proposerIndex = some l →
        Store.Reachable config anchorState anchorBlock l.st.state) ∧
      x.lbl 9 = .tick signed.message.proposerIndex ∧
      RestartsBefore x 0 ΔW 9 signed.message.proposerIndex ∧ x.stamp (9 + 1) = (L : ℝ) ∧
      (x.cfg (9 + 1)).clock signed.message.proposerIndex = some L ∧
      ∃ l₀, (x.cfg (9 + 1)).nodes signed.message.proposerIndex = some l₀ ∧
        UpToDate config .acceptAll sources L l₀.st.view l₀.st.state ∧
        (∃ after, l₀.st.state.onBlock config .acceptAll sources signed = .ok after) ∧
        (∀ other block, l₀.st.state.blocks[other]? = some block → block.slot = 1 →
          other = root) ∧
        ∀ m ≤ 9, ∀ lm : Local _ _ _, (x.cfg m).nodes signed.message.proposerIndex = some lm →
          lm.st.state.blocks[root]? = none → lm.st.state.getCurrentSlot config = .ok 1 →
          ∃ head dependent, lm.st.state.getHead config = .ok head ∧
            lm.st.state.getShufflingDependentRoot head.root (computeEpochAtSlot preset 1) =
              .ok dependent ∧
            lm.st.state.getShufflingDependentRoot signed.message.parentRoot
              (computeEpochAtSlot preset 1) = .ok dependent := by
  have fits : store.genesisTimeMs.toNat + config.SLOT_DURATION_MS.toNat < 2 ^ 64 := by omega
  obtain ⟨ticked, taken, startOk, startSlot, clockNat, onTicked, tickedTime, tickedGenesis,
    tickedSlot, upToDate, names, ⟨head, parentBlock, headOk, headRoot, parentHeld, parentStatus,
      headDependent, parentDependent⟩, notHeld, takenOk, takenClock, takenHas, unique, silent⟩ :=
    proposal_stores (sources := sources) anchored stateZero blockZero before slotOne onAnchor
      parent rooted fresh transition noAttestations noSlashings slots epochs dueOk rfl fits
  obtain ⟨-, -, -, anchorUpToDate⟩ := anchor_stores (sources := sources) anchored stateZero slots
  set v := signed.message.proposerIndex with vDef
  set start := store.genesisTimeMs.toNat + config.SLOT_DURATION_MS.toNat with startDef
  have round : start.toUInt64.toNat = start := by
    simp only [Nat.toUInt64_eq, UInt64.toNat_ofNat']
    exact Nat.mod_eq_of_lt fits
  have takenSlot : taken.getCurrentSlot config = .ok 1 :=
    takenClock.getCurrentSlot.trans tickedSlot
  -- Later in slot one, the validator ticks again, which only sets the clock of its store.
  have roundL : L.toUInt64.toNat = L := by
    simp only [Nat.toUInt64_eq, UInt64.toNat_ofNat']
    exact Nat.mod_eq_of_lt fitsL
  have small : (L - start).toUInt64.toNat = L - start := by
    simp only [Nat.toUInt64_eq, UInt64.toNat_ofNat']
    exact Nat.mod_eq_of_lt (by omega)
  have slottedL : computeSlotAtTimeMs config store.genesisTimeMs L.toUInt64 = .ok 1 :=
    EthLib.Consensus.computeSlotAtTimeMs_inside (due := (L - start).toUInt64) startOk
      (by rw [roundL, round, small]; omega)
      (UInt64.lt_iff_toNat_lt.mpr (by rw [small]; omega))
  obtain ⟨caught, caughtDef⟩ : ∃ caught : Store preset fork,
      caught = { taken with timeMs := L.toUInt64 } :=
    ⟨_, rfl⟩
  have caughtOk : taken.onTick config L.toUInt64 = .ok caught :=
    caughtDef ▸ onTick_sameSlot takenSlot (by rw [takenClock.2, tickedGenesis]; exact slottedL)
  have caughtSlot : caught.getCurrentSlot config = .ok 1 := by
    rw [caughtDef]
    simp [Store.getCurrentSlot, takenClock.2, tickedGenesis, slottedL, Except.mapError]
  have caughtHas : caught.blocks[root]? = some signed.message := by
    rw [caughtDef]
    exact takenHas
  have caughtContains : caught.blocks.contains root :=
    Std.TreeMap.contains_eq_isSome_getElem?.trans (by simp [caughtHas])
  have caughtTime : caught.timeMs.toNat = L := by
    rw [caughtDef]
    exact roundL
  -- The run starts the proposer, ticks, proposes, takes the block, receives it, ticks at `L`.
  have notMem : v ∉ (Finset.univ.erase v : Finset ValidatorIndex) := Finset.notMem_erase v _
  have honest : ∀ u, u ∉ (Finset.univ.erase v : Finset ValidatorIndex) → u = v := by
    intro u outside
    by_contra other
    exact outside (Finset.mem_erase.mpr ⟨other, Finset.mem_univ u⟩)
  have moves : Handles config .acceptAll sources start ∅ store ticked :=
    .tick (by omega) fits onTicked
  have sends : HonestSends config .acceptAll sources anchorState anchorBlock assignment
      store.genesisTimeMs v start ∅ ticked (.block signed) := by
    intro s mem _
    rw [silent] at mem
    exact absurd mem (Set.notMem_empty s)
  have takes : Handles config .acceptAll sources start {.block signed} ticked taken :=
    .block (Set.mem_singleton _) takenOk
  have last : Handles config .acceptAll sources L {.block signed} taken caught :=
    .tick (by rw [takenClock.1, tickedTime]; omega) fitsL caughtOk
  have later : 0 < start := by
    have := UInt64.lt_iff_toNat_lt.mp slots
    simp at this
    omega
  let x := recvRun (honestForkChoice config .acceptAll sources anchorState anchorBlock assignment
    store.genesisTimeMs) (fun _ => store) (Finset.univ.erase v) v 0 start L ticked taken caught
    (.block signed) notMem later.le early moves sends takes (.inl last)
  have f := fun n => recvCfg_fields (P := honestForkChoice config .acceptAll sources anchorState
    anchorBlock assignment store.genesisTimeMs) (start := fun _ => store)
    (A := Finset.univ.erase v) (v := v) (t₀ := 0) (d := start) (L := L) (s₁ := ticked)
    (s₂ := taken) (s₃ := caught) (m := .block signed) n
  obtain ⟨-, first, firstClock⟩ := recvRun_first (P := honestForkChoice config .acceptAll
    sources anchorState anchorBlock assignment store.genesisTimeMs) (start := fun _ => store)
    (hv := notMem) (later := later.le) (early := early) (moves := moves) (sends := sends)
    (takes := takes) (last := .inl last)
  obtain ⟨atTick, atSend, atClock⟩ := recvRun_send (P := honestForkChoice config .acceptAll
    sources anchorState anchorBlock assignment store.genesisTimeMs) (start := fun _ => store)
    (hv := notMem) (later := later.le) (early := early) (moves := moves) (sends := sends)
    (takes := takes) (last := .inl last)
  have known : (x.cfg 5).nodes v = some ⟨⟨ticked, ∅⟩, ⟨ticked, ∅⟩⟩ := by
    change (recvCfg _ _ _ v 0 start L ticked taken caught _ 5).nodes v = _
    simp [(f 5).2.2.2.2.2]
  have proposal : ProposalAt x v 1 start 5 ⟨⟨ticked, ∅⟩, ⟨ticked, ∅⟩⟩ signed :=
    { tick := atTick
      known := known
      sends := ⟨_, atSend, rfl⟩
      atTime := atClock
      atStart := ⟨start.toUInt64, startOk, round.symm⟩
      inSlot := slotOne
      proposer := rfl
      genesis := tickedGenesis
      upToDate := upToDate
      names := names
      onHead := ⟨head, parentBlock, headOk, headRoot, parentHeld, parentStatus⟩
      fresh := fun other hashed => by
        rw [rooted, Except.ok.injEq] at hashed
        rw [← hashed]
        exact notHeld
      accepted := ⟨taken, takenOk⟩ }
  have caughtKnown : (x.cfg (9 + 1)).nodes v =
      some ⟨⟨caught, {.block signed}⟩, ⟨caught, {.block signed}⟩⟩ := by
    change (recvCfg _ _ _ v 0 start L ticked taken caught _ 10).nodes v = _
    simp [(f 10).2.2.2.2.2]
  have notUp : store.timeMs.toNat ≠ start := by
    have := UInt64.lt_iff_toNat_lt.mp slots
    simp at this
    omega
  refine ⟨x, fun k => (f k).1, recvRun_delivery positive 0 ΔW, recvRun_clockAtTime,
    recvRun_actsWithinSkew, recvRun_noCrashDuring, ?_, ?_, ⟨1, 0, recvRun_comesOnlineAt, by omega⟩,
    ?_, (recvRun_proposes notMem later early moves sends takes (.inl last) startOk round notUp
      proposal), ⟨_, known, names, proposal⟩, by change recvStamp 0 start L 6 = _; simp [recvStamp],
    fun k l hl => (reachable_direct x (fun _ => .anchor anchored) k v l hl).1, rfl,
    recvRun_restartsBefore (by
      change ((0 + ΔW : ℕ) : ℝ) ≤ ((L + (1 - 1) : ℕ) : ℝ)
      exact_mod_cast (by omega)),
    by change recvStamp 0 start L 10 = _; simp [recvStamp], ?_,
    ⟨_, caughtKnown, ?_, ⟨caught, Store.onBlock_known rooted caughtContains⟩,
      fun other block found => unique other block (by rw [caughtDef] at found; exact found), ?_⟩⟩
  · -- The only send is the block of `v`, whose statements are its own.
    intro i e he s _ hs hne
    obtain ⟨-, rfl⟩ := recvRun_sent_new he
    rw [show (x.cfg i).adv = Finset.univ.erase v from (f i).1] at hs
    exact absurd (honest _ hs) hne
  · -- The slot starts where `v` is up, up to the start of slot one, are zero and that start.
    --
    -- A slot start at zero is genesis, where the tick from the anchor store is up to date.
    intro w slot slotStart startOk' o t₀' _ _ le ⟨i, hc, hn, _⟩
    by_cases same : v = w
    · subst same
      change (recvCfg _ _ _ v 0 start L ticked taken caught _ i).clock v = _ at hc
      rw [(f i).2.2.2.2.1] at hc
      have reading : slotStart.toNat = 0 ∨ start ≤ slotStart.toNat := by
        split_ifs at hc <;> simp only [Option.some.injEq] at hc <;> omega
      rcases reading with zero | late
      · have atGenesis : slotStart.toNat = store.genesisTimeMs.toNat := by
          have := genesis_le_computeTimeAtSlotMs startOk'
          omega
        refine ⟨2, ⟨⟨store, ∅⟩, ⟨store, ∅⟩⟩, rfl, first, by rw [firstClock, zero], ?_⟩
        rw [atGenesis]
        exact anchorUpToDate
      · have atStart : slotStart.toNat = start := by omega
        refine ⟨4, ⟨⟨ticked, ∅⟩, ⟨ticked, ∅⟩⟩, rfl, known, ?_, ?_⟩
        · rw [atStart]
          exact atClock
        · rw [atStart]
          exact upToDate
    · exact absurd ((f i).2.2.1 w same).1 hn
  · -- The proposer has no duty to vote, and no other validator is ever up.
    intro u slot committeeIndex time assigned _ o t₀' online _ _ _
    by_cases same : v = u
    · subst same
      rw [noDuty] at assigned
      cases assigned
    · exact absurd ((f (o + 1)).2.2.1 u same).1 online.2.1
  · change (recvCfg _ _ _ v 0 start L ticked taken caught _ 10).clock v = _
    simp [(f 10).2.2.2.2.1]
  · rw [← caughtTime]
    exact upToDate_known caughtSlot rooted caughtContains noAttestations noSlashings
  · -- Before the store holds the block, it is the anchor's or the ticked one, with the anchor head.
    intro m le lm hn missing current
    change (recvCfg _ _ _ v 0 start L ticked taken caught _ m).nodes v = _ at hn
    rw [(f m).2.2.2.2.2] at hn
    split_ifs at hn
    · cases hn
      change store.getCurrentSlot config = _ at current
      rw [startSlot] at current
      exact absurd (Except.ok.inj current) (by decide)
    · cases hn
      exact ⟨head, _, headOk, headDependent, parentDependent⟩
    · cases hn
      exact ⟨head, _, headOk, headDependent, parentDependent⟩
    · cases hn
      change taken.blocks[root]? = none at missing
      rw [takenHas] at missing
      cases missing

/-- Honest validators that propose have a run of the rsts framework that meets the premises on runs.

In it one honest validator comes online at time zero, then proposes at the start of slot one.

Every other validator is corrupted from the start. The proposer has no duty to vote.

The witness covers one validator, one slot and the forks before Bellatrix. -/
theorem exists_proposes_execution_direct {anchorState : BeaconState preset fork}
    {anchorBlock : BeaconBlock preset fork} {store : Store preset fork}
    (assignment : Assignment preset)
    -- The store starts from an anchor.
    (anchored : getForkchoiceStore config anchorState anchorBlock = .ok store)
    -- The block and the state of the anchor sit at slot zero.
    (stateZero : anchorState.slot = 0) (blockZero : anchorBlock.slot = 0)
    -- The fork is before Bellatrix.
    (before : fork < .bellatrix) {signed : SignedBeaconBlock preset fork}
    -- The block is at slot one.
    (slotOne : signed.message.slot = 1)
    -- Its parent is the anchor block.
    (onAnchor : SszType.hashTreeRoot anchorBlock = .ok signed.message.parentRoot)
    -- The anchor block does not name its own root as its parent.
    (parent : anchorBlock.parentRoot ≠ signed.message.parentRoot) {root : Root}
    -- The root of the block is not that of the anchor block.
    (rooted : SszType.hashTreeRoot signed.message = .ok root)
    (fresh : root ≠ signed.message.parentRoot) {post : BeaconState preset fork}
    -- The state transition accepts the block on the anchor state, with its state root.
    (transition : stateTransition config .acceptAll sources.engine anchorState signed = .ok post)
    -- The block carries no vote.
    (noAttestations : signed.message.body.attestations.data = #[])
    (noSlashings : signed.message.body.attesterSlashings.data = #[])
    -- A slot lasts a positive time, and slot one does not start an epoch.
    (slots : 0 < config.SLOT_DURATION_MS) (epochs : 1 < preset.SLOTS_PER_EPOCH)
    -- The start of slot one fits in 64 bits, and so does the attestation deadline.
    (fits : store.genesisTimeMs.toNat + config.SLOT_DURATION_MS.toNat < 2 ^ 64) {due : UInt64}
    (dueOk : getAttestationDueMs config fork = .ok due)
    -- The delay after a restart is at most the start of slot one.
    {Δ ΔW : ℕ} (room : ΔW ≤ store.genesisTimeMs.toNat + config.SLOT_DURATION_MS.toNat)
    -- The proposer has no duty to vote.
    (noDuty : ∀ slot, assignment.committee signed.message.proposerIndex slot = none) :
    ∃ x : Exec (honestNode config .acceptAll sources anchorState anchorBlock assignment
        store.genesisTimeMs store),
      -- Every validator but the proposer is corrupted from the start.
      (∀ k, (x.cfg k).adv = Finset.univ.erase signed.message.proposerIndex) ∧
      -- The run meets the delivery, one shared clock and no crash during a reaction.
      Delivery x 0 Δ ΔW ∧ ClockAtTime x.toObservedRun ∧ ActsWithinSkew 0 x.toObservedRun ∧
      NoCrashDuring x.toObservedRun ∧
      -- No statement of an honest validator is forged.
      UnforgeableOnRun x ∧
      -- The proposer is up to date at each slot start up to the start of slot one.
      Prompt x (store.genesisTimeMs.toNat + config.SLOT_DURATION_MS.toNat) ∧
      -- The proposer comes online a delay after a restart before the start of slot one.
      (∃ o t₀, ComesOnlineAt x signed.message.proposerIndex o t₀ ∧
        t₀ + ΔW ≤ store.genesisTimeMs.toNat + config.SLOT_DURATION_MS.toNat) ∧
      -- The duty to vote is met: no validator has one that is asked.
      Votes 0 x ∧
      -- The proposer does its duty to propose in slot one.
      Proposes 1 2 x ∧
      -- The proposal is a delay after the restart.
      RestartsBefore x 0 ΔW 5 signed.message.proposerIndex ∧
      -- At its sixth step the proposer's store names it, and the step is its proposal of slot one.
      (∃ l, (x.cfg 5).nodes signed.message.proposerIndex = some l ∧
        IsProposer config .acceptAll l.st.state 1 signed.message.proposerIndex ∧
        ProposalAt x signed.message.proposerIndex 1
          (store.genesisTimeMs.toNat + config.SLOT_DURATION_MS.toNat) 5 l signed) ∧
      -- The stores stay reachable.
      ∀ k l, (x.cfg k).nodes signed.message.proposerIndex = some l →
        Store.Reachable config anchorState anchorBlock l.st.state := by
  obtain ⟨ticked, taken, startOk, -, clockNat, onTicked, -, tickedGenesis, -, upToDate, names,
    ⟨head, parentBlock, headOk, headRoot, parentHeld, parentStatus, -, -⟩, notHeld, takenOk, -,
      -, -, silent⟩ :=
    proposal_stores (sources := sources) anchored stateZero blockZero before slotOne onAnchor
      parent rooted fresh transition noAttestations noSlashings slots epochs dueOk rfl fits
  obtain ⟨-, -, -, anchorUpToDate⟩ := anchor_stores (sources := sources) anchored stateZero slots
  set v := signed.message.proposerIndex with vDef
  set start := store.genesisTimeMs.toNat + config.SLOT_DURATION_MS.toNat with startDef
  have round : start.toUInt64.toNat = start := by
    simp only [Nat.toUInt64_eq, UInt64.toNat_ofNat']
    exact Nat.mod_eq_of_lt fits
  -- The run starts the proposer, ticks to the start of slot one, and proposes.
  have notMem : v ∉ (Finset.univ.erase v : Finset ValidatorIndex) := Finset.notMem_erase v _
  have honest : ∀ u, u ∉ (Finset.univ.erase v : Finset ValidatorIndex) → u = v := by
    intro u outside
    by_contra other
    exact outside (Finset.mem_erase.mpr ⟨other, Finset.mem_univ u⟩)
  have moves : Handles config .acceptAll sources start ∅ store ticked :=
    .tick (by omega) fits onTicked
  have sends : HonestSends config .acceptAll sources anchorState anchorBlock assignment
      store.genesisTimeMs v start ∅ ticked (.block signed) := by
    intro s mem _
    rw [silent] at mem
    exact absurd mem (Set.notMem_empty s)
  -- A slot lasts a positive time, so slot one starts after time zero.
  have later : 0 < start := by
    have := UInt64.lt_iff_toNat_lt.mp slots
    simp at this
    omega
  let x := upRun (honestForkChoice config .acceptAll sources anchorState anchorBlock assignment
    store.genesisTimeMs) (fun _ => store) (Finset.univ.erase v) v 0 start ticked (.block signed)
    notMem later.le moves sends
  have f := fun n => upCfg_fields (P := honestForkChoice config .acceptAll sources anchorState
    anchorBlock assignment store.genesisTimeMs) (start := fun _ => store)
    (A := Finset.univ.erase v) (v := v) (t₀ := 0) (d := start) (s₁ := ticked)
    (m := .block signed) n
  obtain ⟨-, first, firstClock⟩ := upRun_first (P := honestForkChoice config .acceptAll
    sources anchorState anchorBlock assignment store.genesisTimeMs) (start := fun _ => store)
    (hv := notMem) (later := later.le) (moves := moves) (sends := sends)
  obtain ⟨atTick, atSend, atClock⟩ := upRun_send (P := honestForkChoice config .acceptAll
    sources anchorState anchorBlock assignment store.genesisTimeMs) (start := fun _ => store)
    (hv := notMem) (later := later.le) (moves := moves) (sends := sends)
  have known : (x.cfg 5).nodes v = some ⟨⟨ticked, ∅⟩, ⟨ticked, ∅⟩⟩ := by
    change (upCfg _ _ _ v 0 start ticked _ 5).nodes v = _
    simp [(f 5).2.2.2.2.2.2]
  have proposal : ProposalAt x v 1 start 5 ⟨⟨ticked, ∅⟩, ⟨ticked, ∅⟩⟩ signed :=
    { tick := atTick
      known := known
      sends := ⟨_, atSend, rfl⟩
      atTime := atClock
      atStart := ⟨start.toUInt64, startOk, round.symm⟩
      inSlot := slotOne
      proposer := rfl
      genesis := tickedGenesis
      upToDate := upToDate
      names := names
      onHead := ⟨head, parentBlock, headOk, headRoot, parentHeld, parentStatus⟩
      fresh := fun other hashed => by
        rw [rooted, Except.ok.injEq] at hashed
        rw [← hashed]
        exact notHeld
      accepted := ⟨taken, takenOk⟩ }
  have notUp : store.timeMs.toNat ≠ start := by
    have := UInt64.lt_iff_toNat_lt.mp slots
    simp at this
    omega
  refine ⟨x, fun k => (f k).1, upRun_delivery 0 Δ ΔW, upRun_clockAtTime, upRun_actsWithinSkew,
    upRun_noCrashDuring, ?_, ?_, ⟨1, 0, upRun_comesOnlineAt, by omega⟩, ?_,
    (upRun_proposes notMem later moves sends startOk round notUp proposal),
    upRun_restartsBefore (by omega) (.inr rfl), ⟨_, known, names, proposal⟩,
    fun k l hl => (reachable_direct x (fun _ => .anchor anchored) k v l hl).1⟩
  · -- The only send is the block of `v`, whose statements are its own.
    intro i e he s _ hs hne
    obtain ⟨-, rfl⟩ := upRun_sent_new he
    rw [show (x.cfg i).adv = Finset.univ.erase v from (f i).1] at hs
    exact absurd (honest _ hs) hne
  · -- The slot starts where `v` is up, up to the start of slot one, are zero and that start.
    --
    -- A slot start at zero is genesis, where the tick from the anchor store is up to date.
    intro w slot slotStart startOk' o t₀' _ _ le ⟨i, hc, hn, _⟩
    by_cases same : v = w
    · subst same
      change (upCfg _ _ _ v 0 start ticked _ i).clock v = _ at hc
      rw [(f i).2.2.2.2.2.1] at hc
      have reading : slotStart.toNat = 0 ∨ start ≤ slotStart.toNat := by
        split_ifs at hc <;> simp only [Option.some.injEq] at hc <;> omega
      rcases reading with zero | late
      · have atGenesis : slotStart.toNat = store.genesisTimeMs.toNat := by
          have := genesis_le_computeTimeAtSlotMs startOk'
          omega
        refine ⟨2, ⟨⟨store, ∅⟩, ⟨store, ∅⟩⟩, rfl, first, by rw [firstClock, zero], ?_⟩
        rw [atGenesis]
        exact anchorUpToDate
      · have atStart : slotStart.toNat = start := by omega
        refine ⟨4, ⟨⟨ticked, ∅⟩, ⟨ticked, ∅⟩⟩, rfl, known, ?_, ?_⟩
        · rw [atStart]
          exact atClock
        · rw [atStart]
          exact upToDate
    · exact absurd ((f i).2.2.2.1 w same).1 hn
  · -- The proposer has no duty to vote, and no other validator is ever up.
    intro u slot committeeIndex time assigned _ o t₀' online _ _ _
    by_cases same : v = u
    · subst same
      rw [noDuty] at assigned
      cases assigned
    · exact absurd ((f (o + 1)).2.2.2.1 u same).1 online.2.1

/-- An honest proposer that takes its own block has a run where it is up to date in time.

The run meets the hypotheses on the receiver of a timely honest block, with one validator.

The receiver is the proposer, which ticks a delay after its proposal, before the deadline.

Every other validator is corrupted from the start. The proposer has no duty to vote. -/
theorem exists_synchronous_receiver_execution_direct {anchorState : BeaconState preset fork}
    {anchorBlock : BeaconBlock preset fork} {store : Store preset fork}
    (assignment : Assignment preset)
    -- The store starts from an anchor.
    (anchored : getForkchoiceStore config anchorState anchorBlock = .ok store)
    -- The block and the state of the anchor sit at slot zero.
    (stateZero : anchorState.slot = 0) (blockZero : anchorBlock.slot = 0)
    -- The fork is before Bellatrix.
    (before : fork < .bellatrix) {signed : SignedBeaconBlock preset fork}
    -- The block is at slot one.
    (slotOne : signed.message.slot = 1)
    -- Its parent is the anchor block.
    (onAnchor : SszType.hashTreeRoot anchorBlock = .ok signed.message.parentRoot)
    -- The anchor block does not name its own root as its parent.
    (parent : anchorBlock.parentRoot ≠ signed.message.parentRoot) {root : Root}
    -- The root of the block is not that of the anchor block.
    (rooted : SszType.hashTreeRoot signed.message = .ok root)
    (fresh : root ≠ signed.message.parentRoot) {post : BeaconState preset fork}
    -- The state transition accepts the block on the anchor state, with its state root.
    (transition : stateTransition config .acceptAll sources.engine anchorState signed = .ok post)
    -- The block carries no vote.
    (noAttestations : signed.message.body.attestations.data = #[])
    (noSlashings : signed.message.body.attesterSlashings.data = #[])
    -- A slot lasts a positive time, and slot one does not start an epoch.
    (slots : 0 < config.SLOT_DURATION_MS) (epochs : 1 < preset.SLOTS_PER_EPOCH)
    -- The attestation deadline of slot one fits in 64 bits.
    {due : UInt64} (dueOk : getAttestationDueMs config fork = .ok due)
    (fits : store.genesisTimeMs.toNat + config.SLOT_DURATION_MS.toNat + due.toNat < 2 ^ 64)
    {Δ : ℕ} (positive : 0 < Δ)
    -- The delay is shorter than the deadline, which falls inside the slot.
    (fast : Δ < due.toNat) (inSlot : due < config.SLOT_DURATION_MS)
    -- The delay after a restart is at most the time of the receiver's tick.
    {ΔW : ℕ} (room : ΔW ≤ store.genesisTimeMs.toNat + config.SLOT_DURATION_MS.toNat + Δ)
    -- The proposer has no duty to vote.
    (noDuty : ∀ slot, assignment.committee signed.message.proposerIndex slot = none) :
    ∃ x : Exec (honestNode config .acceptAll sources anchorState anchorBlock assignment
        store.genesisTimeMs store),
      -- Every validator but the proposer is corrupted from the start.
      (∀ k, (x.cfg k).adv = Finset.univ.erase signed.message.proposerIndex) ∧
      -- The run meets the delivery, one shared clock and no crash during a reaction.
      Delivery x 0 Δ ΔW ∧ ClockAtTime x.toObservedRun ∧ ActsWithinSkew 0 x.toObservedRun ∧
      NoCrashDuring x.toObservedRun ∧
      -- No statement of an honest validator is forged.
      UnforgeableOnRun x ∧
      -- The proposer comes online a delay after a restart before its tick as a receiver.
      (∃ o t₀, ComesOnlineAt x signed.message.proposerIndex o t₀ ∧
        t₀ + ΔW ≤ store.genesisTimeMs.toNat + config.SLOT_DURATION_MS.toNat + Δ) ∧
      -- The duty to vote is met: no validator has one that is asked.
      Votes 0 x ∧
      -- The sixth step is the proposal of slot one, at the start of the slot.
      (∃ l, ProposalAt x signed.message.proposerIndex 1
        (store.genesisTimeMs.toNat + config.SLOT_DURATION_MS.toNat) 5 l signed) ∧
      -- The tenth step is a tick of the proposer, a delay after its restart and its proposal.
      x.lbl 9 = .tick signed.message.proposerIndex ∧
      RestartsBefore x 0 ΔW 9 signed.message.proposerIndex ∧
      max (x.stamp (5 + 1)) 0 + Δ ≤ x.stamp (9 + 1) ∧
      -- Right after it, the store is up to date before the deadline.
      ∃ l₀ t₀, (x.cfg (9 + 1)).nodes signed.message.proposerIndex = some l₀ ∧
        (x.cfg (9 + 1)).clock signed.message.proposerIndex = some t₀ ∧
        t₀ < store.genesisTimeMs.toNat + config.SLOT_DURATION_MS.toNat + due.toNat ∧
        UpToDate config .acceptAll sources t₀ l₀.st.view l₀.st.state ∧
        -- The block handler accepts the block there.
        (∃ after, l₀.st.state.onBlock config .acceptAll sources signed = .ok after) ∧
        -- The store holds no other block of slot one there.
        (∀ other block, l₀.st.state.blocks[other]? = some block → block.slot = 1 →
          other = root) ∧
        -- Before it holds the block, in slot one, the head and the parent share a dependent root.
        ∀ m ≤ 9, ∀ lm : Local _ _ _, (x.cfg m).nodes signed.message.proposerIndex = some lm →
          lm.st.state.blocks[root]? = none → lm.st.state.getCurrentSlot config = .ok 1 →
          ∃ head dependent, lm.st.state.getHead config = .ok head ∧
            lm.st.state.getShufflingDependentRoot head.root (computeEpochAtSlot preset 1) =
              .ok dependent ∧
            lm.st.state.getShufflingDependentRoot signed.message.parentRoot
              (computeEpochAtSlot preset 1) = .ok dependent := by
  have short : Δ < config.SLOT_DURATION_MS.toNat :=
    Nat.lt_trans fast (UInt64.lt_iff_toNat_lt.mp inSlot)
  obtain ⟨x, adv, delivery, hclock, hacts, crash, unforgeable, -, online, votes, -,
    ⟨l, -, -, proposal⟩, sent, -, acts, restarts, received, clock, l₀, known, upToDate,
      accepted, unique, onDependent⟩ :=
    exists_takes_execution_direct (L := store.genesisTimeMs.toNat +
      config.SLOT_DURATION_MS.toNat + Δ) assignment anchored stateZero blockZero before slotOne
      onAnchor parent rooted fresh transition noAttestations noSlashings slots epochs dueOk
      positive (by omega) (by omega) (by omega) room noDuty
  refine ⟨x, adv, delivery, hclock, hacts, crash, unforgeable, online, votes, ⟨l, proposal⟩, acts,
    restarts, ?_, l₀, _, known, clock, by omega, upToDate, accepted, unique, onDependent⟩
  rw [sent, received, max_eq_left (by positivity)]
  exact_mod_cast le_rfl

/-! ## A run where an honest validator sends a block to the fork choice -/

/-- Honest validators that run the fork choice have a run where one sends a block and holds it.

The validator comes online at time zero, then ticks to its own store at the store's time.

It sends the block, moves again with the block in its record, receives it and ticks later.

Every validator of `A` is corrupted from the start. No message carries a signed statement. -/
theorem exists_forkChoice_execution_direct {ν κ : Type} [DecidableEq ν]
    {anchorState : BeaconState preset fork} {anchorBlock : BeaconBlock preset fork}
    (checks : SignatureChecks) (sources : BlockSources preset fork) {store : Store preset fork}
    (slots : 0 < config.SLOT_DURATION_MS)
    (anchored : getForkchoiceStore config anchorState anchorBlock = .ok store)
    {A : Finset ν} {v : ν} (honest : v ∉ A) (signed : SignedBeaconBlock preset fork) {Δ : ℕ}
    (positive : 0 < Δ)
    -- The delay after a restart is at most the store's time.
    {ΔW : ℕ} (room : ΔW ≤ store.timeMs.toNat) :
    ∃ x : Exec ((forkChoice config checks sources (fun _ => (∅ : Set (ν × κ)))
        fun _ _ _ _ m => m = .block signed).toRsts fun _ => store),
      -- Every validator of `A` is corrupted from the start.
      (∀ k, (x.cfg k).adv = A) ∧
      -- The run meets the delivery for every GST, one shared clock and no crash during a reaction.
      (∀ GST, Delivery x GST Δ ΔW) ∧ ClockAtTime x.toObservedRun ∧
      ActsWithinSkew 0 x.toObservedRun ∧ NoCrashDuring x.toObservedRun ∧
      -- The validator comes online a delay after a restart before the store's time.
      (∃ o t₀, ComesOnlineAt x v o t₀ ∧ t₀ + ΔW ≤ store.timeMs.toNat) ∧
      -- At its sixth step it ticks at the store's time and puts the block on the wire.
      x.lbl 5 = .tick v ∧
      (⟨.block signed, .all⟩ : Addressed ν (Message preset fork)).sign v ∈
        (x.cfg (5 + 1)).sent - (x.cfg 5).sent ∧
      (x.cfg 5).clock v = some store.timeMs.toNat ∧
      -- Its seventh step is a tick, a delay after its restart, from a record that holds the block.
      --
      -- There it moves to its own store again.
      x.lbl 6 = .tick v ∧ RestartsBefore x 0 ΔW 6 v ∧
      (x.cfg 6).nodes v =
        some ⟨⟨store, {.block signed}⟩, ⟨store, {.block signed}⟩⟩ ∧
      (x.cfg (6 + 1)).nodes v =
        some ⟨⟨store, {.block signed}⟩, ⟨store, {.block signed}⟩⟩ ∧
      -- After the delivery, every validator that is up holds the block, at the store's time.
      (∀ u l, (x.cfg 8).nodes u = some l → .block signed ∈ l.st.view) ∧
      (x.cfg 8).clock v = some store.timeMs.toNat ∧
      -- Every store that is up is the anchor's store, so it stays reachable.
      ∀ k u l, (x.cfg k).nodes u = some l →
        l.st.state = store ∧ Store.Reachable config anchorState anchorBlock l.st.state := by
  set d := store.timeMs.toNat with dDef
  have moves : Handles config checks sources d ∅ store store := Handles.tick_anchor slots anchored ∅
  have takes : Handles config checks sources d {.block signed} store store :=
    Handles.tick_anchor slots anchored _
  have early : d < d + Δ := by omega
  let x := recvRun (forkChoice config checks sources (fun _ => (∅ : Set (ν × κ)))
    fun _ _ _ _ m => m = .block signed) (fun _ => store) A v 0 d (d + Δ) store store store
    (.block signed) honest (Nat.zero_le d) early moves rfl takes (.inr rfl)
  have f := fun n => recvCfg_fields (P := forkChoice config checks sources
    (fun _ => (∅ : Set (ν × κ))) fun _ _ _ _ m => m = .block signed) (start := fun _ => store)
    (A := A) (v := v) (t₀ := 0) (d := d) (L := d + Δ) (s₁ := store) (s₂ := store) (s₃ := store)
    (m := .block signed) n
  obtain ⟨atTick, atSend, atClock⟩ := recvRun_send (P := forkChoice config checks sources
    (fun _ => (∅ : Set (ν × κ))) fun _ _ _ _ m => m = .block signed) (start := fun _ => store)
    (hv := honest) (later := Nat.zero_le d) (early := early) (moves := moves) (sends := rfl)
    (takes := takes) (last := .inr rfl)
  refine ⟨x, fun k => (f k).1, fun GST => recvRun_delivery positive GST ΔW, recvRun_clockAtTime,
    recvRun_actsWithinSkew, recvRun_noCrashDuring, ⟨1, 0, recvRun_comesOnlineAt, by omega⟩,
    atTick, atSend, atClock, rfl,
    recvRun_restartsBefore (by
      change ((0 + ΔW : ℕ) : ℝ) ≤ ((d : ℕ) : ℝ)
      exact_mod_cast (by omega)), ?_, ?_, ?_, ?_, ?_⟩
  · change (recvCfg _ _ _ v 0 d (d + Δ) store store store _ 6).nodes v = _
    simp [(f 6).2.2.2.2.2]
  · change (recvCfg _ _ _ v 0 d (d + Δ) store store store _ 7).nodes v = _
    simp [(f 7).2.2.2.2.2]
  · -- Only `v` is up, and its record holds the block from its send on.
    intro u l hl
    by_cases same : v = u
    · subst same
      have held : (x.cfg 8).nodes v =
          some ⟨⟨store, {.block signed}⟩, ⟨store, {.block signed}⟩⟩ := by
        change (recvCfg _ _ _ v 0 d (d + Δ) store store store _ 8).nodes v = _
        simp [(f 8).2.2.2.2.2]
      rw [held] at hl
      cases hl
      exact Set.mem_singleton _
    · exact absurd hl (by rw [show (x.cfg 8).nodes u = none from ((f 8).2.2.1 u same).1]; simp)
  · change (recvCfg _ _ _ v 0 d (d + Δ) store store store _ 8).clock v = _
    simp [(f 8).2.2.2.2.1]
  · -- Each state the validator holds is the anchor's store, and no other validator is up.
    intro k u l hl
    by_cases same : v = u
    · subst same
      change (recvCfg _ _ _ v 0 d (d + Δ) store store store _ k).nodes v = _ at hl
      rw [(f k).2.2.2.2.2] at hl
      split_ifs at hl <;> cases hl <;> exact ⟨rfl, .anchor anchored⟩
    · exact absurd hl (by rw [show (x.cfg k).nodes u = none from ((f k).2.2.1 u same).1]; simp)

end EthLib.Consensus.Models.Network.Direct
