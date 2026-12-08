module

public import EthLib.Consensus.Proofs.ForkChoice.RstsDirectConfirms
public import EthLib.Consensus.Proofs.ForkChoice.RstsDirectWitness
import EthLib.Consensus.Proofs.HonestAggregation
import EthLib.Consensus.Proofs.Signing
import EthLib.Consensus.Proofs.Time
import EthLib.Consensus.Proofs.ForkChoice.BlockStates
import EthLib.Consensus.Proofs.ForkChoice.StoreEntries
import EthLib.Consensus.Proofs.Transition.Block
import EthLib.Consensus.Proofs.Transition.PayloadInputs
import EthLib.Consensus.Proofs.Transition.Slot
import all EthLib.Consensus.Proofs.ForkChoice.RstsDirectWitness

/-!
# Proofs: a run of the rsts framework where an honest validator votes and runs the rule

The validator runs the fast confirmation rule at the start of slot zero.

It then votes at the deadline of slot zero. Every other validator is corrupted from the start.

Read as a run of the fork choice, the run meets the premises of the end results on runs.

It also meets the duty to run the rule for slot zero.
-/

@[expose] public section

namespace EthLib.Consensus.Models.Network.Direct

open Base Uint64 Models Serialization.Ssz Framework.RealStsMulticastMultisetLog

variable {preset : Preset} {fork : Fork} {config : Config} {sources : BlockSources preset fork}

/-! ## The stores of a validator that votes in slot zero -/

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

/-! ## A run where an honest validator votes and runs the rule -/

/-- Honest validators that vote and run the rule have a run of the rsts framework that meets them.

In it one honest validator comes online at time zero, runs the rule at slot zero's start, and votes.

Read as a run of the fork choice, it meets the premises on runs; it meets the duty to run the rule.

It is witnessed for every delay, and for every delay after a restart up to the deadline. -/
theorem exists_votes_and_confirmations_execution_direct {anchorState : BeaconState preset fork}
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
    ∃ x : Exec (confirmingNode config .acceptAll sources store.genesisTimeMs anchorState anchorBlock
        (Assignment.single v 0 0) (fun _ => ⟨store, getFastConfirmationStore store, none⟩)),
      -- Every validator but `v` is corrupted from the start.
      (∀ k, (x.cfg k).adv = Finset.univ.erase v) ∧
      -- Read as a run of the fork choice, it meets the delivery, one clock, no crash in a reaction.
      Delivery (honestRun (fun _ => rfl) x) 0 Δ ΔW ∧
      ClockAtTime (honestRun (fun _ => rfl) x).toObservedRun ∧
      ActsWithinSkew 0 (honestRun (fun _ => rfl) x).toObservedRun ∧
      NoCrashDuring (honestRun (fun _ => rfl) x).toObservedRun ∧
      -- No statement of an honest validator is forged, and every held block is admitted.
      UnforgeableOnRun (honestRun (fun _ => rfl) x) ∧
      (∀ D last, BlocksAdmitted (honestRun (fun _ => rfl) x) 0 D last) ∧
      -- The validator does its duty to vote, its vote passes the committee check.
      Votes 0 (honestRun (fun _ => rfl) x) ∧ VotesInSlots (honestRun (fun _ => rfl) x) 0 1 ∧
      -- The validator is up to date at each slot start up to the deadline.
      Prompt (honestRun (fun _ => rfl) x) (store.genesisTimeMs.toNat + due.toNat) ∧
      ValidatedDutyVotes (honestRun (fun _ => rfl) x) (store.genesisTimeMs.toNat + due.toNat) ∧
      -- The validator does its duty to run the rule for the set of only slot zero.
      Confirms {0} 0 x ∧
      -- The duty is asked: the validator comes online a delay after a restart before the deadline.
      (∃ o t₀, ComesOnlineAt x v o t₀ ∧ t₀ + ΔW ≤ store.genesisTimeMs.toNat + due.toNat) ∧
      -- The validator is up at a step where its clock reads the deadline.
      (∃ i, (x.cfg i).clock v = some (store.genesisTimeMs.toNat + due.toNat) ∧
        (x.cfg i).nodes v ≠ none ∧ v ∉ (x.cfg i).crashed) ∧
      -- The validator votes at the deadline, a delay after its restart.
      (∃ n l attestation indexed, VoteAt (honestRun (fun _ => rfl) x) v 0 0
        (store.genesisTimeMs.toNat + due.toNat) n l attestation indexed ∧
        RestartsBefore (honestRun (fun _ => rfl) x) 0 ΔW n v) ∧
      -- The validator runs the rule at the start of slot zero.
      (∃ n l fcr, ConfirmAt x v 0 store.genesisTimeMs.toNat n l fcr) ∧
      -- The stores of the fork choice stay reachable.
      ∀ k l, (x.cfg k).nodes v = some l →
        Store.Reachable config anchorState anchorBlock l.st.state.store := by
  obtain ⟨ticked, attestation, indexed, genesis, upToDateT, honestData, reads, single, moves,
    sends, committees, deadlineOk⟩ := vote_stores (sources := sources) anchored stateZero
    blockZero before parent committeeOk first small slots dueOk inSlot fits
  obtain ⟨-, startSlot, slotStart, upToDate⟩ := anchor_stores (sources := sources) anchored
    stateZero slots
  obtain ⟨fcr, confirmed⟩ := onFastConfirmation_anchor ⟨[], default, store.blocks⟩ anchored
    stateZero blockZero (Nat.lt_trans before (by decide)) parent slots
  set deadline := store.genesisTimeMs.toNat + due.toNat with deadlineDef
  have notMem : v ∉ (Finset.univ.erase v : Finset ValidatorIndex) := Finset.notMem_erase v _
  have honest : ∀ u, u ∉ (Finset.univ.erase v : Finset ValidatorIndex) → u = v := by
    intro u outside
    by_contra other
    exact outside (Finset.mem_erase.mpr ⟨other, Finset.mem_univ u⟩)
  have later : 0 ≤ store.genesisTimeMs.toNat := Nat.zero_le _
  have after : store.genesisTimeMs.toNat ≤ deadline := Nat.le_add_right _ _
  -- The run sets the clock, starts the validator, reaches genesis, runs the rule there.
  --
  -- It then reaches the deadline, ticks its store there, and votes.
  have rule : (honestConfirming config .acceptAll sources store.genesisTimeMs anchorState
      anchorBlock (Assignment.single v 0 0)).Moves v store.genesisTimeMs.toNat ∅
      ⟨store, getFastConfirmationStore store, none⟩ ⟨store, fcr, some 0⟩ :=
    .confirms slotStart (fun _ h => by cases h) rfl upToDate startSlot confirmed
  let x := startRun (honestConfirming config .acceptAll sources store.genesisTimeMs anchorState
    anchorBlock (Assignment.single v 0 0)) (fun _ => ⟨store, getFastConfirmationStore store, none⟩)
    (Finset.univ.erase v) v 0 store.genesisTimeMs.toNat deadline ⟨store, fcr, some 0⟩
    ⟨ticked, fcr, some 0⟩ (.attestation attestation) notMem later after (.inl rule) (.handles moves)
    sends
  have f := fun n => startCfg_fields (P := honestConfirming config .acceptAll sources
    store.genesisTimeMs anchorState anchorBlock (Assignment.single v 0 0))
    (start := fun _ => ⟨store, getFastConfirmationStore store, none⟩) (A := Finset.univ.erase v)
    (v := v) (s₁ := ⟨store, fcr, some 0⟩) (s₂ := ⟨ticked, fcr, some 0⟩)
    (m := .attestation attestation) later after n
  have nodes : ∀ n u, ((honestRun (anchor := store) (fun _ => rfl) x).cfg n).nodes u =
      ((x.cfg n).nodes u).map (mapLocal projectState) := fun n u => honestRun_nodes _ x n u
  obtain ⟨ruleTick, ruleClock, ruleKnown, ruleNext, ruleAfter⟩ := startRun_first
    (P := honestConfirming config .acceptAll sources store.genesisTimeMs anchorState anchorBlock
      (Assignment.single v 0 0)) (start := fun _ => ⟨store, getFastConfirmationStore store, none⟩)
    (A := Finset.univ.erase v) (v := v) (t₀ := 0) (c := store.genesisTimeMs.toNat) (d := deadline)
    (s₁ := ⟨store, fcr, some 0⟩) (s₂ := ⟨ticked, fcr, some 0⟩) (m := .attestation attestation)
    (hv := notMem) (later₁ := later) (after₁ := after) (moves₁ := .inl rule)
    (moves₂ := .handles moves) (sends₂ := sends)
  obtain ⟨atTick, atSend, atClock, atNode⟩ := startRun_send
    (P := honestConfirming config .acceptAll sources store.genesisTimeMs anchorState anchorBlock
      (Assignment.single v 0 0)) (start := fun _ => ⟨store, getFastConfirmationStore store, none⟩)
    (A := Finset.univ.erase v) (v := v) (t₀ := 0) (c := store.genesisTimeMs.toNat) (d := deadline)
    (s₁ := ⟨store, fcr, some 0⟩) (s₂ := ⟨ticked, fcr, some 0⟩) (m := .attestation attestation)
    (hv := notMem) (later₁ := later) (after₁ := after) (moves₁ := .inl rule)
    (moves₂ := .handles moves) (sends₂ := sends)
  -- The rule runs at step 3, at slot zero's start.
  have confirmAt : ConfirmAt x v 0 store.genesisTimeMs.toNat 3
      ⟨⟨⟨store, getFastConfirmationStore store, none⟩, ∅⟩,
        ⟨⟨store, getFastConfirmationStore store, none⟩, ∅⟩⟩ fcr :=
    ⟨ruleTick, ruleKnown, ruleNext, ruleClock, slotStart, (fun _ h => by cases h), rfl, upToDate,
      startSlot, ⟨_, confirmed⟩⟩
  -- The vote is at step 6, at the deadline, read as a vote of the fork choice.
  have known : ((honestRun (anchor := store) (fun _ => rfl) x).cfg 6).nodes v =
      some ⟨⟨ticked, ∅⟩, ⟨ticked, ∅⟩⟩ := by
    rw [nodes, show (x.cfg 6).nodes v = _ from atNode]
    rfl
  have vote : VoteAt (honestRun (anchor := store) (fun _ => rfl) x) v 0 0 deadline 6
      ⟨⟨ticked, ∅⟩, ⟨ticked, ∅⟩⟩ attestation indexed :=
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
  have readings := readings_honestRun (anchor := store) (fun _ => rfl) x
  refine ⟨x, fun k => (f k).1, (delivery_honestRun _ x 0 Δ ΔW).mpr (startRun_delivery 0 Δ ΔW),
    readings.1.mpr startRun_clockAtTime, readings.2.1.mpr startRun_actsWithinSkew,
    readings.2.2.1.mpr startRun_noCrashDuring, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ⟨1, 0, startRun_comesOnlineAt, by omega⟩,
    ⟨6, atClock, by rw [show (x.cfg 6).nodes v = _ from atNode]; simp, by
      change v ∉ (startCfg _ _ _ v 0 store.genesisTimeMs.toNat deadline _ _ _ 6).crashed
      simp [(f 6).2.1]⟩,
    ⟨6, _, attestation, indexed, vote,
      (readings.2.2.2.1 0 ΔW 6 v).mpr (startRun_restartsBefore (by omega) (.inr rfl))⟩,
    ⟨3, _, fcr, confirmAt⟩, fun k l hl => ?_⟩
  · -- The only send is the vote of `v`, whose statements are its own.
    intro i e he s _ hs hne
    obtain ⟨-, rfl⟩ := startRun_sent_new (P := honestConfirming config .acceptAll sources
      store.genesisTimeMs anchorState anchorBlock (Assignment.single v 0 0))
      (start := fun _ => ⟨store, getFastConfirmationStore store, none⟩) (A := Finset.univ.erase v)
      (v := v) (s₁ := ⟨store, fcr, some 0⟩) (s₂ := ⟨ticked, fcr, some 0⟩)
      (m := .attestation attestation) later after he
    rw [show ((honestRun (anchor := store) (fun _ => rfl) x).cfg i).adv = Finset.univ.erase v
      from (f i).1] at hs
    exact absurd (honest _ hs) hne
  · -- No record on the run holds a block.
    intro _ _ u _ n _ lv _ _ hn _ _ _ signedBlock _ _ held
    by_cases same : v = u
    · subst same
      rw [nodes, show (x.cfg n).nodes v = _ from (f n).2.2.2.2.2.2] at hn
      split_ifs at hn <;> simp [mapLocal, projectState] at hn <;> subst hn <;> simp at held
    · rw [nodes, show (x.cfg n).nodes u = none from ((f n).2.2.2.1 u same).1] at hn
      cases hn
  · intro u slot committeeIndex time assigned atDeadline _ _ _ _ _ _
    obtain ⟨rfl, rfl, rfl, rfl⟩ := asked u slot committeeIndex time assigned atDeadline
    exact ⟨6, _, attestation, indexed, vote⟩
  · intro u slot committeeIndex time _ _ assigned atDeadline _ _ _ _ _
    obtain ⟨rfl, rfl, rfl, rfl⟩ := asked u slot committeeIndex time assigned atDeadline
    exact ⟨6, _, attestation, indexed, vote, committees⟩
  · -- The only slot start up to the deadline is genesis, where `v` runs the rule from the anchor.
    intro w slot start startOk o t₀' _ _ le ⟨i, _, hn, _⟩
    have same : w = v := by
      by_contra ne
      apply hn
      rw [nodes, show (x.cfg i).nodes w = none from ((f i).2.2.2.1 w (Ne.symm ne)).1]
      rfl
    subst same
    rw [only_slot_zero inSlot slot start startOk le]
    refine ⟨3, ⟨⟨store, ∅⟩, ⟨store, ∅⟩⟩, rfl, ?_, ruleAfter, upToDate⟩
    rw [nodes, show (x.cfg (3 + 1)).nodes w = _ from ruleNext]
    rfl
  · intro u slot committeeIndex time assigned atDeadline _ _ _ _ _ _
    obtain ⟨rfl, rfl, rfl, rfl⟩ := asked u slot committeeIndex time assigned atDeadline
    exact ⟨6, _, attestation, indexed, vote, committees⟩
  · -- The rule runs at slot zero's start, the only slot start of the duty.
    intro u slot hslot time hstart o t₀' _ _ _ ⟨i, _, hn, _⟩
    rw [Set.mem_singleton_iff] at hslot
    subst hslot
    have same : u = v := by
      by_contra ne
      exact hn ((f i).2.2.2.1 u (Ne.symm ne)).1
    subst same
    have atStart : time = store.genesisTimeMs.toNat := by
      obtain ⟨st, hst, rfl⟩ := hstart
      obtain ⟨st', hst', heq⟩ := slotStart
      rw [hst] at hst'
      cases hst'
      exact heq.symm
    subst atStart
    exact ⟨3, _, fcr, confirmAt⟩
  · exact (reachable_direct (honestRun (anchor := store) (fun _ => rfl) x)
      (fun _ => .anchor anchored) k v (mapLocal projectState l) (by rw [nodes, hl]; rfl)).1

end EthLib.Consensus.Models.Network.Direct
