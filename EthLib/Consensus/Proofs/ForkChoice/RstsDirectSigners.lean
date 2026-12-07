module

public import EthLib.Consensus.Proofs.ForkChoice.RstsDirectObligations
public import EthLib.Consensus.Proofs.ForkChoice.RstsDirectQuorum
public import EthLib.Consensus.Proofs.ForkChoice.RstsDirectWindows
public import EthLib.Consensus.Proofs.ForkChoice.RstsDirectStore
public import EthLib.Consensus.Proofs.ForkChoice.RstsDirectViews
public import EthLib.Consensus.Proofs.ForkChoice.RstsDirectSigned
public import EthLib.Consensus.Proofs.ForkChoice.RstsDirectDuties
public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.TargetCount
public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.HistoricalSigners
public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.DutySupport
public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.DutyWindows
public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.SourceWindowMargin
import all EthLib.Consensus.Proofs.ForkChoice.RstsDirectQuorum
import all EthLib.Consensus.Proofs.ForkChoice.RstsDirectWindows
import all EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.TargetCount
import all EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.SourceWindowMargin
import all EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.HistoricalTransport

/-!
# Proofs: honest signers and the votes they put on the wire, directly on the runs of rsts

A vote read in a store at a step was on the wire by the real time of that step.

A counted or signing validator is honest at a step when it is not corrupted there.

An honest store's time is the reading of its validator's own clock at the step where it is read.

Each theorem holds on every run, with the conditions on runs that it names.
-/

@[expose] public section

namespace EthLib.Consensus.Models.Network.Direct

open Base Uint64 Models Serialization.Ssz

variable {preset : Preset} {fork : Fork}

variable {config : Config} {checks : SignatureChecks} {sources : BlockSources preset fork}
  {anchorState : BeaconState preset fork} {anchorBlock : BeaconBlock preset fork}
  {assignment : Assignment preset} {genesisTimeMs : UInt64} {anchor : Store preset fork}

/-! ## The honest count of a caller's head -/

/-- A latest vote's target was signed in a message on the wire by the real time of the step.

The vote comes from an attestation with that target, which has an origin in the store. -/
private theorem exists_attestation_of_latestMessages_direct
    (x : Framework.RealStsMulticastMultisetLog.Exec
      (honestNode config checks sources anchorState anchorBlock assignment genesisTimeMs anchor))
    (anchored : getForkchoiceStore config anchorState anchorBlock = .ok anchor)
    {u : ValidatorIndex} {n : ℕ} {lu : Framework.RealStsMulticastMultisetLog.Local _ _ _}
    (callerKnown : (x.cfg n).nodes u = some lu) {v : ValidatorIndex}
    {message : LatestMessage fork} (found : lu.st.state.latestMessages[v]? = some message)
    {target : Checkpoint}
    (targetOk : lu.st.state.getCheckpointForBlock message.root
      (getLatestMessageEpoch preset message) = .ok target) :
    ∃ attestation : Attestation preset fork, attestation.data.target = target ∧
      lu.st.state.VoteOrigin config v attestation ∧ SignsTarget x v target (x.stamp n) := by
  obtain ⟨attestation, m, seen, same, signed, origin⟩ :=
    exists_signed_origin_of_latestMessages_direct x anchored callerKnown found
  have epoch : getLatestMessageEpoch preset message = attestation.data.target.epoch := by
    rw [same]
    unfold getLatestMessageEpoch LatestMessage.ofAttestation
    split
    · exact origin.targetEpoch.symm
    · rfl
  have root : message.root = attestation.data.beaconBlockRoot := by rw [same]; rfl
  rw [epoch, root] at targetOk
  have targetEq : attestation.data.target = target := by
    simpa [Store.getCheckpointForBlock, origin.targetRoot] using targetOk
  exact ⟨attestation, targetEq, origin,
    n, le_rfl, m, view_subset_sentOf x callerKnown seen, attestation.data, signed, targetEq⟩

open Classical in
/-- The bounds on stake that buy the honest count of a head, read in a store at a step.

The honest validators are up and honest from `first` to `last`, up at slot starts after `since`.

The Byzantine validators are the others, as are the dishonest outside voters.

The store read is the validator's own, at a step where it is known. -/
def TargetCountBounds
    (x : Framework.RealStsMulticastMultisetLog.Exec
      (honestNode config checks sources anchorState anchorBlock assignment genesisTimeMs anchor))
    (since first last : ℕ) (margin : ℕ) (u : ValidatorIndex) (n : ℕ) (head : Root) : Prop :=
  ∀ l, (x.cfg n).nodes u = some l →
  ∀ (state : BeaconState preset fork) (total soFar : Gwei) (slot epochStart lastSlot : Slot)
    (participants : Std.TreeSet ValidatorIndex),
    -- The state is the pulled-up state of the head.
    l.st.state.getPulledUpHeadState config head = .ok state →
    getTotalActiveBalance state = .ok total →
    l.st.state.getCurrentSlot config = .ok slot →
    computeStartSlotAtEpoch preset (computeEpochAtSlot preset slot) = .ok epochStart →
    subChecked slot 1 = .ok lastSlot →
    l.st.state.computeCommitteeWeightBetweenSlots head state epochStart lastSlot = .ok soFar →
    l.st.state.getCommitteesBetweenSlots head epochStart lastSlot = .ok participants →
    -- The Byzantine validators hold at most the threshold share of the stake of the members.
    --
    -- Those members are in the committees of the epoch so far.
    ByzantineStakeAtMost (fun v => balanceAt state v.toNat)
      (Store.activeMembers state participants)
      {v | v ∈ UpHonest x first last ∧ UpAtSlotStarts x v since last}
      config.CONFIRMATION_BYZANTINE_THRESHOLD.toNat 100 ∧
    -- The honest validators of the slots still to come hold what the rule counts for them.
    --
    -- They hold a third of the margin on top of it.
    3 * ((total.toNat - soFar.toNat) / 100 *
        (100 - config.CONFIRMATION_BYZANTINE_THRESHOLD.toNat)) + margin ≤
      3 * stake (fun v => balanceAt state v.toNat)
        {v ∈ ((unslashedActiveBalances state).map (·.1)).toFinset |
          v ∉ participants ∧ v ∈ UpHonest x first last ∧ UpAtSlotStarts x v since last}

/-- A bound on the Byzantine stake gives the honest count of the head of a known store.

The voters are up and honest throughout a window that reaches the call, a tick of the caller.

The store's clock reads at most the limit, and one clock is shared by all.

No crash cuts a reaction, and signatures of honest validators are not forged on the run. -/
theorem honestTargetVotes_of_byzantineStakeAtMost_direct
    (x : Framework.RealStsMulticastMultisetLog.Exec
      (honestNode config checks sources anchorState anchorBlock assignment genesisTimeMs anchor))
    (unforgeable : UnforgeableOnRun x)
    (noCut : Framework.RealStsMulticastMultisetLog.NoCrashDuring x.toObservedRun)
    (hclock : Framework.RealStsMulticastMultisetLog.ClockAtTime x.toObservedRun)
    (hacts : Framework.RealStsMulticastMultisetLog.ActsWithinSkew 0 x.toObservedRun)
    (anchored : getForkchoiceStore config anchorState anchorBlock = .ok anchor)
    (anchorSlot : anchorBlock.slot ≤ anchorState.slot)
    (sound : Invariant anchorState) (maxAligned : MaxEffectiveBalancesAligned preset)
    (slots : 0 < config.SLOT_DURATION_MS)
    (minLookahead : 1 ≤ preset.MIN_SEED_LOOKAHEAD.toNat)
    (maxLookahead : 1 ≤ preset.MAX_SEED_LOOKAHEAD.toNat)
    (ring : preset.MIN_SEED_LOOKAHEAD.toNat + 1 < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    {limit : ℕ} (stale : StaleHeadVotersInWindow x limit)
    (increment : preset.EFFECTIVE_BALANCE_INCREMENT.toNat % 100 = 0)
    {margin : ℕ} {u : ValidatorIndex} {n : ℕ} (callTick : x.lbl n = .tick u)
    {lu : Framework.RealStsMulticastMultisetLog.Local _ _ _}
    (callerKnown : (x.cfg n).nodes u = some lu) {tu : ℕ}
    (callerClock : (x.cfg n).clock u = some tu) (bounded : tu ≤ limit)
    {since first last : ℕ} (ordered : first ≤ last) (within : tu ≤ last)
    {head : Root} (headOk : ∃ node, lu.st.state.getHead config = .ok node ∧ node.root = head)
    (bounds : TargetCountBounds x since first last margin u n head) :
    HonestTargetVotes x since first last margin u n head := by
  classical
  intro l t known _ state support target slot epochStart lastSlot participants stateOk supportOk
    targetOk slotOk startOk lastOk participantsOk
  obtain rfl : lu = l := Option.some.inj (callerKnown.symm.trans known)
  obtain ⟨node, headRead, rfl⟩ := headOk
  obtain ⟨total, soFar, epochStart', lastSlot', score, adversary, totalOk, startOk', lastOk',
    soFarOk, scoreOk, adversaryOk, supportEq⟩ :=
    Store.computeHonestFfgSupportForCurrentTarget_eq stateOk slotOk supportOk
  obtain rfl := Except.ok.inj (startOk'.symm.trans startOk)
  obtain rfl := Except.ok.inj (lastOk'.symm.trans lastOk)
  obtain ⟨byzantine, remaining⟩ := bounds lu callerKnown state total soFar slot epochStart'
    lastSlot' participants stateOk totalOk slotOk startOk lastOk soFarOk participantsOk
  -- The honest validators are those up and honest in the window, up at its slot starts.
  set good : Set ValidatorIndex :=
    {v | v ∈ UpHonest x first last ∧ UpAtSlotStarts x v since last} with goodDef
  have aligned := ((reachable_direct x (fun _ => Store.Reachable.anchor anchored) n u lu
    callerKnown).1).getPulledUpHeadState_aligned sound maxAligned stateOk
  -- Each equivocator that the store lists is corrupted at the store's step.
  have corrupted : ∀ v ∈ lu.st.state.equivocatingIndices, v ∈ (x.cfg n).adv :=
    equivocatingIndices_honest_direct x unforgeable noCut slots (fun v member => by
      rw [Store.getForkchoiceStore_equivocatingIndices anchored] at member
      simp at member) n callerKnown
  -- The call is a tick of the caller, taken at the real time of its reading, within the window.
  have callTime : x.stamp n ≤ last :=
    (tick_at_real_time x hclock hacts callerClock callTick).2.trans (by exact_mod_cast within)
  -- So each equivocator is outside the window's honest set.
  have dishonest : ∀ v ∈ lu.st.state.equivocatingIndices, v ∉ good :=
    fun v member honest => UpHonest.not_adv honest.1 ordered callTime (corrupted v member)
  obtain ⟨counted, countedOk, _, scoreEq⟩ :=
    Store.getCurrentTargetScore_eq_stake stateOk targetOk totalOk scoreOk
  let scored := counted.toFinset.filter fun index => (match
      lu.st.state.latestMessages[index]? with
    | none => false
    | some message => decide (index ∉ lu.st.state.equivocatingIndices ∧
        (lu.st.state.getCheckpointForBlock message.root
          (getLatestMessageEpoch preset message)).toOption = some target)) = true
  let outside := {v ∈ ((unslashedActiveBalances state).map (·.1)).toFinset |
    v ∉ participants ∧ v ∈ UpHonest x first last ∧ UpAtSlotStarts x v since last}
  let honest := scored.filter (· ∈ good)
  have totalRead := totalOk
  simp only [getTotalActiveBalance, bind_ok_iff] at totalRead
  obtain ⟨active, activeOk, _⟩ := totalRead
  have activeEq := getActiveValidatorIndicesChecked_ok activeOk
  have countedActive : ∀ v ∈ counted,
      v ∈ (getActiveValidatorIndices state (getCurrentEpoch state)).toFinset := by
    intro v member
    exact List.mem_toFinset.mpr (mem_of_filterM_ok countedOk member)
  have countedFound : ∀ v ∈ counted, ∃ validator,
      state.validators.data[v.toNat]? = some validator ∧
      isActiveValidator validator (getCurrentEpoch state) = true := by
    intro v member
    apply (mem_iff_of_getActiveValidatorIndicesChecked_ok activeOk).mp
    rw [activeEq]
    exact mem_of_filterM_ok countedOk member
  have scoredMessage : ∀ v ∈ scored, ∃ message,
      lu.st.state.latestMessages[v]? = some message ∧
      v ∉ lu.st.state.equivocatingIndices ∧
      lu.st.state.getCheckpointForBlock message.root
        (getLatestMessageEpoch preset message) = .ok target := by
    intro v member
    have test := (Finset.mem_filter.mp member).2
    cases found : lu.st.state.latestMessages[v]? with
    | none => simp [found] at test
    | some message =>
      simp only [found, decide_eq_true_eq] at test
      refine ⟨message, rfl, test.1, ?_⟩
      cases read : lu.st.state.getCheckpointForBlock message.root
          (getLatestMessageEpoch preset message) with
      | error error => simp [read, Except.toOption] at test
      | ok checkpoint =>
        have eq : checkpoint = target := by simpa [read, Except.toOption] using test.2
        exact congrArg Except.ok eq
  -- Each scored voter is in the committees that the rule reads, since it voted for the target.
  have scoredIn : scored ⊆ Store.activeMembers state participants := by
    intro v member
    obtain ⟨message, latest, _, checkpointOk⟩ := scoredMessage v member
    obtain ⟨attestation, targetEq, origin, _⟩ :=
      exists_attestation_of_latestMessages_direct x anchored callerKnown latest checkpointOk
    have currentTarget : lu.st.state.getCurrentTarget config node.root =
        .ok attestation.data.target := by
      rw [targetEq]
      exact targetOk
    exact Store.mem_activeMembers.mpr
      ⟨mem_window_of_target_or_stale_direct x anchored anchorSlot minLookahead maxLookahead ring
        stale callerKnown callerClock bounded headRead slotOk startOk lastOk participantsOk
        currentTarget origin,
        countedFound v (List.mem_toFinset.mp (Finset.mem_filter.mp member).1)⟩
  -- The Byzantine cap covers counted Byzantine voters and the disjoint known equivocators.
  obtain ⟨weight, equivocation, weightOk, equivocationOk⟩ :=
    Store.computeAdversarialWeight_eq_ok adversaryOk
  obtain ⟨readMembers, readMembersOk, equivocationEq⟩ :=
    Store.exists_stake_equivocatorsOf_of_getEquivocationScore equivocationOk
  have readMembersEq := Except.ok.inj
    (readMembersOk.symm.trans participantsOk)
  subst readMembers
  have cap := Store.threshold_mul_stake_le_of_computeAdversarialWeight weightOk equivocationOk
    adversaryOk (Store.stake_le_computeCommitteeWeightBetweenSlots participantsOk weightOk
      fun _ member => Store.mem_activeMembers.mp member)
      (fun _ _ => Nat.mod_eq_zero_of_dvd
        (dvd_balanceAt_of_aligned aligned (Nat.dvd_of_mod_eq_zero increment) _))
  have badIn : scored.filter (· ∉ good) ∪
      lu.st.state.equivocatorsOf state participants ⊆
      (Store.activeMembers state participants).filter (· ∉ good) := by
    intro v member
    rcases Finset.mem_union.mp member with member | member
    · exact Finset.mem_filter.mpr ⟨scoredIn (Finset.mem_filter.mp member).1,
        (Finset.mem_filter.mp member).2⟩
    · have parts := Finset.mem_filter.mp member
      exact Finset.mem_filter.mpr ⟨parts.1, dishonest v parts.2⟩
  have apart : Disjoint (scored.filter (· ∉ good))
      (lu.st.state.equivocatorsOf state participants) := by
    apply Finset.disjoint_left.mpr
    intro v member equiv
    exact (scoredMessage v (Finset.mem_filter.mp member).1).choose_spec.2.1
      (Finset.mem_filter.mp equiv).2
  have badBound := stake_mono (w := fun v => balanceAt state v.toNat) badIn
  rw [stake, Finset.sum_union apart, ← stake, ← stake, equivocationEq] at badBound
  have byzantineBound : 100 * stake (fun v => balanceAt state v.toNat)
      ((Store.activeMembers state participants).filter (· ∉ good)) ≤
      config.CONFIRMATION_BYZANTINE_THRESHOLD.toNat *
        stake (fun v => balanceAt state v.toNat) (Store.activeMembers state participants) := by
    have bound := byzantine.2
    simpa [goodDef] using bound
  have badLe : stake (fun v => balanceAt state v.toNat)
      (scored.filter (· ∉ good)) ≤ adversary.toNat := by
    nlinarith
  have splitStake : stake (fun v => balanceAt state v.toNat) honest +
      stake (fun v => balanceAt state v.toNat) (scored.filter (· ∉ good)) =
      stake (fun v => balanceAt state v.toNat) scored := by
    have := Finset.sum_filter_add_sum_filter_not scored (· ∈ good)
      (fun v => balanceAt state v.toNat)
    simpa [stake, honest] using this
  have outsideActive : ∀ v ∈ outside,
      v ∈ (getActiveValidatorIndices state (getCurrentEpoch state)).toFinset := by
    intro v member
    -- An unslashed active index names an active validator at its own position.
    have listed := List.mem_toFinset.mp (Finset.mem_filter.mp member).1
    simp only [List.mem_map, unslashedActiveBalances, List.mem_filterMap,
      Option.ite_none_right_eq_some, Option.some.injEq, Prod.exists] at listed
    obtain ⟨_, _, ⟨validator, position, inZip, flags, same⟩, rfl⟩ := listed
    cases same
    simp only [Bool.and_eq_true] at flags
    apply List.mem_toFinset.mpr
    simp only [getActiveValidatorIndices, List.mem_filterMap, Option.ite_none_right_eq_some,
      Option.some.injEq, Prod.exists]
    exact ⟨validator, position, inZip, flags.1, rfl⟩
  -- A scored voter is in the committees, so no honest scored voter is outside them.
  have disjoint : Disjoint honest outside := by
    apply Finset.disjoint_left.mpr
    intro v member other
    exact (Finset.mem_filter.mp other).2.1
      (Store.mem_activeMembers.mp (scoredIn (Finset.mem_filter.mp member).1)).1
  refine ⟨honest ∪ outside, ?_, ?_⟩
  · intro v member
    rcases Finset.mem_union.mp member with member | member
    · obtain ⟨scoredMem, honestMem⟩ := Finset.mem_filter.mp member
      obtain ⟨message, latest, _, checkpointOk⟩ := scoredMessage v scoredMem
      obtain ⟨_, _, _, signs⟩ :=
        exists_attestation_of_latestMessages_direct x anchored callerKnown latest checkpointOk
      exact ⟨honestMem.1, honestMem.2, countedActive v
        (List.mem_toFinset.mp (Finset.mem_filter.mp scoredMem).1), Or.inl signs⟩
    · exact ⟨(Finset.mem_filter.mp member).2.2.1, (Finset.mem_filter.mp member).2.2.2,
        outsideActive v member,
        Or.inr (Finset.mem_filter.mp member).2.1⟩
  · have unionStake : stake (fun v => balanceAt state v.toNat) (honest ∪ outside) =
        stake (fun v => balanceAt state v.toNat) honest +
        stake (fun v => balanceAt state v.toNat) outside := Finset.sum_union disjoint
    change score.toNat = stake (fun v => balanceAt state v.toNat) scored at scoreEq
    rw [unionStake, supportEq]
    change 3 * _ + margin ≤ 3 * stake _ outside at remaining
    omega

/-! ## Signers of justified checkpoints -/

/-- A store's justified checkpoint after an epoch has a signer from the set, on the wire there.

The store is read at a step where its clock reads at most the time. -/
private theorem justifiedSigned_at_core
    (x : Framework.RealStsMulticastMultisetLog.Exec
      (honestNode config checks sources anchorState anchorBlock assignment genesisTimeMs anchor))
    {g : ForkedBeaconState preset} {epoch horizon : Epoch} {last : ℕ}
    (anchored : getForkchoiceStore config anchorState anchorBlock = .ok anchor)
    (anchorSlot : anchorBlock.slot = anchorState.slot)
    (anchorHeader : anchorState.latestBlockHeader.slot = anchorBlock.slot ∧
      anchorState.latestBlockHeader.proposerIndex = anchorBlock.proposerIndex ∧
      anchorState.latestBlockHeader.parentRoot = anchorBlock.parentRoot ∧
      SszType.hashTreeRoot anchorBlock.body = .ok anchorState.latestBlockHeader.bodyRoot)
    (anchorZero : anchorState.latestBlockHeader.stateRoot = Vector.replicate 32 0)
    (slots : 0 < config.SLOT_DURATION_MS) (parameters : DirectSafety.Parameters preset)
    (delay : preset.InclusionDelayPositive)
    (genesis : Genesis config checks g) (pre : Run config checks g ⟨fork, anchorState⟩)
    (roots : HeldBlockStateRootsNonzero x last) (absent : AnchorParentAbsent x last)
    (heldEarly : HeldStatesBeforeUpgrade x last)
    (bounded : HonestStoreEpochsBounded x horizon last)
    (enough : HeldRunStakeFloor x pre horizon last)
    (terminal : HeldTerminalStakeFloor x horizon last)
    (afterAnchor : getCurrentEpoch anchorState ≤ epoch)
    {w : ValidatorIndex} {k : ℕ} {l : Framework.RealStsMulticastMultisetLog.Local _ _ _}
    (known : (x.cfg k).nodes w = some l) {t : ℕ} (clock : (x.cfg k).clock w = some t)
    (high : t ≤ last) {slot : Slot}
    (slotOk : l.st.state.getCurrentSlot config = .ok slot)
    (later : epoch < l.st.state.justifiedCheckpoint.epoch)
    (p : ValidatorIndex → Prop) [DecidablePred p]
    (fewCounted : ∀ (root : Root) (base state : BeaconState preset fork) (total : Gwei),
      l.st.state.blockStates[root]? = some base →
      (state = base ∨ ∃ (slot : Slot) (childRoot : Root) (child : BeaconBlock preset fork),
        l.st.state.blocks[childRoot]? = some child ∧ child.parentRoot = root ∧
        slot ≤ child.slot ∧ processSlots config checks base slot = .ok state) →
      l.st.state.getCheckpointBlock root l.st.state.justifiedCheckpoint.epoch =
        .ok l.st.state.justifiedCheckpoint.root →
      epoch < getCurrentEpoch state →
      l.st.state.justifiedCheckpoint.epoch ≤ getCurrentEpoch state →
      (getCurrentEpoch state).toNat ≤ l.st.state.justifiedCheckpoint.epoch.toNat + 1 →
      (getCurrentEpoch state).toNat ≤ horizon.toNat →
      getTotalActiveBalance state = .ok total →
      3 * stake (fun v => balanceAt state v.toNat) {v ∈ quorumVoters state | ¬p v} <
        2 * total.toNat) :
    ∃ v, p v ∧ ∃ m ∈ sentOf (x.cfg k), ∃ data,
      (v, data) ∈ statements config checks anchorState anchorBlock m ∧
      data.target = l.st.state.justifiedCheckpoint ∧ data.slot < slot := by
  have reached := (forwardReachableWith_direct x
    (fun _ => Store.ForwardReachableWith.anchor anchored) k w l known).1
  obtain ⟨sound, anchorEarly, -⟩ := DirectSafety.run_justified_separated pre genesis
  have positive : 0 < preset.SLOTS_PER_EPOCH.toNat := by have := parameters.slots; omega
  have window : 2 * preset.SLOTS_PER_EPOCH.toNat ≤ preset.SLOTS_PER_HISTORICAL_ROOT.toNat := by
    have := parameters.roots; omega
  have apart := parameters.lookahead
  -- The checkpoint is after the anchor's epoch, so one count set it.
  have afterNat := UInt64.lt_iff_toNat_lt.mp later
  have anchorNat := UInt64.le_iff_toNat_le.mp afterAnchor
  obtain ⟨root, base, counted, pulled, held, shape, pulledOk, pulledC, changed⟩ :=
    reached.justified_counted sound (UInt64.lt_iff_toNat_lt.mpr (by omega))
  -- The count moved the checkpoint, to the counting state's current or previous epoch.
  have moved : pulled.currentJustifiedCheckpoint ≠ counted.currentJustifiedCheckpoint :=
    fun same => changed (same.symm.trans pulledC)
  obtain ⟨⟨countedLater, countedEpoch⟩, rootRead⟩ : (GENESIS_EPOCH + 1 < getCurrentEpoch counted ∧
      (getCurrentEpoch counted).toNat ≤ l.st.state.justifiedCheckpoint.epoch.toNat + 1 ∧
      l.st.state.justifiedCheckpoint.epoch.toNat ≤ (getCurrentEpoch counted).toNat) ∧
      getBlockRoot counted l.st.state.justifiedCheckpoint.epoch =
        .ok l.st.state.justifiedCheckpoint.root := by
    rcases processJustificationAndFinalization_reads pulledOk with ⟨-, same⟩ |
      ⟨late, _, _, _, _, _, _, _, _, _, _, weighed⟩
    · exact (moved (same ▸ rfl)).elim
    rcases weighJustificationAndFinalization_currentJustified weighed with ⟨same, -⟩ |
      ⟨current, -, -, -, -, -, epochEq, rootOk⟩
    · exact (moved same).elim
    have rootRead : getBlockRoot counted l.st.state.justifiedCheckpoint.epoch =
        .ok l.st.state.justifiedCheckpoint.root := by
      rw [← pulledC]
      exact rootOk
    refine ⟨?_, rootRead⟩
    rw [← pulledC, epochEq]
    refine ⟨late, ?_⟩
    cases current
    · simp only [Bool.false_eq_true, ↓reduceIte, getPreviousEpoch_toNat]
      have := UInt64.lt_iff_toNat_lt.mp late
      simp only [GENESIS_EPOCH] at this
      omega
    · simp
  -- The store's epoch bounds the checkpoint, and the horizon bounds the store's epoch.
  have epochOk : l.st.state.getCurrentStoreEpoch config = .ok (computeEpochAtSlot preset slot) := by
    simp [Store.getCurrentStoreEpoch, slotOk, bind, Except.bind, pure, Except.pure]
  have checkpointBound := (reached.forwardReachable.justified_epoch_le_current sound slots
    (UInt64.le_of_eq anchorSlot) epochOk).1
  have horizonBound := bounded w k l t known clock high _ epochOk
  have upper : (getCurrentEpoch counted).toNat ≤ horizon.toNat + 1 := by
    have := UInt64.le_iff_toNat_le.mp checkpointBound
    have := UInt64.le_iff_toNat_le.mp horizonBound
    omega
  -- The participation of the counting state is backed by early or held votes.
  obtain ⟨anchorPending, anchorFlags⟩ :=
    DirectSafety.inherited_participation pre Run.nil parameters genesis
  obtain ⟨baseFlags, basePending, baseEarly⟩ := reached.held_participation
    (UInt64.le_of_eq anchorSlot) positive window apart anchorFlags anchorPending anchorEarly held
  -- The counting state is the held state, or one cached slot of a state on its way to a child.
  have shapeCopy := shape
  obtain ⟨state, path, cached, sameSlot⟩ : ∃ state,
      (state = base ∨ ∃ slot, processSlots config checks base slot = .ok state) ∧
        (counted = base ∨ processSlot state = .ok counted) ∧ state.slot = counted.slot := by
    rcases shapeCopy with rfl | ⟨state, -, -, -, -, -, path, -, countedOk⟩
    · exact ⟨counted, .inl rfl, .inl rfl, rfl⟩
    · exact ⟨state, path, .inr countedOk, (processSlot_slot countedOk).symm⟩
  -- The slots and the cached slot keep the backing.
  have backed : TargetFlagsVoted ({vote | vote.2.target.epoch ≤ getCurrentEpoch anchorState} ∪
        l.st.state.votesBelow config checks root) counted ∧
      PendingVoted ({vote | vote.2.target.epoch ≤ getCurrentEpoch anchorState} ∪
        l.st.state.votesBelow config checks root) counted := by
    rcases shape with rfl | ⟨state, -, -, -, -, -, path, -, countedOk⟩
    · exact ⟨baseFlags, basePending⟩
    · obtain ⟨stateFlags, statePending, -⟩ : TargetFlagsVoted _ state ∧ PendingVoted _ state ∧
          JustifiedEarly state := by
        rcases path with rfl | ⟨_, slotsOk⟩
        · exact ⟨baseFlags, basePending, baseEarly⟩
        · exact votedParticipation_processSlots positive window apart baseFlags basePending
            baseEarly slotsOk
      exact ⟨stateFlags.of_processSlot positive window countedOk,
        statePending.of_processSlot countedOk⟩
  -- Byzantine stake is below two thirds where the count ran.
  have epochLt : epoch < getCurrentEpoch counted := by
    have := countedEpoch.2
    exact UInt64.lt_iff_toNat_lt.mpr (by omega)
  have justifiedLe : l.st.state.justifiedCheckpoint.epoch ≤ getCurrentEpoch counted :=
    UInt64.le_iff_toNat_le.mpr countedEpoch.2
  have justifiedAfter : getCurrentEpoch anchorState < l.st.state.justifiedCheckpoint.epoch :=
    UInt64.lt_iff_toNat_lt.mpr (by omega)
  -- The store walks from the counting root to the justified checkpoint, less than a buffer back.
  obtain ⟨reachedSlot, path'⟩ : ∃ reachedSlot,
      state = base ∨ processSlots config checks base reachedSlot = .ok state := by
    rcases path with same | ⟨reachedSlot, slotsOk⟩
    · exact ⟨0, .inl same⟩
    · exact ⟨reachedSlot, .inr slotsOk⟩
  have walk : l.st.state.getCheckpointBlock root l.st.state.justifiedCheckpoint.epoch =
      .ok l.st.state.justifiedCheckpoint.root :=
    (reached.counted_history anchorSlot anchorHeader anchorZero
      (roots w k l t known clock high) held path' cached
      (fun _ start startOk => by
        have startNat := (computeStartSlotAtEpoch_ok_iff.mp startOk).2
        have epochLe := countedEpoch.1
        rw [getCurrentEpoch_toNat] at epochLe
        have slotLt := Nat.lt_div_mul_add (a := counted.slot.toNat) positive
        have spread := Nat.mul_le_mul_right preset.SLOTS_PER_EPOCH.toNat epochLe
        rw [Nat.add_mul, Nat.one_mul] at spread
        rw [startNat, sameSlot]
        omega)
      rootRead
      (fun start startOk => by
        have startNat := (computeStartSlotAtEpoch_ok_iff.mp startOk).2
        have epochLt := UInt64.lt_iff_toNat_lt.mp justifiedAfter
        rw [getCurrentEpoch_toNat] at epochLt
        have slotLt := Nat.lt_div_mul_add (a := anchorState.slot.toNat) positive
        have spread :=
          Nat.mul_le_mul_right preset.SLOTS_PER_EPOCH.toNat (Nat.succ_le_of_lt epochLt)
        rw [Nat.succ_mul] at spread
        exact UInt64.le_iff_toNat_le.mpr (by rw [startNat]; omega))).2
  -- No state of the count is after the horizon, since the store's epoch is not.
  have stateBound := reached.forwardReachable.blockState_epoch_le_current slots
    (UInt64.le_of_eq anchorSlot) epochOk
  have insideHeld : ∀ {r : Root} {s : BeaconState preset fork},
      l.st.state.blockStates[r]? = some s → (getCurrentEpoch s).toNat ≤ horizon.toNat :=
    fun found => Nat.le_trans (UInt64.le_iff_toNat_le.mp (stateBound _ _ found))
      (UInt64.le_iff_toNat_le.mp horizonBound)
  have few : ∀ total, getTotalActiveBalance counted = .ok total →
      3 * stake (fun index => balanceAt counted index.toNat)
        {v ∈ quorumVoters counted | ¬p v} < 2 * total.toNat := by
    intro total totalOk
    rcases shape with rfl | ⟨state, childRoot, child, childFound, parent, before, path, -,
      countedOk⟩
    · exact fewCounted root counted counted total held (.inl rfl) walk epochLt justifiedLe
        countedEpoch.1 (insideHeld held) totalOk
    · -- Caching a slot keeps the registry, the balances and the slot that the count reads.
      obtain ⟨_, rfl⟩ := processSlot_ok countedOk
      obtain ⟨childState, childStored, -⟩ := reached.reachable.blockStatesFromParents childFound
      have childSlot := reached.reachable.blockState_slot_eq anchorSlot childFound childStored
      rcases path with rfl | ⟨reachedSlot, slotsOk⟩
      · exact fewCounted root state state total held (.inl rfl) walk epochLt justifiedLe
          countedEpoch.1 (insideHeld held) totalOk
      · have slotLe : reachedSlot ≤ child.slot := by
          rw [← (processSlots_slot slotsOk).2]
          exact UInt64.le_of_lt before
        refine fewCounted root base state total held
          (.inr ⟨reachedSlot, childRoot, child, childFound, parent, slotLe, slotsOk⟩) walk
          epochLt justifiedLe countedEpoch.1 ?_ totalOk
        have epochLe : getCurrentEpoch state ≤ getCurrentEpoch childState := by
          have : state.slot ≤ childState.slot := by
            rw [childSlot, (processSlots_slot slotsOk).2]
            exact slotLe
          rw [UInt64.le_iff_toNat_le, getCurrentEpoch_toNat, getCurrentEpoch_toNat]
          exact Nat.div_le_div_right (UInt64.le_iff_toNat_le.mp this)
        exact Nat.le_trans (UInt64.le_iff_toNat_le.mp epochLe) (insideHeld childStored)
  -- The count's active stake is above one and a half increments, from the stake floors.
  have large := counted_stake_large_direct x anchored anchorSlot genesis pre absent heldEarly
    enough terminal known clock high held shape countedLater upper
  -- The count passed, so a quorum voter in the set voted for the checkpoint.
  obtain ⟨current, vote, member, voter, link, target⟩ :=
    processJustificationAndFinalization_exists_voter p backed.1 backed.2 large few pulledOk
      moved
  rw [pulledC] at target
  have voteEpoch : getCurrentEpoch anchorState < vote.2.target.epoch := by
    rw [target]
    exact UInt64.lt_iff_toNat_lt.mpr (by omega)
  rcases member with earlier | below
  · exact absurd earlier (UInt64.not_le.mpr voteEpoch)
  have voteWalk : l.st.state.getCheckpointBlock root vote.2.target.epoch =
      .ok vote.2.target.root := by
    rw [target]
    exact walk
  -- The vote was cast in a block that the store holds, so it is a statement on the wire there.
  obtain ⟨m, sent, signed, before⟩ := exists_sent_of_votesBelow_direct x anchored anchorSlot
    slots positive apart delay known (absent w k l t known clock high) below voteWalk slotOk
  exact ⟨vote.1, voter, m, sent, vote.2, signed, target, before⟩

/-- A store's justified checkpoint after an epoch has a signer from a set the count cannot miss.

The store is read at a step where its clock reads at most the time.

The signer's vote is on the wire at a step no later in real time than the store's step. -/
theorem justifiedSigned_at_direct
    (x : Framework.RealStsMulticastMultisetLog.Exec
      (honestNode config checks sources anchorState anchorBlock assignment genesisTimeMs anchor))
    {g : ForkedBeaconState preset} {epoch horizon : Epoch} {last : ℕ}
    (anchored : getForkchoiceStore config anchorState anchorBlock = .ok anchor)
    (anchorSlot : anchorBlock.slot = anchorState.slot)
    -- The anchor's latest header must be the anchor block's, with a zero state root.
    (anchorHeader : anchorState.latestBlockHeader.slot = anchorBlock.slot ∧
      anchorState.latestBlockHeader.proposerIndex = anchorBlock.proposerIndex ∧
      anchorState.latestBlockHeader.parentRoot = anchorBlock.parentRoot ∧
      SszType.hashTreeRoot anchorBlock.body = .ok anchorState.latestBlockHeader.bodyRoot)
    (anchorZero : anchorState.latestBlockHeader.stateRoot = Vector.replicate 32 0)
    (slots : 0 < config.SLOT_DURATION_MS) (parameters : DirectSafety.Parameters preset)
    (delay : preset.InclusionDelayPositive)
    (genesis : Genesis config checks g) (pre : Run config checks g ⟨fork, anchorState⟩)
    (roots : HeldBlockStateRootsNonzero x last) (absent : AnchorParentAbsent x last)
    (heldEarly : HeldStatesBeforeUpgrade x last)
    (bounded : HonestStoreEpochsBounded x horizon last)
    (enough : HeldRunStakeFloor x pre horizon last)
    (terminal : HeldTerminalStakeFloor x horizon last)
    (afterAnchor : getCurrentEpoch anchorState ≤ epoch)
    {w : ValidatorIndex} {k : ℕ} {l : Framework.RealStsMulticastMultisetLog.Local _ _ _}
    (known : (x.cfg k).nodes w = some l) {t : ℕ} (clock : (x.cfg k).clock w = some t)
    (high : t ≤ last) {slot : Slot}
    (slotOk : l.st.state.getCurrentSlot config = .ok slot)
    (later : epoch < l.st.state.justifiedCheckpoint.epoch)
    (p : ValidatorIndex → Prop) [DecidablePred p]
    -- The set misses the count when the quorum voters outside it hold less than two thirds.
    --
    -- Those two thirds are of the total active balance.
    --
    -- That bound must hold for each state that the store counts in.
    (fewCounted : ∀ (root : Root) (base state : BeaconState preset fork) (total : Gwei),
      l.st.state.blockStates[root]? = some base →
      (state = base ∨ ∃ (slot : Slot) (childRoot : Root) (child : BeaconBlock preset fork),
        l.st.state.blocks[childRoot]? = some child ∧ child.parentRoot = root ∧
        slot ≤ child.slot ∧ processSlots config checks base slot = .ok state) →
      l.st.state.getCheckpointBlock root l.st.state.justifiedCheckpoint.epoch =
        .ok l.st.state.justifiedCheckpoint.root →
      epoch < getCurrentEpoch state →
      l.st.state.justifiedCheckpoint.epoch ≤ getCurrentEpoch state →
      (getCurrentEpoch state).toNat ≤ l.st.state.justifiedCheckpoint.epoch.toNat + 1 →
      (getCurrentEpoch state).toNat ≤ horizon.toNat →
      getTotalActiveBalance state = .ok total →
      3 * stake (fun v => balanceAt state v.toNat) {v ∈ quorumVoters state | ¬p v} <
        2 * total.toNat) :
    ∃ v, p v ∧ ∃ i, x.stamp i ≤ x.stamp k ∧ ∃ m ∈ sentOf (x.cfg i), ∃ data,
      (v, data) ∈ statements config checks anchorState anchorBlock m ∧
      data.target = l.st.state.justifiedCheckpoint ∧ data.slot < slot := by
  obtain ⟨v, chosen, m, sent, data, signed, target, before⟩ := justifiedSigned_at_core x anchored
    anchorSlot anchorHeader anchorZero slots parameters delay genesis pre roots absent heldEarly
    bounded enough terminal afterAnchor known clock high slotOk later p fewCounted
  exact ⟨v, chosen, k, le_rfl, m, sent, data, signed, target, before⟩

/-- Each up-to-date honest store's justified checkpoint after an epoch has an honest signer.

The stores are read right after ticks of their own, their clocks within the interval.

The signer is up and honest throughout the Byzantine bound's window, which ends at the last time.

It is up at each slot start after `since`, up to the last time. -/
theorem justifiedHonestlySigned_direct
    (x : Framework.RealStsMulticastMultisetLog.Exec
      (honestNode config checks sources anchorState anchorBlock assignment genesisTimeMs anchor))
    (hclock : Framework.RealStsMulticastMultisetLog.ClockAtTime x.toObservedRun)
    (hacts : Framework.RealStsMulticastMultisetLog.ActsWithinSkew 0 x.toObservedRun)
    {g : ForkedBeaconState preset} {epoch horizon : Epoch} {windowFirst since first last : ℕ}
    (anchored : getForkchoiceStore config anchorState anchorBlock = .ok anchor)
    (anchorSlot : anchorBlock.slot = anchorState.slot)
    -- The anchor's latest header must be the anchor block's, with a zero state root.
    --
    -- The genesis state has one, since its latest header is that of the genesis block.
    --
    -- So has the state after the anchor block, since block processing stores a zero state root.
    --
    -- The anchor store checks neither, and without them a justified root may be one no store holds.
    (anchorHeader : anchorState.latestBlockHeader.slot = anchorBlock.slot ∧
      anchorState.latestBlockHeader.proposerIndex = anchorBlock.proposerIndex ∧
      anchorState.latestBlockHeader.parentRoot = anchorBlock.parentRoot ∧
      SszType.hashTreeRoot anchorBlock.body = .ok anchorState.latestBlockHeader.bodyRoot)
    (anchorZero : anchorState.latestBlockHeader.stateRoot = Vector.replicate 32 0)
    (slots : 0 < config.SLOT_DURATION_MS) (parameters : DirectSafety.Parameters preset)
    (delay : preset.InclusionDelayPositive)
    -- The anchor state ends a run from a deposited genesis.
    (genesis : Genesis config checks g) (pre : Run config checks g ⟨fork, anchorState⟩)
    (roots : HeldBlockStateRootsNonzero x last) (absent : AnchorParentAbsent x last)
    (heldEarly : HeldStatesBeforeUpgrade x last)
    (bounded : HonestStoreEpochsBounded x horizon last)
    -- The stake floors bound the active stake.
    (enough : HeldRunStakeFloor x pre horizon last)
    (terminal : HeldTerminalStakeFloor x horizon last)
    -- The epoch is at or after the anchor's.
    (afterAnchor : getCurrentEpoch anchorState ≤ epoch)
    -- Byzantine stake is below two thirds wherever an honest store counts votes for a later target.
    --
    -- Its window ends at the last time, and starts no later.
    (ordered : windowFirst ≤ last)
    (byzantine : ByzantineCountedStake x epoch windowFirst since first last) :
    JustifiedHonestlySigned x epoch windowFirst since first last := by
  classical
  intro w k l t slot tick known clock low high upToDate slotOk later
  -- The store's tick is taken at the real time of its reading, within the window.
  --
  -- One clock is shared by all.
  have clock₀ : (x.cfg k).clock w = some t :=
    ((x.step_at k).clock_eq (by rw [tick]; intro _; simp) (by rw [tick]; simp)).symm.trans clock
  have tickTime : x.stamp (k + 1) ≤ last := by
    rw [(tick_at_real_time x hclock hacts clock₀ tick).1]
    exact_mod_cast high
  -- The checkpoint was set by one count of votes, which a quorum voter up and honest signed.
  --
  -- That voter is not corrupted at the store's step, and its vote is on the wire there.
  obtain ⟨v, honest, m, sent, data, signed, target, before⟩ := justifiedSigned_at_core x anchored
    anchorSlot anchorHeader anchorZero slots parameters delay genesis pre roots absent heldEarly
    bounded enough terminal afterAnchor known clock high slotOk later
    (fun v => v ∈ UpHonest x windowFirst last ∧ UpAtSlotStarts x v since last)
    fun root base state total held shape _ epochLt _ _ _ totalOk => by
      have bound := byzantine w (k + 1) l t state total known clock low high upToDate
        ⟨root, base, held, shape.imp id fun ⟨slot, childRoot, child, found, parent, le, ok⟩ =>
          ⟨checks, slot, childRoot, child, found, parent, le, ok⟩⟩ epochLt totalOk
      simpa using bound
  exact ⟨v, honest.1, honest.2, k + 1, UpHonest.not_adv honest.1 ordered tickTime, le_rfl, m, sent,
    data, signed, target, before⟩

/-! ## Honest supporters of a confirmed block -/

open Classical in
/-- A caller margin with the window reserve has an honest supporter of the root.

The reserve's honest set is the validators up and honest throughout a window that reaches the call.

That supporter is not corrupted at the caller's step, and its vote is on the wire there.

No crash cuts a reaction, and signatures of honest validators are not forged on the run. -/
theorem honest_vote_of_caller_margin_direct
    (x : Framework.RealStsMulticastMultisetLog.Exec
      (honestNode config checks sources anchorState anchorBlock assignment genesisTimeMs anchor))
    (unforgeable : UnforgeableOnRun x)
    (noCut : Framework.RealStsMulticastMultisetLog.NoCrashDuring x.toObservedRun)
    (hclock : Framework.RealStsMulticastMultisetLog.ClockAtTime x.toObservedRun)
    (hacts : Framework.RealStsMulticastMultisetLog.ActsWithinSkew 0 x.toObservedRun)
    (slots : 0 < config.SLOT_DURATION_MS)
    (minLookahead : 1 ≤ preset.MIN_SEED_LOOKAHEAD.toNat)
    (maxLookahead : 1 ≤ preset.MAX_SEED_LOOKAHEAD.toNat)
    (ring : preset.MIN_SEED_LOOKAHEAD.toNat + 3 < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    {time : ℕ}
    (anchored : getForkchoiceStore config anchorState anchorBlock = .ok anchor)
    (anchorSlot : anchorBlock.slot = anchorState.slot)
    {u : ValidatorIndex} {n : ℕ} (callTick : x.lbl n = .tick u)
    {lu : Framework.RealStsMulticastMultisetLog.Local _ _ _}
    (callerKnown : (x.cfg n).nodes u = some lu) {tu : ℕ}
    (callerClock : (x.cfg n).clock u = some tu)
    {head root : Root} {source : BeaconState preset fork}
    {slot first last : Slot} {block parent : BeaconBlock preset fork} {boost maximum : Gwei}
    (slotOk : lu.st.state.getCurrentSlot config = .ok slot)
    (blockOk : lu.st.state.block root = .ok block)
    (parentOk : lu.st.state.block block.parentRoot = .ok parent)
    (firstOk : addChecked parent.slot 1 = .ok first) (lastOk : subChecked slot 1 = .ok last)
    (maximumOk : lu.st.state.computeCommitteeWeightBetweenSlots head source first last =
      .ok maximum)
    {shift : ℕ} {support discount adversary : Gwei} (registry : source.RegistryWithinLimit)
    (aligned : EffectiveBalancesAligned source)
    (increment : preset.EFFECTIVE_BALANCE_INCREMENT.toNat % 100 = 0)
    (supportOk : lu.st.state.scoreFromTally (lu.st.state.tallyVotes source)
      ⟨root, .pending⟩ = .ok support)
    (discountOk : lu.st.state.computeEmptySlotSupportDiscount config head source root =
      .ok discount)
    (adversaryOk : lu.st.state.getAdversarialWeight config head source root = .ok adversary)
    (margin : maximum.toNat + boost.toNat + 2 * adversary.toNat + shift <
      discount.toNat + 2 * support.toNat)
    (callerTime : tu ≤ time) {windowFirst : ℕ} (ordered : windowFirst ≤ time)
    {finish : Slot}
    (reserve : SourceWindowReserve (J := UpHonest x windowFirst time) (config := config)
      lu.st.state head source first finish)
    {r : ValidatorIndex} {j : ℕ} {lr : Framework.RealStsMulticastMultisetLog.Local _ _ _}
    (referenceKnown : (x.cfg j).nodes r = some lr) {tr : ℕ}
    (referenceClock : (x.cfg j).clock r = some tr) (referenceTime : time ≤ tr)
    (referenceUpToDate : UpToDate config checks sources tr lr.st.view lr.st.state)
    {referenceSlot : Slot}
    (referenceSlotOk : lr.st.state.getCurrentSlot config = .ok referenceSlot)
    (finishOk : subChecked referenceSlot 1 = .ok finish)
    (headDescends : lu.st.state.isAncestor ⟨head, .pending⟩ ⟨root, .pending⟩ = .ok true)
    {historical : Root} {callerEpoch historicalEpoch : Epoch}
    (historicalBelow : lu.st.state.isAncestor ⟨block.parentRoot, .pending⟩
      ⟨historical, .pending⟩ = .ok true)
    (callerEpochOk : lu.st.state.getCurrentStoreEpoch config = .ok callerEpoch)
    (historicalEpochOk : lu.st.state.getBlockEpoch historical = .ok historicalEpoch)
    (near : callerEpoch.toNat ≤ historicalEpoch.toNat + 1)
    (absent : AnchorParentAbsent x time) :
    -- That supporter sent a vote, by the call, for a block above the root, before the call's slot.
    ∃ v i, v ∉ (x.cfg i).adv ∧ x.stamp i ≤ x.stamp n ∧ ∃ m ∈ sentOf (x.cfg i), ∃ data,
      (v, data) ∈ statements config checks anchorState anchorBlock m ∧ data.slot < slot ∧
      lu.st.state.isAncestor ⟨data.beaconBlockRoot, .pending⟩ ⟨root, .pending⟩ = .ok true := by
  classical
  have reached := (forwardReachableWith_direct x
    (fun _ => Store.ForwardReachableWith.anchor anchored) n u lu callerKnown).1
  have parentFound := Store.block_ok_iff.mp parentOk
  -- The call's epoch is at most one after the parent's, through the historical block.
  have callerEq : computeEpochAtSlot preset slot = callerEpoch := by
    simpa [Store.getCurrentStoreEpoch, slotOk, bind, Except.bind, pure, Except.pure]
      using callerEpochOk
  subst callerEq
  obtain ⟨historicalBlock, historicalBlockOk, historicalEq⟩ :
      ∃ b, lu.st.state.block historical = .ok b ∧
        computeEpochAtSlot preset b.slot = historicalEpoch := by
    simp only [Store.getBlockEpoch, bind_ok_iff, pure, Except.pure, Except.ok.injEq]
      at historicalEpochOk
    exact historicalEpochOk
  obtain ⟨parent', parentFound', historicalLe⟩ :=
    Store.slot_le_of_isAncestor (Store.block_ok_iff.mp historicalBlockOk) historicalBelow
  rw [parentFound, Option.some.injEq] at parentFound'
  subst parentFound'
  have historicalParent := epoch_le_of_slot_le (preset := preset) historicalBlock.slot
    parent.slot (UInt64.le_iff_toNat_le.mp historicalLe)
  rw [historicalEq] at historicalParent
  have nearParent : (computeEpochAtSlot preset slot).toNat ≤
      (computeEpochAtSlot preset parent.slot).toNat + 1 := by omega
  obtain ⟨startSlot, advParticipants, I, firstLe, slotsOrdered, advOk, supportEq, supIn, equivIn,
    equivAre, apart, cover⟩ := caller_margin_sets (UInt64.le_of_eq anchorSlot) reached
      (absent u n lu tu callerKnown callerClock callerTime) minLookahead maxLookahead ring slotOk
      blockOk parentOk firstOk lastOk headDescends nearParent registry aligned increment
      supportOk adversaryOk
  -- The reserve bounds the Byzantine stake of the adversary's window, which ends by `finish`.
  --
  -- The adversary's window ends by the reserve's end, read in the reference store.
  have lastLe : last ≤ finish := previousSlot_le_of_time_le_direct x callerKnown referenceKnown
    callerClock referenceClock (callerTime.trans referenceTime) referenceUpToDate slotOk
    referenceSlotOk lastOk finishOk
  have reserveAdv : stake (fun v => balanceAt source v.toNat)
      (Store.activeMembers source advParticipants) = 0 ∨
      100 * stake (fun v => balanceAt source v.toNat)
        {v ∈ Store.activeMembers source advParticipants | v ∉ UpHonest x windowFirst time} ≤
      config.CONFIRMATION_BYZANTINE_THRESHOLD.toNat *
        stake (fun v => balanceAt source v.toNat) (Store.activeMembers source advParticipants) := by
    rcases slotsOrdered with slotsOrdered | empty
    · have bound := reserve startSlot last advParticipants firstLe slotsOrdered lastLe advOk
      exact .inr (by omega)
    · left
      rw [empty]
      rfl
  -- The call is a tick of the caller, taken at the real time of its reading, within the window.
  --
  -- One clock is shared by all.
  have callTime : x.stamp n ≤ time :=
    (tick_at_real_time x hclock hacts callerClock callTick).2.trans (by exact_mod_cast callerTime)
  -- Each known equivocator is corrupted at the caller's step, so outside the window's honest set.
  have dishonest : ∀ v ∈ I, v ∉ UpHonest x windowFirst time := fun v member honest =>
    UpHonest.not_adv honest ordered callTime
      (equivocatingIndices_honest_direct x unforgeable noCut slots (fun v member => by
        rw [Store.getForkchoiceStore_equivocatingIndices anchored] at member
        simp at member) n callerKnown v (equivAre v member))
  -- The discount is at most the window's weight, as the root is not a future block.
  obtain ⟨current, currentOk, blocksLe, -⟩ := reached.forwardReachable.slots_le_current slots
    (UInt64.le_of_eq anchorSlot)
  rw [slotOk, Except.ok.injEq] at currentOk
  subst currentOk
  have discountLe := UInt64.le_iff_toNat_le.mp
    (Store.computeEmptySlotSupportDiscount_le blockOk parentOk firstOk lastOk maximumOk discountOk
      (blocksLe root block (Store.block_ok_iff.mp blockOk)))
  -- Without an honest supporter, the Byzantine supporters are paid by the adversary.
  --
  -- So the adversary pays for every supporter, against the margin.
  have supporter : ∃ v ∈ lu.st.state.supportersOf source ⟨root, .pending⟩,
      v ∈ UpHonest x windowFirst time := by
    by_contra none
    have noHonest : {v ∈ lu.st.state.supportersOf source ⟨root, .pending⟩ |
        v ∉ UpHonest x windowFirst time} = lu.st.state.supportersOf source ⟨root, .pending⟩ :=
      Finset.filter_true_of_mem fun v member honest => none ⟨v, member, honest⟩
    have byzantine := ForkChoice.byzantine_support_add_le (w := fun v => balanceAt source v.toNat)
      (J := UpHonest x windowFirst time) supIn equivIn apart dishonest
    rw [noHonest, ← supportEq] at byzantine
    have byzLe : stake (fun v => balanceAt source v.toNat)
        {v ∈ Store.activeMembers source advParticipants | v ∉ UpHonest x windowFirst time} ≤
        stake (fun v => balanceAt source v.toNat) (Store.activeMembers source advParticipants) :=
      stake_mono (Finset.filter_subset _ _)
    generalize config.CONFIRMATION_BYZANTINE_THRESHOLD.toNat *
      stake (fun v => balanceAt source v.toNat) (Store.activeMembers source advParticipants) = P
      at cover reserveAdv
    rcases reserveAdv with zero | reserveAdv <;> omega
  obtain ⟨v, member, honest⟩ := supporter
  -- The supporter's latest vote comes from a message the caller saw, before the call slot.
  obtain ⟨message, supported, latest, -, supportedOk, descends⟩ :=
    lu.st.state.exists_of_voteCountsFor (Store.voteCountsFor_of_mem_supportersOf member)
  obtain ⟨attestation, sent, seen, same, signed, origin⟩ :=
    exists_signed_origin_of_latestMessages_direct x anchored callerKnown latest
  obtain ⟨readSlot, readOk, past⟩ := origin.past
  rw [slotOk, Except.ok.injEq] at readOk
  subst readOk
  rw [Store.isAncestor_getSupportedNode supportedOk] at descends
  subst same
  exact ⟨v, n, UpHonest.not_adv honest ordered callTime, le_rfl, sent,
    view_subset_sentOf x callerKnown seen, attestation.data, signed, past, descends⟩

/-- A counted voter whose latest vote a receiver holds supports the root, or stores collide.

The receiver is read right after its tick, with one shared clock.

Its own clock reads at most the last time.

The voter is not corrupted at the tick, and signatures of honest validators are not forged. -/
theorem mem_supportersOf_of_latest_signed_direct
    (x : Framework.RealStsMulticastMultisetLog.Exec
      (honestNode config checks sources anchorState anchorBlock assignment genesisTimeMs anchor))
    (unforgeable : UnforgeableOnRun x)
    (anchored : getForkchoiceStore config anchorState anchorBlock = .ok anchor) {last : ℕ}
    {v w : ValidatorIndex} {k : ℕ} {lw : Framework.RealStsMulticastMultisetLog.Local _ _ _}
    (receiverKnown : (x.cfg (k + 1)).nodes w = some lw) {tw : ℕ}
    (receiverClock : (x.cfg (k + 1)).clock w = some tw)
    (honest : v ∉ (x.cfg k).adv)
    {message : LatestMessage fork} (latest : lw.st.state.latestMessages[v]? = some message)
    (counted : v ∉ lw.st.state.equivocatingIndices)
    (upToDate : UpToDate config checks sources tw lw.st.view lw.st.state) (bounded : tw ≤ last)
    {due : UInt64} (dueOk : getAttestationDueMs config fork = .ok due)
    (inSlot : due < config.SLOT_DURATION_MS) {ΔW since first : ℕ}
    (fresh : ∀ (attestation : Attestation preset fork) (signedIn : Message preset fork)
      (startTime : UInt64), message = LatestMessage.ofAttestation attestation →
      signedIn ∈ lw.st.view → (v, attestation.data) ∈ statements config checks anchorState
        anchorBlock signedIn →
      computeTimeAtSlotMs config genesisTimeMs attestation.data.slot = .ok startTime →
      first ≤ startTime.toNat)
    {root : Root}
    (safe : ∀ earlier, first ≤ earlier → earlier < tw → ∀ u n l t head,
      (x.cfg n).nodes u = some l → (x.cfg n).clock u = some t → t = earlier →
      (∀ m < n, x.lbl m = .tick u → (∀ j, m < j → j < n → x.lbl j ≠ .tick u) →
        ∀ lm, (x.cfg (m + 1)).nodes u = some lm → (x.cfg (m + 1)).clock u = some t →
        lm.st.state = l.st.state → lm.st.view ⊆ l.st.view →
        ReceiverCondition x 0 ΔW u since m t) →
      UpToDate config checks sources t l.st.view l.st.state →
      l.st.state.getHead config = .ok head → l.st.state.isAncestor head ⟨root, .pending⟩ = .ok true)
    {rootBlock : BeaconBlock preset fork} (known : lw.st.state.blocks[root]? = some rootBlock)
    (aboveAnchor : anchorBlock.slot ≤ rootBlock.slot) {state : BeaconState preset fork}
    (active : v ∈ ((unslashedActiveBalances state).map (·.1)).toFinset)
    (tick : x.lbl k = .tick w)
    (clocks : Framework.RealStsMulticastMultisetLog.ClockAtTime x.toObservedRun)
    (acts : Framework.RealStsMulticastMultisetLog.ActsWithinSkew 0 x.toObservedRun)
    -- The signer meets the receiver condition before its signings with a reading in the window.
    (signerCondition : ∀ n (l : Framework.RealStsMulticastMultisetLog.Local _ _ _) t data,
        (x.cfg n).nodes v = some l → (x.cfg n).clock v = some t →
        MaySign config checks sources anchorState anchorBlock assignment genesisTimeMs v t
          l.st.view l.st.state data →
        first ≤ t → t < tw →
        ∀ m < n, x.lbl m = .tick v → (∀ j, m < j → j < n → x.lbl j ≠ .tick v) →
          ∀ lm : Framework.RealStsMulticastMultisetLog.Local _ _ _,
            (x.cfg (m + 1)).nodes v = some lm → (x.cfg (m + 1)).clock v = some t →
            lm.st.state = l.st.state → lm.st.view ⊆ l.st.view →
            ReceiverCondition x 0 ΔW v since m t) :
    v ∈ lw.st.state.supportersOf state ⟨root, .pending⟩ ∨ HonestCollision x last := by
  rcases blocksAgree_or_collision_direct x last with agree | collision
  swap
  · exact .inr collision
  left
  -- The tick keeps the receiver's clock, and corrupts no one.
  have receiverClock₀ : (x.cfg k).clock w = some tw :=
    ((x.step_at k).clock_eq (by rw [tick]; intro _; simp) (by rw [tick]; simp)).symm.trans
      receiverClock
  have honestAfter : v ∉ (x.cfg (k + 1)).adv := by
    have kept : (x.cfg (k + 1)).adv = (x.cfg k).adv :=
      (x.step_at k).adv_eq (by rw [tick]; intro _; simp)
    rwa [kept]
  obtain ⟨attestation, m, seen, rfl, signed, origin⟩ :=
    exists_signed_origin_of_latestMessages_direct x anchored receiverKnown latest
  obtain ⟨n, earlier, lv, tv, signerKnown, signerClock, duty⟩ :=
    exists_maySign_of_signed_direct x unforgeable (view_subset_sentOf x receiverKnown seen) signed
      honestAfter
  have signerAt := signerCondition n lv tv _ signerKnown signerClock duty
  obtain ⟨committee, _, deadline, genesis, current, honestData, _⟩ := duty
  obtain ⟨startTime, due', startOk, dueOk', timeEq⟩ := deadline
  have dueEq := Except.ok.inj (dueOk'.symm.trans dueOk)
  subst due'
  obtain ⟨head, block, headState, headState', headOk, _, _, _, made⟩ := honestData
  have firstLe : first ≤ tv := by
    have bound := fresh attestation m startTime rfl seen signed startOk
    omega
  -- With one shared clock, the signer's reading is at most the real time of its step.
  --
  -- The receiver's tick is taken at its reading, later in the run.
  have le : tv ≤ tw := by
    have signerLe := clock_le_stamp x clocks signerClock
    have ordered := x.stamp_mono earlier.le
    have receiverLe := (tick_at_real_time x clocks acts receiverClock₀ tick).1.le
    exact_mod_cast signerLe.trans (ordered.trans receiverLe)
  have before : tv < tw := by
    apply lt_of_le_of_ne le
    intro sameTime
    have genesisEq := genesisTimeMs_eq_of_honest_direct x signerKnown genesis w (k + 1) lw
      receiverKnown
    have sameClock : lw.st.state.timeMs = lv.st.state.timeMs :=
      UInt64.toNat_inj.mp (upToDate.1.trans (sameTime.symm.trans current.1.symm))
    have slotOk : lw.st.state.getCurrentSlot config = .ok attestation.data.slot := by
      unfold Store.getCurrentSlot
      rw [genesisEq, sameClock]
      exact mapError_ok_iff.mpr (computeSlotAtTimeMs_inside startOk
        (current.1.trans timeEq) inSlot)
    obtain ⟨slot, slotOk', past⟩ := origin.past
    have eq := Except.ok.inj (slotOk'.symm.trans slotOk)
    subst slot
    exact UInt64.lt_irrefl _ past
  obtain ⟨_, _, _, dataRoot, _, _⟩ := getAttestationData_eq_ok_iff.mp made
  have supported := safe _ firstLe before v n lv tv head signerKnown signerClock rfl
    (signerAt firstLe before) current headOk
  obtain ⟨sourceBlock, sourceKnown⟩ : ∃ b, lv.st.state.blocks[root]? = some b := by
    unfold Store.isAncestor at supported
    simp only [bind_ok_iff] at supported
    obtain ⟨b, found, _⟩ := supported
    exact ⟨b, Store.block_ok_iff.mp found⟩
  have oneBlock := agree v w n (k + 1) lv lw tv tw signerKnown signerClock (le.trans bounded)
    receiverKnown receiverClock bounded
  have sameBlock := oneBlock root sourceBlock rootBlock sourceKnown known
  subst sourceBlock
  have reached := (reachable_direct x (fun _ => Store.Reachable.anchor anchored) (k + 1) w lw
    receiverKnown).1
  obtain ⟨tip, tipKnown, _⟩ := origin.voted
  have descends := Store.isAncestor_of_same_blocks reached oneBlock sourceKnown aboveAnchor
    ⟨tip, dataRoot ▸ tipKnown⟩ supported
  -- The voter's head is the voted block; from Gloas only its root counts toward a pending node.
  have votedDescends : lw.st.state.isAncestor
      ⟨attestation.data.beaconBlockRoot, .pending⟩ ⟨root, .pending⟩ = .ok true := by
    by_cases gloas : .glamsterdam ≤ fork
    · rw [Store.isAncestor_head_pending gloas] at descends
      simpa [dataRoot] using descends
    · have pending := Store.getHead_pending (Nat.lt_of_not_le gloas) headOk
      have headEq : head = ⟨attestation.data.beaconBlockRoot, .pending⟩ := by
        cases head
        simp_all
      rwa [headEq] at descends
  obtain ⟨supported, supportedOk⟩ := Store.getSupportedNode_exists
    (message := LatestMessage.ofAttestation attestation) tipKnown
  have check : lw.st.state.voteCountsFor ⟨root, .pending⟩ v = true := by
    apply Store.voteCountsFor_of_check _ latest (by simpa using counted)
    simp only [supportedOk, bind, Except.bind]
    rw [Store.isAncestor_getSupportedNode supportedOk]
    exact votedDescends
  simp only [List.mem_toFinset, List.mem_map] at active
  obtain ⟨entry, member, eq⟩ := active
  simp only [Store.supportersOf, List.mem_toFinset, List.mem_map, List.mem_filter]
  exact ⟨entry, ⟨member, eq ▸ check⟩, eq⟩

/-! ## Duties and unslashed voters of a call -/

/-- A counted voter outside the past committees has no duty before the call's slot.

The caller is read at a step where it is known, its clock at most the time.

The voter is not corrupted at the caller's step. -/
theorem duty_after_call_direct
    (x : Framework.RealStsMulticastMultisetLog.Exec
      (honestNode config checks sources anchorState anchorBlock assignment genesisTimeMs anchor))
    {time : ℕ}
    (anchored : getForkchoiceStore config anchorState anchorBlock = .ok anchor)
    (positive : 0 < preset.SLOTS_PER_EPOCH.toNat)
    (retained : preset.MIN_SEED_LOOKAHEAD.toNat + 2 < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    (windows : AssignmentWindowAgreement x time)
    {u : ValidatorIndex} {n : ℕ} {lu : Framework.RealStsMulticastMultisetLog.Local _ _ _}
    (callerKnown : (x.cfg n).nodes u = some lu) {tu : ℕ}
    (callerClock : (x.cfg n).clock u = some tu) (nBound : tu ≤ time)
    {head : ForkChoiceNode} (headOk : lu.st.state.getHead config = .ok head)
    {current first last : Slot} {participants : Std.TreeSet ValidatorIndex}
    (currentOk : lu.st.state.getCurrentSlot config = .ok current)
    (firstOk : computeStartSlotAtEpoch preset (computeEpochAtSlot preset current) = .ok first)
    (lastOk : subChecked current 1 = .ok last)
    (participantsOk : lu.st.state.getCommitteesBetweenSlots head.root first last =
      .ok participants)
    {v : ValidatorIndex} (honest : v ∉ (x.cfg n).adv) (unseen : v ∉ participants)
    {slot : Slot} {index : CommitteeIndex} (low : first ≤ slot)
    (duty : assignment.committee v slot = some index) :
    current ≤ slot := by
  have forward := (forwardReachable_direct x (fun _ => Store.ForwardReachable.anchor anchored) n u
    lu callerKnown).1
  have lastNat := (subChecked_ok_iff.mp lastOk).2
  have lastPos := (subChecked_ok_iff.mp lastOk).1
  simp only [UInt64.toNat_one] at lastNat lastPos
  have past : last < current := UInt64.lt_iff_toNat_lt.mpr (by omega)
  have epochFirst := computeEpochAtSlot_computeStartSlotAtEpoch
    (UInt64.lt_iff_toNat_lt.mpr positive) firstOk
  by_contra early
  have high : slot ≤ last := UInt64.le_iff_toNat_le.mpr (by
    have := UInt64.lt_iff_toNat_lt.mp (UInt64.not_le.mp early)
    omega)
  exact unseen ((windows u n lu tu callerKnown callerClock nBound head current first last
    participants headOk currentOk past (fun found foundOk => by
      have le := forward.headState_epoch_le currentOk foundOk
      rw [epochFirst]
      omega) participantsOk v honest).mpr ⟨slot, index, low, high, duty⟩)

/-- An honest active committee member is unslashed in the caller's checkpoint state.

The caller is read at a step where it is known, its clock at most the time.

The member is not corrupted at the caller's step. -/
private theorem honest_unslashedActive_of_checkpointState_direct
    (x : Framework.RealStsMulticastMultisetLog.Exec
      (honestNode config checks sources anchorState anchorBlock assignment genesisTimeMs anchor))
    {time : ℕ} (counted : HonestCountedStatesUnslashed x time)
    (anchored : getForkchoiceStore config anchorState anchorBlock = .ok anchor)
    {u : ValidatorIndex} {n : ℕ} {lu : Framework.RealStsMulticastMultisetLog.Local _ _ _}
    (callerKnown : (x.cfg n).nodes u = some lu) {tu : ℕ}
    (callerClock : (x.cfg n).clock u = some tu) (callerTime : tu ≤ time)
    {checkpoint : Checkpoint} {source : BeaconState preset fork}
    (sourceOk : lu.st.state.checkpointState checkpoint = .ok source)
    {participants : Std.TreeSet ValidatorIndex} {v : ValidatorIndex}
    (honest : v ∉ (x.cfg n).adv) (member : v ∈ Store.activeMembers source participants) :
    v ∈ ((unslashedActiveBalances source).map (·.1)).toFinset := by
  -- The checkpoint state comes by lookahead from a held block state, which counts.
  obtain ⟨base, _, stored, _, advanced⟩ :=
    checkpointStates_fixedChecks_direct x anchored callerKnown
      (Store.checkpointState_ok_iff.mp sourceOk)
  have unslashed := (notSlashed_lookahead advanced v).mpr
    (counted u n lu tu base callerKnown callerClock callerTime
      ⟨checkpoint.root, base, stored, .inl rfl⟩ v honest)
  obtain ⟨_, validator, found, active⟩ := Store.mem_activeMembers.mp member
  have flag : validator.slashed = false := by
    simpa [slashedFlagAt, found] using unslashed
  exact List.mem_toFinset.mpr (mem_unslashedActiveBalances_of_found found active flag)

end EthLib.Consensus.Models.Network.Direct
