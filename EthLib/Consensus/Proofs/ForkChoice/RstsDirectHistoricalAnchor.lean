module

public import EthLib.Consensus.Proofs.ForkChoice.RstsDirectSourceSurplus
public import EthLib.Consensus.Proofs.ForkChoice.RstsDirectReads
import all EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.SourceWindowMargin

/-!
# Proofs: head ancestry after a historical margin, on rsts runs

A caller confirms a block with a margin over its own window of committees.

A later receiver then has its own source surplus, and its head descends from the block.

Otherwise two honest stores collide, or direct-safety evidence holds from the anchor.

The caller and the receiver are read right after ticks of their own.
-/

@[expose] public section

namespace EthLib.Consensus.Models.Network.Direct

open Base Uint64 Models Serialization.Ssz

variable {preset : Preset} {fork : Fork}

variable {config : Config} {checks : SignatureChecks} {sources : BlockSources preset fork}
  {anchorState : BeaconState preset fork} {anchorBlock : BeaconBlock preset fork}
  {assignment : Assignment preset} {genesisTimeMs : UInt64} {anchor : Store preset fork}

/-! ## The members of an honest window came online by its start -/

/-- A member of an honest set came online with a reading at most the set's start. -/
private theorem comesOnline_of_upHonest_direct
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

/-- Each member of an honest set from `ΔW` before `lo` came online by any time from `lo` on. -/
private theorem membersOnline_of_upHonest_direct
    (x : Framework.RealStsMulticastMultisetLog.Exec
      (honestNode config checks sources anchorState anchorBlock assignment genesisTimeMs anchor))
    (hclock : Framework.RealStsMulticastMultisetLog.ClockAtTime x.toObservedRun)
    {lo ΔW time : ℕ} {begin : UInt64} (loBegin : lo ≤ begin.toNat) (ordered : lo - ΔW ≤ time) :
    ∀ v ∈ UpHonest x (lo - ΔW) time, ∃ o t, ComesOnlineAt x v o t ∧ t ≤ begin.toNat := by
  intro v mem
  obtain ⟨o, t, online, le⟩ := comesOnline_of_upHonest_direct x hclock mem ordered
  exact ⟨o, t, online, by omega⟩

/-! ## The receiver's source surplus, before Gloas -/

open Framework.RealStsMulticastMultisetLog Classical in
/-- A caller's margin for a block gives a receiver its own source surplus, before Gloas.

Its counts and the caller's reserve read the validators up and honest from the window to the time.

The caller and the receiver are read right after ticks, up where the counted votes are owed.

Else the receiver's justified block descends from the block, stores collide, or evidence holds. -/
theorem source_surplus_or_historical_evidence_direct
    {x : Exec (honestNode config checks sources anchorState anchorBlock assignment genesisTimeMs
      anchor)} {Δ ΔW ΔR : ℕ} (pos : 0 < Δ) (delivery : Delivery x 0 Δ ΔW)
    (hclock : ClockAtTime x.toObservedRun) (hacts : ActsWithinSkew 0 x.toObservedRun)
    (relays : RelaysWithin IsBlockOrEnvelope ΔR x) (unforgeable : UnforgeableOnRun x)
    (noCut : NoCrashDuring x.toObservedRun) (slots : 0 < config.SLOT_DURATION_MS)
    (positive : 0 < preset.SLOTS_PER_EPOCH.toNat)
    (minLookahead : 1 ≤ preset.MIN_SEED_LOOKAHEAD.toNat)
    (maxLookahead : 1 ≤ preset.MAX_SEED_LOOKAHEAD.toNat)
    (ring : preset.MIN_SEED_LOOKAHEAD.toNat + 3 < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    {time : ℕ} (admitted : BlocksAdmitted x 0 (ΔR + Δ) time)
    (half : 2 * config.CONFIRMATION_BYZANTINE_THRESHOLD.toNat ≤ 100)
    (votes : ValidatedDutyVotes x time) (fits : DelayFits fork config genesisTimeMs (ΔR + Δ))
    (prompt : Prompt x time) (windows : AssignmentWindowAgreement x time)
    (anchored : getForkchoiceStore config anchorState anchorBlock = .ok anchor)
    (sound : Invariant anchorState) (anchorSlot : anchorBlock.slot = anchorState.slot)
    (anchorBoundary : isStartSlotAtEpoch preset anchorBlock.slot = .ok true)
    {u : ValidatorIndex}
    -- The caller is read right after a tick of its own, after its restarts by the catch-up bound.
    {n : ℕ} (callerTick : x.lbl n = .tick u) (callerRestarts : RestartsBefore x 0 ΔW n u)
    {lu : Local _ _ _} (callerKnown : (x.cfg (n + 1)).nodes u = some lu) {tu : ℕ}
    (callerClock : (x.cfg (n + 1)).clock u = some tu)
    (callerUpToDate : UpToDate config checks sources tu lu.st.view lu.st.state)
    {head root : Root} {source : BeaconState preset fork}
    {slot first last beforeBlock : Slot} {block parent : BeaconBlock preset fork}
    {parentParticipants : Std.TreeSet ValidatorIndex} {boost maximum : Gwei}
    (headNode : ∃ node, lu.st.state.getHead config = .ok node ∧ node.root = head)
    (slotOk : lu.st.state.getCurrentSlot config = .ok slot) {begin : UInt64}
    (beginOk : computeTimeAtSlotMs config genesisTimeMs slot = .ok begin)
    (timeEq : tu = begin.toNat)
    (blockOk : lu.st.state.block root = .ok block)
    (parentOk : lu.st.state.block block.parentRoot = .ok parent)
    {checkpoint : Checkpoint}
    (sourceOk : lu.st.state.checkpointState checkpoint = .ok source)
    (boostOk : computeProposerScore config source = .ok boost)
    (firstOk : addChecked parent.slot 1 = .ok first) (lastOk : subChecked slot 1 = .ok last)
    (beforeOk : subChecked block.slot 1 = .ok beforeBlock)
    (maximumOk : lu.st.state.computeCommitteeWeightBetweenSlots head source first last =
      .ok maximum)
    (parentParticipantsOk : lu.st.state.getCommitteesBetweenSlots head first beforeBlock =
      .ok parentParticipants)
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
    (callerTime : tu ≤ time)
    (sourceReads : SourceWindowReadsAbove x block.parentRoot parent u (n + 1) time source)
    -- The windows start at the start of the slot after the parent's.
    {firstTime : UInt64}
    (firstTimeOk : computeTimeAtSlotMs config genesisTimeMs first = .ok firstTime)
    -- The honest set starts `ΔW` before a time `lo` at or before the windows' start.
    {lo : ℕ} (loFirst : lo ≤ firstTime.toNat) (room : ΔW ≤ lo)
    {receiverLast : Slot}
    -- The caller's window reserve and the receiver's exit bound read one reserve value.
    --
    -- The reserve reads the validators up and honest from the windows' start to the time.
    (reserve : SourceWindowReserve (J := UpHonest x (lo - ΔW) time) (config := config)
      lu.st.state head source first receiverLast) {horizon : Epoch}
    (bounded : HonestStoreEpochsBounded x horizon time)
    (roots : HeldBlockStateRootsNonzero x time)
    (unslashed : HonestCountedStatesUnslashed x time)
    (ceiling : CheckpointStakeCeiling x (2 * 10 ^ 17) time)
    (parameters : DirectSafety.Parameters preset) {g : ForkedBeaconState preset}
    (genesis : Genesis config checks g) (pre : Run config checks g ⟨fork, anchorState⟩)
    (heldEarly : HeldStatesBeforeUpgrade x time)
    (enough : HeldRunStakeFloor x pre horizon time)
    (terminal : HeldTerminalStakeFloor x horizon time)
    (rootCovers : HonestHeadsCover x 0 ΔW root tu time)
    (headDescends : lu.st.state.isAncestor ⟨head, .pending⟩ ⟨root, .pending⟩ = .ok true)
    {historical : Root} {callerEpoch historicalEpoch : Epoch} {epochStart : Slot}
    {epochStartTime : UInt64}
    (historicalBelow : lu.st.state.isAncestor ⟨block.parentRoot, .pending⟩
      ⟨historical, .pending⟩ = .ok true)
    (callerEpochOk : lu.st.state.getCurrentStoreEpoch config = .ok callerEpoch)
    (historicalEpochOk : lu.st.state.getBlockEpoch historical = .ok historicalEpoch)
    (near : callerEpoch.toNat ≤ historicalEpoch.toNat + 1)
    (epochStartOk : computeStartSlotAtEpoch preset callerEpoch = .ok epochStart)
    (epochStartTimeOk : computeTimeAtSlotMs config genesisTimeMs epochStart = .ok epochStartTime)
    (loEpoch : lo ≤ epochStartTime.toNat)
    (historyCovers : HonestHeadsCover x 0 ΔW historical epochStartTime.toNat tu)
    -- The caller came online by its epoch's start, and is up at each later slot start and before.
    {o t₀ : ℕ} (callerOnline : ComesOnlineAt x u o t₀) (callerStarted : t₀ ≤ epochStartTime.toNat)
    (callerUp : ∀ s (start : UInt64), computeTimeAtSlotMs config genesisTimeMs s = .ok start →
      epochStartTime.toNat < start.toNat → start.toNat ≤ tu →
      (∃ i, (x.cfg i).clock u = some start.toNat ∧ (x.cfg i).nodes u ≠ none ∧
        u ∉ (x.cfg i).crashed) ∧
      ∃ i t, (x.cfg i).clock u = some t ∧ t + 1 = start.toNat ∧ (x.cfg i).nodes u ≠ none ∧
        u ∉ (x.cfg i).crashed)
    -- It is restarted long enough before its ticks at slot starts, and just before them.
    (callerRestartsAt : RestartsFromSlots x 0 ΔW u tu)
    (callerRestartsBefore : ∀ slot (start : UInt64),
      computeTimeAtSlotMs config genesisTimeMs slot = .ok start → start.toNat ≤ tu →
      ∀ t, t + 1 = start.toNat → ∀ j, x.lbl j = .tick u → (x.cfg (j + 1)).clock u = some t →
      RestartsBefore x 0 ΔW j u)
    -- The receiver is read right after a tick of its own, after its restarts by the catch-up bound.
    {w : ValidatorIndex} {k : ℕ} (receiverTick : x.lbl k = .tick w)
    (receiverRestarts : RestartsBefore x 0 ΔW k w)
    {lw : Local _ _ _} (receiverKnown : (x.cfg (k + 1)).nodes w = some lw)
    (receiverClock : (x.cfg (k + 1)).clock w = some time)
    (upToDate : UpToDate config checks sources time lw.st.view lw.st.state)
    (known : lw.st.state.blocks[root]? = some block)
    (finality : ReceiverFinalityCovers x w (k + 1) root block)
    {receiverHead : ForkChoiceNode} {state : BeaconState preset fork}
    {current : Slot} {receiverEpoch : Epoch}
    {window participants : Std.TreeSet ValidatorIndex}
    (receiverHeadOk : lw.st.state.getHead config = .ok receiverHead)
    (receiverParent : lw.st.state.isAncestor receiverHead ⟨block.parentRoot, .pending⟩ = .ok true)
    (stateOk : lw.st.state.checkpointState lw.st.state.justifiedCheckpoint = .ok state)
    (currentOk : lw.st.state.getCurrentSlot config = .ok current)
    (receiverEpochOk : lw.st.state.getCurrentStoreEpoch config = .ok receiverEpoch)
    (receiverNear : receiverEpoch.toNat ≤ (computeEpochAtSlot preset parent.slot).toNat + 2)
    (receiverLastOk : subChecked current 1 = .ok receiverLast)
    (windowOk : lw.st.state.getCommitteesBetweenSlots receiverHead.root first receiverLast =
      .ok window)
    (participantsOk : lw.st.state.getCommitteesBetweenSlots receiverHead.root first beforeBlock =
      .ok participants)
    (exit : WindowExitBound (config := config) lw.st.state source receiverHead.root first
      receiverLast)
    -- The receiver came online by each deadline from the parent's slot on.
    --
    -- It is up at the start of each slot after one from the parent's slot on, and just before.
    {o' t₁ : ℕ} (receiverOnline : ComesOnlineAt x w o' t₁)
    (receiverStarted : ∀ s d, parent.slot ≤ s →
      IsAttestationDeadline fork config genesisTimeMs s d → t₁ ≤ d)
    (receiverUp : ∀ s next (start : UInt64), parent.slot ≤ s → s < current →
      addChecked s 1 = .ok next → computeTimeAtSlotMs config genesisTimeMs next = .ok start →
      (∃ i, (x.cfg i).clock w = some start.toNat ∧ (x.cfg i).nodes w ≠ none ∧
        w ∉ (x.cfg i).crashed) ∧
      ∃ i t, (x.cfg i).clock w = some t ∧ t + 1 = start.toNat ∧ (x.cfg i).nodes w ≠ none ∧
        w ∉ (x.cfg i).crashed)
    -- It is restarted long enough before its ticks at slot starts, and just before them.
    (receiverRestartsAt : RestartsFromSlots x 0 ΔW w time)
    (receiverRestartsBefore : ∀ slot (start : UInt64),
      computeTimeAtSlotMs config genesisTimeMs slot = .ok start → start.toNat ≤ time →
      ∀ t, t + 1 = start.toNat → ∀ j, x.lbl j = .tick w → (x.cfg (j + 1)).clock w = some t →
      RestartsBefore x 0 ΔW j w)
    -- Each counted validator is up where its clock reads each of its deadlines in the window.
    (dutiesUp : ∀ v ∈ UpHonest x (lo - ΔW) time, ∀ s committeeIndex, slot ≤ s →
      s ≤ receiverLast → assignment.committee v s = some committeeIndex →
      ∀ deadline, IsAttestationDeadline fork config genesisTimeMs s deadline →
        ∃ i, (x.cfg i).clock v = some deadline ∧ (x.cfg i).nodes v ≠ none ∧
          v ∉ (x.cfg i).crashed)
    (absent : AnchorParentAbsent x time)
    -- From Gloas, honest registries must stay within the limit through `time`.
    (preGloas : fork < .glamsterdam) :
    lw.st.state.isAncestor ⟨lw.st.state.justifiedCheckpoint.root, .pending⟩ ⟨root, .pending⟩ =
        .ok true ∨
      (∃ receiverMaximum sourceMaximum sourceScore,
        lw.st.state.computeCommitteeWeightBetweenSlots receiverHead.root state
          first receiverLast = .ok receiverMaximum ∧
        lw.st.state.computeCommitteeWeightBetweenSlots receiverHead.root source
          first receiverLast = .ok sourceMaximum ∧
        computeProposerScore config source = .ok sourceScore ∧
        sourceMaximum.toNat + sourceScore.toNat + shift <
          2 * Models.stake (fun v =>
            if v ∈ ((unslashedActiveBalances source).map (·.1)).toFinset
            then balanceAt source v.toNat else 0)
            {v ∈ lw.st.state.supportersOf source ⟨root, .pending⟩ |
              v ∈ UpHonest x (lo - ΔW) time} +
          Models.stake (fun v =>
            if v ∈ ((unslashedActiveBalances source).map (·.1)).toFinset
            then balanceAt source v.toNat else 0)
            {v ∈ lw.st.state.parentVotersOf source participants block parent |
              v ∈ UpHonest x (lo - ΔW) time}) ∨
      HonestCollision x time ∨ HistoricalDirectSafetyEvidence x pre time := by
  -- The window is ordered: `lo - ΔW ≤ lo ≤ firstTime ≤ begin = tu ≤ time`.
  have callerAbsent := absent u (n + 1) lu tu callerKnown callerClock callerTime
  have forward := (forwardReachableWith_direct x
    (fun _ => Store.ForwardReachableWith.anchor anchored) (n + 1) u lu callerKnown).1
  have nonempty := first_le_last_of_margin (UInt64.le_of_eq anchorSlot) forward callerAbsent slotOk
    blockOk parentOk firstOk lastOk supportOk discountOk margin
  have nonemptyNat := UInt64.le_iff_toNat_le.mp nonempty
  have previous := (subChecked_ok_iff.mp lastOk).2
  obtain ⟨firstTime', firstTimeOk', -, firstTimeLe⟩ := exists_timeAtSlotMs_of_le
    (slot := first) (UInt64.le_iff_toNat_le.mpr (by omega)) beginOk
  rw [firstTimeOk, Except.ok.injEq] at firstTimeOk'
  subst firstTime'
  have firstTimeLeNat := UInt64.le_iff_toNat_le.mp firstTimeLe
  have ordered : lo - ΔW ≤ time := by omega
  -- Each validator up and honest in the window came online by the caller's slot start.
  have membersOnline := membersOnline_of_upHonest_direct x hclock (lo := lo) (ΔW := ΔW)
    (begin := begin) (by omega) ordered
  exact source_surplus_or_historical_evidence_with_direct pos delivery hclock hacts relays
    unforgeable noCut slots positive minLookahead maxLookahead ring admitted half votes fits prompt
    windows anchored sound anchorSlot anchorBoundary callerTick callerRestarts callerKnown
    callerClock callerUpToDate headNode slotOk beginOk timeEq blockOk parentOk sourceOk boostOk
    firstOk lastOk beforeOk maximumOk parentParticipantsOk registry aligned increment supportOk
    discountOk adversaryOk margin callerTime sourceReads firstTimeOk loFirst room reserve bounded
    roots unslashed ceiling parameters genesis pre heldEarly enough terminal rootCovers headDescends
    historicalBelow callerEpochOk historicalEpochOk near epochStartOk epochStartTimeOk loEpoch
    historyCovers callerOnline callerStarted callerUp callerRestartsAt callerRestartsBefore
    receiverTick receiverRestarts receiverKnown receiverClock upToDate known finality receiverHeadOk
    receiverParent stateOk currentOk receiverEpochOk receiverNear receiverLastOk windowOk
    participantsOk exit receiverOnline receiverStarted receiverUp receiverRestartsAt
    receiverRestartsBefore membersOnline dutiesUp absent
    (fun gloas => absurd gloas (Nat.not_le_of_lt preGloas))

/-! ## The receiver's head after a historical margin -/

open Framework.RealStsMulticastMultisetLog Classical in
/-- A historical margin gives the receiver's head ancestry of the block, at any one reserve value.

The caller's window reserve and the receiver's exit bound read one reserve value.

Its counts read the validators up and honest from the window to the time.

Else honest stores collide, or direct-safety evidence holds. -/
theorem isAncestor_getHead_of_historical_anchor_with_direct
    {x : Exec (honestNode config checks sources anchorState anchorBlock assignment genesisTimeMs
      anchor)} {Δ ΔW ΔR : ℕ} (pos : 0 < Δ) (delivery : Delivery x 0 Δ ΔW)
    (hclock : ClockAtTime x.toObservedRun) (hacts : ActsWithinSkew 0 x.toObservedRun)
    (relays : RelaysWithin IsBlockOrEnvelope ΔR x) (unforgeable : UnforgeableOnRun x)
    (noCut : NoCrashDuring x.toObservedRun) (slots : 0 < config.SLOT_DURATION_MS)
    (positive : 0 < preset.SLOTS_PER_EPOCH.toNat)
    (minLookahead : 1 ≤ preset.MIN_SEED_LOOKAHEAD.toNat)
    (maxLookahead : 1 ≤ preset.MAX_SEED_LOOKAHEAD.toNat)
    (ring : preset.MIN_SEED_LOOKAHEAD.toNat + 3 < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    {time : ℕ} (admitted : BlocksAdmitted x 0 (ΔR + Δ) time)
    (half : 2 * config.CONFIRMATION_BYZANTINE_THRESHOLD.toNat ≤ 100)
    (votes : ValidatedDutyVotes x time) (fits : DelayFits fork config genesisTimeMs (ΔR + Δ))
    (prompt : Prompt x time) (windows : AssignmentWindowAgreement x time)
    (anchored : getForkchoiceStore config anchorState anchorBlock = .ok anchor)
    (sound : Invariant anchorState) (anchorSlot : anchorBlock.slot = anchorState.slot)
    (anchorBoundary : isStartSlotAtEpoch preset anchorBlock.slot = .ok true)
    {u : ValidatorIndex}
    -- The caller is read right after a tick of its own, after its restarts by the catch-up bound.
    {n : ℕ} (callerTick : x.lbl n = .tick u) (callerRestarts : RestartsBefore x 0 ΔW n u)
    {lu : Local _ _ _} (callerKnown : (x.cfg (n + 1)).nodes u = some lu) {tu : ℕ}
    (callerClock : (x.cfg (n + 1)).clock u = some tu)
    (callerUpToDate : UpToDate config checks sources tu lu.st.view lu.st.state)
    {head root : Root} {source : BeaconState preset fork}
    {slot first last beforeBlock : Slot} {block parent : BeaconBlock preset fork}
    {parentParticipants : Std.TreeSet ValidatorIndex} {boost maximum : Gwei}
    (headNode : ∃ node, lu.st.state.getHead config = .ok node ∧ node.root = head)
    (slotOk : lu.st.state.getCurrentSlot config = .ok slot) {begin : UInt64}
    (beginOk : computeTimeAtSlotMs config genesisTimeMs slot = .ok begin)
    (timeEq : tu = begin.toNat)
    (blockOk : lu.st.state.block root = .ok block)
    (parentOk : lu.st.state.block block.parentRoot = .ok parent)
    {checkpoint : Checkpoint}
    (sourceOk : lu.st.state.checkpointState checkpoint = .ok source)
    (boostOk : computeProposerScore config source = .ok boost)
    (firstOk : addChecked parent.slot 1 = .ok first) (lastOk : subChecked slot 1 = .ok last)
    (beforeOk : subChecked block.slot 1 = .ok beforeBlock)
    (maximumOk : lu.st.state.computeCommitteeWeightBetweenSlots head source first last =
      .ok maximum)
    (parentParticipantsOk : lu.st.state.getCommitteesBetweenSlots head first beforeBlock =
      .ok parentParticipants)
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
    (callerTime : tu ≤ time)
    (sourceReads : SourceWindowReadsAbove x block.parentRoot parent u (n + 1) time source)
    -- The windows start at the start of the slot after the parent's.
    {firstTime : UInt64}
    (firstTimeOk : computeTimeAtSlotMs config genesisTimeMs first = .ok firstTime)
    -- The honest set starts `ΔW` before a time `lo` at or before the windows' start.
    {lo : ℕ} (loFirst : lo ≤ firstTime.toNat) (room : ΔW ≤ lo)
    {receiverLast : Slot} {exitAllowance : ℕ}
    -- The caller's window reserve and the receiver's exit bound read one reserve value.
    --
    -- The reserve reads the validators up and honest from the windows' start to the time.
    (reserve : SourceWindowReserveWith (J := UpHonest x (lo - ΔW) time) (config := config)
      lu.st.state head source first receiverLast exitAllowance) {horizon : Epoch}
    (bounded : HonestStoreEpochsBounded x horizon time)
    (roots : HeldBlockStateRootsNonzero x time)
    (unslashed : HonestCountedStatesUnslashed x time)
    (ceiling : CheckpointStakeCeiling x (2 * 10 ^ 17) time)
    (parameters : DirectSafety.Parameters preset) {g : ForkedBeaconState preset}
    (genesis : Genesis config checks g) (pre : Run config checks g ⟨fork, anchorState⟩)
    (heldEarly : HeldStatesBeforeUpgrade x time)
    (enough : HeldRunStakeFloor x pre horizon time)
    (terminal : HeldTerminalStakeFloor x horizon time)
    (rootCovers : HonestHeadsCover x 0 ΔW root tu time)
    (headDescends : lu.st.state.isAncestor ⟨head, .pending⟩ ⟨root, .pending⟩ = .ok true)
    {historical : Root} {callerEpoch historicalEpoch : Epoch} {epochStart : Slot}
    {epochStartTime : UInt64}
    (historicalBelow : lu.st.state.isAncestor ⟨block.parentRoot, .pending⟩
      ⟨historical, .pending⟩ = .ok true)
    (callerEpochOk : lu.st.state.getCurrentStoreEpoch config = .ok callerEpoch)
    (historicalEpochOk : lu.st.state.getBlockEpoch historical = .ok historicalEpoch)
    (near : callerEpoch.toNat ≤ historicalEpoch.toNat + 1)
    (epochStartOk : computeStartSlotAtEpoch preset callerEpoch = .ok epochStart)
    (epochStartTimeOk : computeTimeAtSlotMs config genesisTimeMs epochStart = .ok epochStartTime)
    (loEpoch : lo ≤ epochStartTime.toNat)
    (historyCovers : HonestHeadsCover x 0 ΔW historical epochStartTime.toNat tu)
    -- The caller came online by its epoch's start, and is up at each later slot start and before.
    {o t₀ : ℕ} (callerOnline : ComesOnlineAt x u o t₀) (callerStarted : t₀ ≤ epochStartTime.toNat)
    (callerUp : ∀ s (start : UInt64), computeTimeAtSlotMs config genesisTimeMs s = .ok start →
      epochStartTime.toNat < start.toNat → start.toNat ≤ tu →
      (∃ i, (x.cfg i).clock u = some start.toNat ∧ (x.cfg i).nodes u ≠ none ∧
        u ∉ (x.cfg i).crashed) ∧
      ∃ i t, (x.cfg i).clock u = some t ∧ t + 1 = start.toNat ∧ (x.cfg i).nodes u ≠ none ∧
        u ∉ (x.cfg i).crashed)
    -- It is restarted long enough before its ticks at slot starts, and just before them.
    (callerRestartsAt : RestartsFromSlots x 0 ΔW u tu)
    (callerRestartsBefore : ∀ slot (start : UInt64),
      computeTimeAtSlotMs config genesisTimeMs slot = .ok start → start.toNat ≤ tu →
      ∀ t, t + 1 = start.toNat → ∀ j, x.lbl j = .tick u → (x.cfg (j + 1)).clock u = some t →
      RestartsBefore x 0 ΔW j u)
    -- The receiver is read right after a tick of its own, after its restarts by the catch-up bound.
    {w : ValidatorIndex} {k : ℕ} (receiverTick : x.lbl k = .tick w)
    (receiverRestarts : RestartsBefore x 0 ΔW k w)
    {lw : Local _ _ _} (receiverKnown : (x.cfg (k + 1)).nodes w = some lw)
    (receiverClock : (x.cfg (k + 1)).clock w = some time)
    (upToDate : UpToDate config checks sources time lw.st.view lw.st.state)
    (known : lw.st.state.blocks[root]? = some block)
    (finality : ReceiverFinalityCovers x w (k + 1) root block)
    {receiverHead : ForkChoiceNode} {state : BeaconState preset fork}
    {current : Slot} {receiverEpoch : Epoch}
    {window participants : Std.TreeSet ValidatorIndex}
    (receiverHeadOk : lw.st.state.getHead config = .ok receiverHead)
    (receiverParent : lw.st.state.isAncestor receiverHead ⟨block.parentRoot, .pending⟩ = .ok true)
    (stateOk : lw.st.state.checkpointState lw.st.state.justifiedCheckpoint = .ok state)
    (currentOk : lw.st.state.getCurrentSlot config = .ok current)
    (receiverEpochOk : lw.st.state.getCurrentStoreEpoch config = .ok receiverEpoch)
    (receiverNear : receiverEpoch.toNat ≤ (computeEpochAtSlot preset parent.slot).toNat + 2)
    (receiverLastOk : subChecked current 1 = .ok receiverLast)
    (windowOk : lw.st.state.getCommitteesBetweenSlots receiverHead.root first receiverLast =
      .ok window)
    (participantsOk : lw.st.state.getCommitteesBetweenSlots receiverHead.root first beforeBlock =
      .ok participants)
    (exit : WindowExitBoundWith lw.st.state source receiverHead.root first receiverLast
      exitAllowance)
    -- The receiver came online by each deadline from the parent's slot on.
    --
    -- It is up at the start of each slot after one from the parent's slot on, and just before.
    {o' t₁ : ℕ} (receiverOnline : ComesOnlineAt x w o' t₁)
    (receiverStarted : ∀ s d, parent.slot ≤ s →
      IsAttestationDeadline fork config genesisTimeMs s d → t₁ ≤ d)
    (receiverUp : ∀ s next (start : UInt64), parent.slot ≤ s → s < current →
      addChecked s 1 = .ok next → computeTimeAtSlotMs config genesisTimeMs next = .ok start →
      (∃ i, (x.cfg i).clock w = some start.toNat ∧ (x.cfg i).nodes w ≠ none ∧
        w ∉ (x.cfg i).crashed) ∧
      ∃ i t, (x.cfg i).clock w = some t ∧ t + 1 = start.toNat ∧ (x.cfg i).nodes w ≠ none ∧
        w ∉ (x.cfg i).crashed)
    -- It is restarted long enough before its ticks at slot starts, and just before them.
    (receiverRestartsAt : RestartsFromSlots x 0 ΔW w time)
    (receiverRestartsBefore : ∀ slot (start : UInt64),
      computeTimeAtSlotMs config genesisTimeMs slot = .ok start → start.toNat ≤ time →
      ∀ t, t + 1 = start.toNat → ∀ j, x.lbl j = .tick w → (x.cfg (j + 1)).clock w = some t →
      RestartsBefore x 0 ΔW j w)
    -- Each counted validator is up where its clock reads each of its deadlines in the window.
    (dutiesUp : ∀ v ∈ UpHonest x (lo - ΔW) time, ∀ s committeeIndex, slot ≤ s →
      s ≤ receiverLast → assignment.committee v s = some committeeIndex →
      ∀ deadline, IsAttestationDeadline fork config genesisTimeMs s deadline →
        ∃ i, (x.cfg i).clock v = some deadline ∧ (x.cfg i).nodes v ≠ none ∧
          v ∉ (x.cfg i).crashed)
    (absent : AnchorParentAbsent x time)
    -- From Gloas, honest registries must stay within the limit through `time`.
    (registries : .glamsterdam ≤ fork → HonestRegistriesWithinLimit x time)
    (membership : VotersInHeadWindow x block.parentRoot tu time)
    (drift : WindowMarginDriftNear x block.parentRoot parent u (n + 1) (lo - ΔW) time time
      checkpoint source shift)
    {bound : Epoch}
    (reads : NearJustifiedReadsSource x block.parentRoot parent u (n + 1) time checkpoint bound)
    {score : Gwei} (scoreOk : computeProposerScore config state = .ok score)
    {nodes : List ForkChoiceNode} (tree : lw.st.state.getFilteredNodeTree config = .ok nodes)
    (route : lw.st.state.isAncestor
        ⟨lw.st.state.justifiedCheckpoint.root, .pending⟩ ⟨root, .pending⟩ = .ok true ∨
      ((⟨root, .pending⟩ : ForkChoiceNode) ∈ nodes ∧
        lw.st.state.justifiedCheckpoint.epoch ≤ bound)) :
    (lw.st.state.isAncestor receiverHead ⟨root, .pending⟩ = .ok true ∨ HonestCollision x time) ∨
      HistoricalDirectSafetyEvidence x pre time := by
  -- The window is ordered: `lo - ΔW ≤ lo ≤ firstTime ≤ begin = tu ≤ time`.
  have callerAbsent := absent u (n + 1) lu tu callerKnown callerClock callerTime
  have forward := (forwardReachableWith_direct x
    (fun _ => Store.ForwardReachableWith.anchor anchored) (n + 1) u lu callerKnown).1
  have nonempty := first_le_last_of_margin (UInt64.le_of_eq anchorSlot) forward callerAbsent slotOk
    blockOk parentOk firstOk lastOk supportOk discountOk margin
  have nonemptyNat := UInt64.le_iff_toNat_le.mp nonempty
  have previous := (subChecked_ok_iff.mp lastOk).2
  obtain ⟨firstTime', firstTimeOk', -, firstTimeLe⟩ := exists_timeAtSlotMs_of_le
    (slot := first) (UInt64.le_iff_toNat_le.mpr (by omega)) beginOk
  rw [firstTimeOk, Except.ok.injEq] at firstTimeOk'
  subst firstTime'
  have firstTimeLeNat := UInt64.le_iff_toNat_le.mp firstTimeLe
  have ordered : lo - ΔW ≤ time := by omega
  -- Each validator up and honest in the window came online by the caller's slot start.
  have membersOnline := membersOnline_of_upHonest_direct x hclock (lo := lo) (ΔW := ΔW)
    (begin := begin) (by omega) ordered
  have sourceResult := source_surplus_or_historical_evidence_with_direct pos delivery hclock hacts
    relays unforgeable noCut slots positive minLookahead maxLookahead ring admitted half votes fits
    prompt windows anchored sound anchorSlot anchorBoundary callerTick callerRestarts callerKnown
    callerClock callerUpToDate headNode slotOk beginOk timeEq blockOk parentOk sourceOk boostOk
    firstOk lastOk beforeOk maximumOk parentParticipantsOk registry aligned increment supportOk
    discountOk adversaryOk margin callerTime sourceReads firstTimeOk loFirst room reserve bounded
    roots unslashed ceiling parameters genesis pre heldEarly enough terminal rootCovers headDescends
    historicalBelow callerEpochOk historicalEpochOk near epochStartOk epochStartTimeOk loEpoch
    historyCovers callerOnline callerStarted callerUp callerRestartsAt callerRestartsBefore
    receiverTick receiverRestarts receiverKnown receiverClock upToDate known finality receiverHeadOk
    receiverParent stateOk currentOk receiverEpochOk receiverNear receiverLastOk windowOk
    participantsOk exit receiverOnline receiverStarted receiverUp receiverRestartsAt
    receiverRestartsBefore membersOnline dutiesUp absent registries
  have applyHead (headRoute) := ancestor_head_of_window_margin_direct x anchored hclock hacts
    (call := n + 1) (n := k) (windowFirst := lo - ΔW)
    callerKnown callerClock callerTime membership receiverTick receiverKnown receiverClock le_rfl
    (UInt64.le_of_eq anchorSlot) absent receiverHeadOk stateOk tree known callerTime drift ordered
    reads upToDate (Store.block_ok_iff.mp parentOk) currentOk receiverEpochOk receiverNear firstOk
    receiverLastOk windowOk participantsOk beforeOk headRoute scoreOk
    (fun gloas w k l t hk hc ht => (registries gloas w k l t hk hc ht).2)
  rcases sourceResult with justified | surplus | collision | evidence
  · exact .inl (applyHead (.inl justified))
  · rcases route with justified | ⟨viable, boundLe⟩
    · exact .inl (applyHead (.inl justified))
    · exact .inl (applyHead (.inr ⟨viable, receiverParent, boundLe, surplus⟩))
  · exact .inl (.inr collision)
  · exact .inr evidence

open Framework.RealStsMulticastMultisetLog Classical in
/-- A historical margin before Gloas gives head ancestry, a collision of honest stores or evidence.

Its counts read the validators up and honest from the window to the time.

The proof needs only a ceiling below `2^64` Gwei, so that the checked total cannot overflow. -/
theorem isAncestor_getHead_of_historical_anchor_direct
    {x : Exec (honestNode config checks sources anchorState anchorBlock assignment genesisTimeMs
      anchor)} {Δ ΔW ΔR : ℕ} (pos : 0 < Δ) (delivery : Delivery x 0 Δ ΔW)
    (hclock : ClockAtTime x.toObservedRun) (hacts : ActsWithinSkew 0 x.toObservedRun)
    (relays : RelaysWithin IsBlockOrEnvelope ΔR x) (unforgeable : UnforgeableOnRun x)
    (noCut : NoCrashDuring x.toObservedRun) (slots : 0 < config.SLOT_DURATION_MS)
    (positive : 0 < preset.SLOTS_PER_EPOCH.toNat)
    (minLookahead : 1 ≤ preset.MIN_SEED_LOOKAHEAD.toNat)
    (maxLookahead : 1 ≤ preset.MAX_SEED_LOOKAHEAD.toNat)
    (ring : preset.MIN_SEED_LOOKAHEAD.toNat + 3 < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    {time : ℕ} (admitted : BlocksAdmitted x 0 (ΔR + Δ) time)
    (half : 2 * config.CONFIRMATION_BYZANTINE_THRESHOLD.toNat ≤ 100)
    (votes : ValidatedDutyVotes x time) (fits : DelayFits fork config genesisTimeMs (ΔR + Δ))
    (prompt : Prompt x time) (windows : AssignmentWindowAgreement x time)
    (anchored : getForkchoiceStore config anchorState anchorBlock = .ok anchor)
    (sound : Invariant anchorState) (anchorSlot : anchorBlock.slot = anchorState.slot)
    (anchorBoundary : isStartSlotAtEpoch preset anchorBlock.slot = .ok true)
    {u : ValidatorIndex}
    -- The caller is read right after a tick of its own, after its restarts by the catch-up bound.
    {n : ℕ} (callerTick : x.lbl n = .tick u) (callerRestarts : RestartsBefore x 0 ΔW n u)
    {lu : Local _ _ _} (callerKnown : (x.cfg (n + 1)).nodes u = some lu) {tu : ℕ}
    (callerClock : (x.cfg (n + 1)).clock u = some tu)
    (callerUpToDate : UpToDate config checks sources tu lu.st.view lu.st.state)
    {head root : Root} {source : BeaconState preset fork}
    {slot first last beforeBlock : Slot} {block parent : BeaconBlock preset fork}
    {parentParticipants : Std.TreeSet ValidatorIndex} {boost maximum : Gwei}
    (headNode : ∃ node, lu.st.state.getHead config = .ok node ∧ node.root = head)
    (slotOk : lu.st.state.getCurrentSlot config = .ok slot) {begin : UInt64}
    (beginOk : computeTimeAtSlotMs config genesisTimeMs slot = .ok begin)
    (timeEq : tu = begin.toNat)
    (blockOk : lu.st.state.block root = .ok block)
    (parentOk : lu.st.state.block block.parentRoot = .ok parent)
    {checkpoint : Checkpoint}
    (sourceOk : lu.st.state.checkpointState checkpoint = .ok source)
    (boostOk : computeProposerScore config source = .ok boost)
    (firstOk : addChecked parent.slot 1 = .ok first) (lastOk : subChecked slot 1 = .ok last)
    (beforeOk : subChecked block.slot 1 = .ok beforeBlock)
    (maximumOk : lu.st.state.computeCommitteeWeightBetweenSlots head source first last =
      .ok maximum)
    (parentParticipantsOk : lu.st.state.getCommitteesBetweenSlots head first beforeBlock =
      .ok parentParticipants)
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
    (callerTime : tu ≤ time)
    (sourceReads : SourceWindowReadsAbove x block.parentRoot parent u (n + 1) time source)
    -- The windows start at the start of the slot after the parent's.
    {firstTime : UInt64}
    (firstTimeOk : computeTimeAtSlotMs config genesisTimeMs first = .ok firstTime)
    -- The honest set starts `ΔW` before a time `lo` at or before the windows' start.
    {lo : ℕ} (loFirst : lo ≤ firstTime.toNat) (room : ΔW ≤ lo)
    {receiverLast : Slot}
    -- The caller's window reserve and the receiver's exit bound read one reserve value.
    --
    -- The reserve reads the validators up and honest from the windows' start to the time.
    (reserve : SourceWindowReserve (J := UpHonest x (lo - ΔW) time) (config := config)
      lu.st.state head source first receiverLast) {horizon : Epoch}
    (bounded : HonestStoreEpochsBounded x horizon time)
    (roots : HeldBlockStateRootsNonzero x time)
    (unslashed : HonestCountedStatesUnslashed x time)
    (ceiling : CheckpointStakeCeiling x (2 * 10 ^ 17) time)
    (parameters : DirectSafety.Parameters preset) {g : ForkedBeaconState preset}
    (genesis : Genesis config checks g) (pre : Run config checks g ⟨fork, anchorState⟩)
    (heldEarly : HeldStatesBeforeUpgrade x time)
    (enough : HeldRunStakeFloor x pre horizon time)
    (terminal : HeldTerminalStakeFloor x horizon time)
    (rootCovers : HonestHeadsCover x 0 ΔW root tu time)
    (headDescends : lu.st.state.isAncestor ⟨head, .pending⟩ ⟨root, .pending⟩ = .ok true)
    {historical : Root} {callerEpoch historicalEpoch : Epoch} {epochStart : Slot}
    {epochStartTime : UInt64}
    (historicalBelow : lu.st.state.isAncestor ⟨block.parentRoot, .pending⟩
      ⟨historical, .pending⟩ = .ok true)
    (callerEpochOk : lu.st.state.getCurrentStoreEpoch config = .ok callerEpoch)
    (historicalEpochOk : lu.st.state.getBlockEpoch historical = .ok historicalEpoch)
    (near : callerEpoch.toNat ≤ historicalEpoch.toNat + 1)
    (epochStartOk : computeStartSlotAtEpoch preset callerEpoch = .ok epochStart)
    (epochStartTimeOk : computeTimeAtSlotMs config genesisTimeMs epochStart = .ok epochStartTime)
    (loEpoch : lo ≤ epochStartTime.toNat)
    (historyCovers : HonestHeadsCover x 0 ΔW historical epochStartTime.toNat tu)
    -- The caller came online by its epoch's start, and is up at each later slot start and before.
    {o t₀ : ℕ} (callerOnline : ComesOnlineAt x u o t₀) (callerStarted : t₀ ≤ epochStartTime.toNat)
    (callerUp : ∀ s (start : UInt64), computeTimeAtSlotMs config genesisTimeMs s = .ok start →
      epochStartTime.toNat < start.toNat → start.toNat ≤ tu →
      (∃ i, (x.cfg i).clock u = some start.toNat ∧ (x.cfg i).nodes u ≠ none ∧
        u ∉ (x.cfg i).crashed) ∧
      ∃ i t, (x.cfg i).clock u = some t ∧ t + 1 = start.toNat ∧ (x.cfg i).nodes u ≠ none ∧
        u ∉ (x.cfg i).crashed)
    -- It is restarted long enough before its ticks at slot starts, and just before them.
    (callerRestartsAt : RestartsFromSlots x 0 ΔW u tu)
    (callerRestartsBefore : ∀ slot (start : UInt64),
      computeTimeAtSlotMs config genesisTimeMs slot = .ok start → start.toNat ≤ tu →
      ∀ t, t + 1 = start.toNat → ∀ j, x.lbl j = .tick u → (x.cfg (j + 1)).clock u = some t →
      RestartsBefore x 0 ΔW j u)
    -- The receiver is read right after a tick of its own, after its restarts by the catch-up bound.
    {w : ValidatorIndex} {k : ℕ} (receiverTick : x.lbl k = .tick w)
    (receiverRestarts : RestartsBefore x 0 ΔW k w)
    {lw : Local _ _ _} (receiverKnown : (x.cfg (k + 1)).nodes w = some lw)
    (receiverClock : (x.cfg (k + 1)).clock w = some time)
    (upToDate : UpToDate config checks sources time lw.st.view lw.st.state)
    (known : lw.st.state.blocks[root]? = some block)
    (finality : ReceiverFinalityCovers x w (k + 1) root block)
    {receiverHead : ForkChoiceNode} {state : BeaconState preset fork}
    {current : Slot} {receiverEpoch : Epoch}
    {window participants : Std.TreeSet ValidatorIndex}
    (receiverHeadOk : lw.st.state.getHead config = .ok receiverHead)
    (receiverParent : lw.st.state.isAncestor receiverHead ⟨block.parentRoot, .pending⟩ = .ok true)
    (stateOk : lw.st.state.checkpointState lw.st.state.justifiedCheckpoint = .ok state)
    (currentOk : lw.st.state.getCurrentSlot config = .ok current)
    (receiverEpochOk : lw.st.state.getCurrentStoreEpoch config = .ok receiverEpoch)
    (receiverNear : receiverEpoch.toNat ≤ (computeEpochAtSlot preset parent.slot).toNat + 2)
    (receiverLastOk : subChecked current 1 = .ok receiverLast)
    (windowOk : lw.st.state.getCommitteesBetweenSlots receiverHead.root first receiverLast =
      .ok window)
    (participantsOk : lw.st.state.getCommitteesBetweenSlots receiverHead.root first beforeBlock =
      .ok participants)
    (exit : WindowExitBound (config := config) lw.st.state source receiverHead.root first
      receiverLast)
    -- The receiver came online by each deadline from the parent's slot on.
    --
    -- It is up at the start of each slot after one from the parent's slot on, and just before.
    {o' t₁ : ℕ} (receiverOnline : ComesOnlineAt x w o' t₁)
    (receiverStarted : ∀ s d, parent.slot ≤ s →
      IsAttestationDeadline fork config genesisTimeMs s d → t₁ ≤ d)
    (receiverUp : ∀ s next (start : UInt64), parent.slot ≤ s → s < current →
      addChecked s 1 = .ok next → computeTimeAtSlotMs config genesisTimeMs next = .ok start →
      (∃ i, (x.cfg i).clock w = some start.toNat ∧ (x.cfg i).nodes w ≠ none ∧
        w ∉ (x.cfg i).crashed) ∧
      ∃ i t, (x.cfg i).clock w = some t ∧ t + 1 = start.toNat ∧ (x.cfg i).nodes w ≠ none ∧
        w ∉ (x.cfg i).crashed)
    -- It is restarted long enough before its ticks at slot starts, and just before them.
    (receiverRestartsAt : RestartsFromSlots x 0 ΔW w time)
    (receiverRestartsBefore : ∀ slot (start : UInt64),
      computeTimeAtSlotMs config genesisTimeMs slot = .ok start → start.toNat ≤ time →
      ∀ t, t + 1 = start.toNat → ∀ j, x.lbl j = .tick w → (x.cfg (j + 1)).clock w = some t →
      RestartsBefore x 0 ΔW j w)
    -- Each counted validator is up where its clock reads each of its deadlines in the window.
    (dutiesUp : ∀ v ∈ UpHonest x (lo - ΔW) time, ∀ s committeeIndex, slot ≤ s →
      s ≤ receiverLast → assignment.committee v s = some committeeIndex →
      ∀ deadline, IsAttestationDeadline fork config genesisTimeMs s deadline →
        ∃ i, (x.cfg i).clock v = some deadline ∧ (x.cfg i).nodes v ≠ none ∧
          v ∉ (x.cfg i).crashed)
    (absent : AnchorParentAbsent x time)
    -- From Gloas, honest registries must stay within the limit through `time`.
    (preGloas : fork < .glamsterdam)
    (membership : VotersInHeadWindow x block.parentRoot tu time)
    (drift : WindowMarginDriftNear x block.parentRoot parent u (n + 1) (lo - ΔW) time time
      checkpoint source shift)
    {bound : Epoch}
    (reads : NearJustifiedReadsSource x block.parentRoot parent u (n + 1) time checkpoint bound)
    {score : Gwei} (scoreOk : computeProposerScore config state = .ok score)
    {nodes : List ForkChoiceNode} (tree : lw.st.state.getFilteredNodeTree config = .ok nodes)
    (route : lw.st.state.isAncestor
        ⟨lw.st.state.justifiedCheckpoint.root, .pending⟩ ⟨root, .pending⟩ = .ok true ∨
      ((⟨root, .pending⟩ : ForkChoiceNode) ∈ nodes ∧
        lw.st.state.justifiedCheckpoint.epoch ≤ bound)) :
    (lw.st.state.isAncestor receiverHead ⟨root, .pending⟩ = .ok true ∨ HonestCollision x time) ∨
      HistoricalDirectSafetyEvidence x pre time := by
  exact isAncestor_getHead_of_historical_anchor_with_direct pos delivery hclock hacts relays
    unforgeable noCut slots positive minLookahead maxLookahead ring admitted half votes fits prompt
    windows anchored sound anchorSlot anchorBoundary callerTick callerRestarts callerKnown
    callerClock callerUpToDate headNode slotOk beginOk timeEq blockOk parentOk sourceOk boostOk
    firstOk lastOk beforeOk maximumOk parentParticipantsOk registry aligned increment supportOk
    discountOk adversaryOk margin callerTime sourceReads firstTimeOk loFirst room reserve bounded
    roots unslashed ceiling parameters genesis pre heldEarly enough terminal rootCovers headDescends
    historicalBelow callerEpochOk historicalEpochOk near epochStartOk epochStartTimeOk loEpoch
    historyCovers callerOnline callerStarted callerUp callerRestartsAt callerRestartsBefore
    receiverTick receiverRestarts receiverKnown receiverClock upToDate known finality receiverHeadOk
    receiverParent stateOk currentOk receiverEpochOk receiverNear receiverLastOk windowOk
    participantsOk exit receiverOnline receiverStarted receiverUp receiverRestartsAt
    receiverRestartsBefore dutiesUp absent
    (fun gloas => absurd gloas (Nat.not_le_of_lt preGloas)) membership drift reads scoreOk tree
      route

end EthLib.Consensus.Models.Network.Direct
