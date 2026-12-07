module

public import EthLib.Consensus.Proofs.ForkChoice.RstsDirectPins
public import EthLib.Consensus.Proofs.ForkChoice.RstsDirectConsistency
public import EthLib.Consensus.Proofs.ForkChoice.RstsDirectViews
import all EthLib.Consensus.Proofs.ForkChoice.RstsDirectConsistency
import all EthLib.Consensus.Proofs.ForkChoice.RstsDirectMiddle

/-!
# Proofs: the duties of a call's counted voters and the votes they sign, on rsts runs

A counted voter is up and honest throughout a window that reaches the caller's rollover.

The call is a tick of the caller, read at the step it acts on, and one clock is shared by all.

A counted voter outside the past committees signs the target at its duty, when up there.
-/

@[expose] public section

namespace EthLib.Consensus.Models.Network.Direct

open Base Uint64 Models Serialization.Ssz

variable {preset : Preset} {fork : Fork}

variable {config : Config} {checks : SignatureChecks} {sources : BlockSources preset fork}
  {anchorState : BeaconState preset fork} {anchorBlock : BeaconBlock preset fork}
  {assignment : Assignment preset} {genesisTimeMs : UInt64} {anchor : Store preset fork}

/-- An active counted voter has a duty in the epoch, read from the window of a later head.

The later head is the caller's, right after a tick of its own at the rollover.

The voter is up and honest throughout a window that reaches that tick. -/
private theorem duty_of_active_direct
    (x : Framework.RealStsMulticastMultisetLog.Exec
      (honestNode config checks sources anchorState anchorBlock assignment genesisTimeMs anchor))
    (hclock : Framework.RealStsMulticastMultisetLog.ClockAtTime x.toObservedRun)
    (hacts : Framework.RealStsMulticastMultisetLog.ActsWithinSkew 0 x.toObservedRun)
    {time : ℕ}
    (anchored : getForkchoiceStore config anchorState anchorBlock = .ok anchor)
    (anchorSlot : anchorBlock.slot = anchorState.slot)
    (positive : 0 < preset.SLOTS_PER_EPOCH.toNat)
    (registries : .glamsterdam ≤ fork → ∀ w k l t, (x.cfg k).nodes w = some l →
      (x.cfg k).clock w = some t → t ≤ time → HeldRegistriesWithinLimit l.st.state)
    (retained : preset.MIN_SEED_LOOKAHEAD.toNat + 2 < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    (windows : AssignmentWindowAgreement x time) (fit : config.CommitteeWindowsFit preset)
    {u : ValidatorIndex} {n k : ℕ} {ln lk : Framework.RealStsMulticastMultisetLog.Local _ _ _}
    (callerKnown : (x.cfg n).nodes u = some ln) (rolloverTick : x.lbl k = .tick u)
    (rolloverKnown : (x.cfg (k + 1)).nodes u = some lk) {tk : ℕ}
    (rolloverClock : (x.cfg (k + 1)).clock u = some tk) (kBound : tk ≤ time)
    (same : ∀ (r : Root) left right, ln.st.state.blocks[r]? = some left →
      lk.st.state.blocks[r]? = some right → left = right)
    {origin : Root} {originBlock : BeaconBlock preset fork}
    (originKnown : ln.st.state.blocks[origin]? = some originBlock)
    {epoch next : Epoch} {first boundary last : Slot}
    (originEpoch : computeEpochAtSlot preset originBlock.slot = epoch)
    (nextOk : addChecked epoch 1 = .ok next)
    (firstOk : computeStartSlotAtEpoch preset epoch = .ok first)
    (boundaryOk : computeStartSlotAtEpoch preset next = .ok boundary)
    (lastOk : subChecked boundary 1 = .ok last)
    {countHead : Root} {state : BeaconState preset fork}
    (countRead : ln.st.state.getPulledUpHeadState config countHead = .ok state)
    (epochOk : ln.st.state.getCurrentStoreEpoch config = .ok epoch)
    (countDescends : ln.st.state.isAncestor ⟨countHead, .pending⟩
      ⟨origin, .pending⟩ = .ok true)
    {hd : ForkChoiceNode}
    (headOk : lk.st.state.getHead config = .ok hd)
    (slotOk : lk.st.state.getCurrentSlot config = .ok boundary)
    (descends : lk.st.state.isAncestor hd ⟨origin, .pending⟩ = .ok true)
    {windowFirst windowLast : ℕ} {v : ValidatorIndex}
    (honest : v ∈ UpHonest x windowFirst windowLast) (ordered : windowFirst ≤ windowLast)
    (horizon : tk ≤ windowLast)
    (active : v ∈ (getActiveValidatorIndices state (getCurrentEpoch state)).toFinset) :
    ∃ slot index, first ≤ slot ∧ slot ≤ last ∧ assignment.committee v slot = some index := by
  have forwardN := (forwardReachable_direct x
    (fun _ => Store.ForwardReachable.anchor anchored) n u ln callerKnown).1
  have forwardK := (forwardReachableWith_direct x
    (fun _ => Store.ForwardReachableWith.anchor anchored) (k + 1) u lk rolloverKnown).1
  -- The rollover is a tick of the caller, taken at the real time of its reading.
  have rolloverClock₀ : (x.cfg k).clock u = some tk :=
    ((x.step_at k).clock_eq (by rw [rolloverTick]; intro _; simp)
      (by rw [rolloverTick]; simp)).symm.trans rolloverClock
  have rolloverTime := (tick_at_real_time x hclock hacts rolloverClock₀ rolloverTick).1
  -- So the voter is not corrupted right after the tick.
  have honestK : v ∉ (x.cfg (k + 1)).adv :=
    UpHonest.not_adv honest ordered (by rw [rolloverTime]; exact_mod_cast horizon)
  have pendingDescends := descends
  rw [Store.isAncestor_getHead_root headOk] at pendingDescends
  obtain ⟨otherOrigin, otherKnown⟩ := Store.held_of_isAncestor descends
  obtain ⟨headState, headStateOk⟩ := headState_of_descends forwardK otherKnown pendingDescends
  have activeEq := active_eq_of_common_origin_direct x anchored anchorSlot callerKnown
    rolloverKnown same originKnown otherKnown countRead headStateOk countDescends
    pendingDescends
  rw [originEpoch] at activeEq
  have stateEpoch := forwardN.pulledUpHeadState_epoch positive epochOk countRead
  have activeAt : v ∈ getActiveValidatorIndices headState epoch := by
    rw [← activeEq, ← stateEpoch]
    exact List.mem_toFinset.mp active
  have firstNat := (computeStartSlotAtEpoch_ok_iff.mp firstOk).2
  have boundaryNat := (computeStartSlotAtEpoch_ok_iff.mp boundaryOk).2
  have nextNat := (addChecked_ok_iff.mp nextOk).2
  have lastNat := (subChecked_ok_iff.mp lastOk).2
  have lastPos := (subChecked_ok_iff.mp lastOk).1
  simp only [UInt64.toNat_one] at nextNat lastNat lastPos
  have past : last < boundary := UInt64.lt_iff_toNat_lt.mpr (by omega)
  -- The head state's registry is within the limit: by its type before Gloas, held from Gloas.
  have within : headState.RegistryWithinLimit := by
    by_cases gloas : .glamsterdam ≤ fork
    · exact (registries gloas u (k + 1) lk tk rolloverKnown rolloverClock kBound) _ _
        (Store.blockState_ok_iff.mp headStateOk)
    · exact BeaconState.registryWithinLimit_of_lt (Nat.lt_of_not_le gloas) headState
  obtain ⟨participants, read⟩ := Store.getCommitteesBetweenSlots_exists (first := first) fit
    headStateOk within slotOk past
  have member := Store.mem_getCommitteesBetweenSlots_of_active positive read headStateOk
    (by omega) (by rw [← nextNat, ← boundaryNat]; omega) activeAt
  have epochBoundary := computeEpochAtSlot_computeStartSlotAtEpoch
    (UInt64.lt_iff_toNat_lt.mpr positive) boundaryOk
  have epochFirst := computeEpochAtSlot_computeStartSlotAtEpoch
    (UInt64.lt_iff_toNat_lt.mpr positive) firstOk
  obtain ⟨slot, index, low, high, duty⟩ := (windows u (k + 1) lk tk rolloverKnown rolloverClock
    kBound hd boundary first last participants headOk slotOk past (fun found foundOk => by
      have le := forwardK.forwardReachable.headState_epoch_le slotOk foundOk
      rw [epochBoundary] at le
      rw [epochFirst]
      omega) read v honestK).mp member
  exact ⟨slot, index, low, high, duty⟩

/-- A counted voter with a duty from the call's slot to the end of the epoch signs the target.

At the duty its head descends from the origin, which is in the target's epoch.

The vote is on the wire by the real time just before the next epoch, with one clock shared by all.

The voter is up at a step where its clock reads its duty's deadline. -/
private theorem signs_of_duty_direct
    (x : Framework.RealStsMulticastMultisetLog.Exec
      (honestNode config checks sources anchorState anchorBlock assignment genesisTimeMs anchor))
    (hclock : Framework.RealStsMulticastMultisetLog.ClockAtTime x.toObservedRun)
    (hacts : Framework.RealStsMulticastMultisetLog.ActsWithinSkew 0 x.toObservedRun)
    {Δ ΔW since time : ℕ}
    (anchored : getForkchoiceStore config anchorState anchorBlock = .ok anchor)
    (anchorSlot : anchorBlock.slot = anchorState.slot)
    (anchorAtBoundary : isStartSlotAtEpoch preset anchorBlock.slot = .ok true)
    (fits : DelayFits fork config genesisTimeMs Δ) (votes : ValidatedDutyVotes x time)
    (nonzero : HeldBlockStateRootsNonzero x time)
    (agree : ∀ a b i j la lb ta tb, (x.cfg i).nodes a = some la → (x.cfg i).clock a = some ta →
      ta ≤ time → (x.cfg j).nodes b = some lb → (x.cfg j).clock b = some tb → tb ≤ time →
      ∀ (r : Root) (left right : BeaconBlock preset fork),
      la.st.state.blocks[r]? = some left → lb.st.state.blocks[r]? = some right → left = right)
    {u : ValidatorIndex} {n : ℕ} {lu : Framework.RealStsMulticastMultisetLog.Local _ _ _}
    (callerKnown : (x.cfg n).nodes u = some lu) {tu : ℕ}
    (callerClock : (x.cfg n).clock u = some tu)
    {head : ForkChoiceNode} {target : Checkpoint} {origin : Root}
    {originBlock : BeaconBlock preset fork}
    (originKnown : lu.st.state.blocks[origin]? = some originBlock)
    (originEpoch : computeEpochAtSlot preset originBlock.slot = target.epoch)
    (descends : lu.st.state.isAncestor ⟨head.root, .pending⟩ ⟨origin, .pending⟩ = .ok true)
    (targetRead : lu.st.state.getCheckpointBlock head.root target.epoch = .ok target.root)
    {first boundary : Slot} {begin : UInt64}
    (firstOk : computeStartSlotAtEpoch preset target.epoch = .ok first)
    (beginOk : computeTimeAtSlotMs config genesisTimeMs boundary = .ok begin)
    (bounded : begin.toNat ≤ time)
    {current : Slot} {callBegin : UInt64}
    (callBeginOk : computeTimeAtSlotMs config genesisTimeMs current = .ok callBegin)
    (atCall : tu = callBegin.toNat)
    (covers : HonestHeadsCover x 0 ΔW origin since tu begin.toNat)
    {v : ValidatorIndex} {slot : Slot} {index : CommitteeIndex}
    (after : current ≤ slot) (high : slot < boundary)
    (slotEpoch : computeEpochAtSlot preset slot = target.epoch)
    (duty : assignment.committee v slot = some index)
    (up : ∀ deadline, IsAttestationDeadline fork config genesisTimeMs slot deadline →
      ∃ i, (x.cfg i).clock v = some deadline ∧ (x.cfg i).nodes v ≠ none ∧
        v ∉ (x.cfg i).crashed)
    -- The voter meets the receiver condition before its votes with a reading in the window.
    (voterCondition : ∀ n slot committeeIndex t l attestation indexed,
      VoteAt x v slot committeeIndex t n l attestation indexed → tu ≤ t → t < begin.toNat →
      ∀ m < n, x.lbl m = .tick v → (∀ j, m < j → j < n → x.lbl j ≠ .tick v) →
        ∀ lm : Framework.RealStsMulticastMultisetLog.Local _ _ _,
          (x.cfg (m + 1)).nodes v = some lm → (x.cfg (m + 1)).clock v = some t →
          lm.st.state = l.st.state → lm.st.view ⊆ l.st.view →
          ReceiverCondition x 0 ΔW v since m t) :
    SignsTarget x v target ((begin.toNat - 1 : ℕ) : ℝ) := by
  obtain ⟨due, dueOk⟩ := fits.1
  have highNat := UInt64.lt_iff_toNat_lt.mp high
  have nextSlotOk : addChecked slot 1 = .ok (slot + 1) :=
    addChecked_of_lt (by have := boundary.toNat_lt; simp only [UInt64.toNat_one]; omega)
  have nextLe : slot + 1 ≤ boundary := UInt64.le_iff_toNat_le.mpr (by
    rw [(addChecked_ok_iff.mp nextSlotOk).2]
    simp only [UInt64.toNat_one]
    omega)
  obtain ⟨following, followingOk, -, followingLe⟩ := exists_timeAtSlotMs_of_le nextLe beginOk
  obtain ⟨slotStart, slotStartOk, -, -⟩ :=
    exists_timeAtSlotMs_of_le (UInt64.le_of_lt high) beginOk
  have deadlineOk : IsAttestationDeadline fork config genesisTimeMs slot
      (slotStart.toNat + due.toNat) := ⟨slotStart, due, slotStartOk, dueOk, rfl⟩
  have before := fits.before_boundary nextSlotOk slotStartOk followingOk deadlineOk
  have followingNat := UInt64.le_iff_toNat_le.mp followingLe
  obtain ⟨callBegin', callBeginOk', -, callLe⟩ := exists_timeAtSlotMs_of_le after slotStartOk
  rw [callBeginOk, Except.ok.injEq] at callBeginOk'
  subst callBegin'
  have callNat := UInt64.le_iff_toNat_le.mp callLe
  -- The voter is up at its deadline, so it came online by then.
  obtain ⟨i, upClock, upKnown, upAlive⟩ := up _ deadlineOk
  obtain ⟨m, mLt, t₀, online⟩ := exists_comesOnlineAt_of_nodes x i v upKnown
  have started := le_clock_of_comesOnlineAt online mLt.le upClock
  obtain ⟨k, l, attestation, indexed, vote, -⟩ := votes v slot index _ duty deadlineOk m t₀
    online started (by omega) ⟨i, upClock, upKnown, upAlive⟩
  have inSlot := fits.due_lt_slot nextSlotOk slotStartOk followingOk dueOk
  obtain ⟨-, dataEpoch, hv, -, hvOk, -, rootEq, -⟩ :=
    vote.data_head_direct anchored (UInt64.le_of_eq anchorSlot) deadlineOk dueOk inSlot
  have kBound : slotStart.toNat + due.toNat ≤ time := by omega
  have nBound : tu ≤ time := by omega
  have dataTarget := vote.data_target_direct anchored anchorSlot anchorAtBoundary
    (nonzero v k l _ vote.known vote.atTime kBound)
  -- At the duty the voter's head descends from the origin.
  have descendsV := covers _ (by omega) (by omega) v k l _ hv vote.known vote.atTime rfl
    (voterCondition k slot index _ l attestation indexed vote (by omega) (by omega)) vote.upToDate
    hvOk
  rw [Store.isAncestor_getHead_root hvOk] at descendsV
  obtain ⟨originBlockV, originKnownV⟩ := Store.held_of_isAncestor descendsV
  have sameBlock := agree v u k n l lu _ tu vote.known vote.atTime kBound callerKnown callerClock
    nBound origin originBlockV originBlock originKnownV originKnown
  subst originBlockV
  -- The caller's target is the origin's walk to the epoch's first slot.
  have firstLe : first ≤ originBlock.slot := UInt64.le_iff_toNat_le.mpr (by
    have firstNat := (computeStartSlotAtEpoch_ok_iff.mp firstOk).2
    have epochNat := congrArg UInt64.toNat originEpoch
    simp only [computeEpochAtSlot, UInt64.toNat_div] at epochNat
    rw [firstNat, ← epochNat]
    exact Nat.div_mul_le_self _ _)
  obtain ⟨atOrigin, walk, originRoot⟩ := Store.getAncestor_of_isAncestor originKnown descends
  have read := targetRead
  simp only [Store.getCheckpointBlock, firstOk, Except.mapError, bind, Except.bind] at read
  have through := Store.getAncestor_trans firstLe walk
  rw [through] at read
  obtain ⟨atFirst, atFirstOk, atFirstRoot⟩ :
      ∃ y, lu.st.state.getAncestor atOrigin first = .ok y ∧ y.root = target.root := by
    revert read
    cases lu.st.state.getAncestor atOrigin first <;>
      simp [pure, Except.pure]
  -- The walk from the origin's pending node reaches the same root.
  obtain ⟨reached, reachedOk, reachedRoot⟩ := Store.getAncestor_pending_root atFirstOk
  rw [originRoot] at reachedOk
  rw [atFirstRoot] at reachedRoot
  have reachedU := (reachable_direct x (fun _ => Store.Reachable.anchor anchored) n u lu
    callerKnown).1
  have reachedV := (reachable_direct x (fun _ => Store.Reachable.anchor anchored) k v l
    vote.known).1
  have aboveAnchor := le_computeStartSlotAtEpoch_of_isStartSlotAtEpoch anchorAtBoundary
    (reachedU.anchorSlot_le (UInt64.le_of_eq anchorSlot) originKnown) (originEpoch ▸ firstOk)
  have walkV := Store.getAncestor_of_same_blocks reachedV
    (fun r b c found found' => agree u v n k lu l tu _ callerKnown callerClock nBound vote.known
      vote.atTime kBound r b c found found')
    aboveAnchor ⟨originBlock, originKnownV⟩ reachedOk
  have readV : l.st.state.getCheckpointBlock origin target.epoch = .ok target.root := by
    simp [Store.getCheckpointBlock, firstOk, Except.mapError, bind, Except.bind, walkV,
      reachedRoot, pure, Except.pure]
  have hvRead := Store.getCheckpointBlock_of_isAncestor originKnownV descendsV firstOk
    firstLe readV
  rw [← rootEq, ← slotEpoch, ← dataEpoch, dataTarget] at hvRead
  have rootSame := Except.ok.inj hvRead
  have targetEq : attestation.data.target = target := by
    have epochSame : attestation.data.target.epoch = target.epoch := dataEpoch.trans slotEpoch
    calc attestation.data.target
        = ⟨attestation.data.target.epoch, attestation.data.target.root⟩ := rfl
      _ = ⟨target.epoch, target.root⟩ := by rw [epochSame, rootSame]
      _ = target := rfl
  obtain ⟨sent, member⟩ := vote.signed_sent_direct anchored
  -- The vote's tick is taken at the real time of its deadline, before the next epoch.
  have tickTime := (tick_at_real_time x hclock hacts vote.atTime vote.tick).1
  have deadlineLe : slotStart.toNat + due.toNat ≤ begin.toNat - 1 := by omega
  refine ⟨k + 1, ?_, _, sent, _, member, targetEq⟩
  rw [tickTime]
  exact_mod_cast deadlineLe

/-- An accepted current-target test has active honest signers with two thirds of the active balance.

Each votes for the target before the next epoch, unless two honest stores collide on a block.

The call is a tick of the caller, its counted voters up and honest through its rollover.

Counted voters are up at their duties' deadlines, and the caller at its rollover. -/
theorem honestTargetVotes_signed_of_checked_direct
    (x : Framework.RealStsMulticastMultisetLog.Exec
      (honestNode config checks sources anchorState anchorBlock assignment genesisTimeMs anchor))
    (hclock : Framework.RealStsMulticastMultisetLog.ClockAtTime x.toObservedRun)
    (hacts : Framework.RealStsMulticastMultisetLog.ActsWithinSkew 0 x.toObservedRun)
    {Δ ΔW since time margin : ℕ} (slots : 0 < config.SLOT_DURATION_MS)
    (retained : preset.MIN_SEED_LOOKAHEAD.toNat + 2 < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    (registries : .glamsterdam ≤ fork → ∀ w k l t, (x.cfg k).nodes w = some l →
      (x.cfg k).clock w = some t → t ≤ time → HeldRegistriesWithinLimit l.st.state)
    (fits : DelayFits fork config genesisTimeMs Δ)
    (prompt : Prompt x time) (votes : ValidatedDutyVotes x time)
    (windows : AssignmentWindowAgreement x time) (fit : config.CommitteeWindowsFit preset)
    (nonzero : HeldBlockStateRootsNonzero x time)
    (anchored : getForkchoiceStore config anchorState anchorBlock = .ok anchor)
    (anchorSlot : anchorBlock.slot = anchorState.slot)
    (anchorAtBoundary : isStartSlotAtEpoch preset anchorBlock.slot = .ok true)
    {u : ValidatorIndex} {n : ℕ} (callTick : x.lbl n = .tick u)
    {lu : Framework.RealStsMulticastMultisetLog.Local _ _ _}
    (callerKnown : (x.cfg n).nodes u = some lu) {tu : ℕ}
    (callerClock : (x.cfg n).clock u = some tu)
    (upToDate : UpToDate config checks sources tu lu.st.view lu.st.state)
    (atSlotStart : ∃ slot begin, lu.st.state.getCurrentSlot config = .ok slot ∧
      computeTimeAtSlotMs config genesisTimeMs slot = .ok begin ∧ tu = begin.toNat)
    {head : ForkChoiceNode} {target : Checkpoint} {origin : Root} {first : Slot}
    {nextEpoch : Epoch} {begin : UInt64}
    (headOk : lu.st.state.getHead config = .ok head)
    (justified : lu.st.state.willCurrentTargetBeJustified config head.root = .ok true)
    {windowFirst windowLast : ℕ}
    (count : HonestTargetVotes x since (windowFirst - ΔW) windowLast margin u n head.root)
    (ordered : windowFirst ≤ windowLast) (order : windowFirst ≤ tu) (room : ΔW ≤ windowFirst)
    (loSince : windowFirst ≤ since)
    (targetOk : lu.st.state.getCurrentTarget config head.root = .ok target)
    (originEpochOk : lu.st.state.getBlockEpoch origin = .ok target.epoch)
    (descends : lu.st.state.isAncestor ⟨head.root, .pending⟩ ⟨origin, .pending⟩ = .ok true)
    (nextOk : addChecked target.epoch 1 = .ok nextEpoch)
    (firstOk : computeStartSlotAtEpoch preset nextEpoch = .ok first)
    (beginOk : computeTimeAtSlotMs config genesisTimeMs first = .ok begin)
    (bounded : begin.toNat ≤ time) (horizon : begin.toNat ≤ windowLast)
    (covers : HonestHeadsCover x 0 ΔW origin since tu (begin.toNat + 1))
    (rolloverUp : ∃ i, (x.cfg i).clock u = some begin.toNat ∧ (x.cfg i).nodes u ≠ none ∧
      u ∉ (x.cfg i).crashed)
    (rolloverRestarts : ∀ m, x.lbl m = .tick u → (x.cfg (m + 1)).clock u = some begin.toNat →
      RestartsBefore x 0 ΔW m u)
    -- The caller came online by `since`, and is up at each slot start after it, up to the rollover.
    {o₁ t₁ : ℕ} (callerOnline : ComesOnlineAt x u o₁ t₁) (callerStarted : t₁ ≤ since)
    (callerUp : UpAtSlotStarts x u since begin.toNat)
    -- It is restarted long enough before its ticks at those slot starts.
    (callerRestartsAt : RestartsFromSlots x 0 ΔW u since begin.toNat)
    (rollover : CallerHeadAt x u begin.toNat)
    (dutiesUp : ∀ v ∈ UpHonest x (windowFirst - ΔW) windowLast, ∀ slot index deadline,
      assignment.committee v slot = some index →
      IsAttestationDeadline fork config genesisTimeMs slot deadline →
      computeEpochAtSlot preset slot = target.epoch →
      ∃ i, (x.cfg i).clock v = some deadline ∧ (x.cfg i).nodes v ≠ none ∧
        v ∉ (x.cfg i).crashed) :
    (∃ (state : BeaconState preset fork) (total : Gwei) (voters : Finset ValidatorIndex),
      lu.st.state.getPulledUpHeadState config head.root = .ok state ∧
      getTotalActiveBalance state = .ok total ∧
      2 * total.toNat + margin ≤ 3 * stake (fun v => balanceAt state v.toNat) voters ∧
      ∀ v ∈ voters, v ∈ UpHonest x (windowFirst - ΔW) windowLast ∧ v ∈ activeVoters state ∧
        SignsTarget x v target ((begin.toNat - 1 : ℕ) : ℝ)) ∨
      HonestCollision x time := by
  rcases blocksAgree_or_collision_direct x time with agree | collision
  swap
  · exact .inr collision
  have positive := fit.positive
  refine .inl ?_
  obtain ⟨callSlot, callBegin, callSlotOk, callBeginOk, atCall⟩ := atSlotStart
  obtain ⟨state, total, target', slot, epochStart, lastCall, participants, voters, stateOk,
    totalOk, targetOk', slotOk, epochOk, epochStartOk, lastCallOk, participantsOk, targetRead,
    members, bound⟩ := quorum_of_current_target_direct count callerKnown callerClock justified
  rw [targetOk, Except.ok.injEq] at targetOk'
  subst target'
  rw [callSlotOk, Except.ok.injEq] at slotOk
  subst slot
  have slotEpoch : computeEpochAtSlot preset callSlot = target.epoch := by
    simpa only [Store.getCurrentStoreEpoch, callSlotOk, bind, Except.bind, pure,
      Except.pure, Except.ok.injEq] using epochOk
  rw [slotEpoch] at epochStartOk
  obtain ⟨originBlock, originKnown, originEpoch⟩ :
      ∃ b, lu.st.state.blocks[origin]? = some b ∧
        computeEpochAtSlot preset b.slot = target.epoch := by
    simp only [Store.getBlockEpoch, bind_ok_iff, pure, Except.pure, Except.ok.injEq]
      at originEpochOk
    obtain ⟨b, bOk, bEpoch⟩ := originEpochOk
    exact ⟨b, Store.block_ok_iff.mp bOk, bEpoch⟩
  -- Slot arithmetic: the call is before the boundary, and the boundary is positive.
  have nextNat := (addChecked_ok_iff.mp nextOk).2
  have firstNat := (computeStartSlotAtEpoch_ok_iff.mp firstOk).2
  have epochStartNat := (computeStartSlotAtEpoch_ok_iff.mp epochStartOk).2
  simp only [UInt64.toNat_one] at nextNat
  have epochNat := congrArg UInt64.toNat slotEpoch
  simp only [computeEpochAtSlot, UInt64.toNat_div] at epochNat
  have callBelow : callSlot < first := UInt64.lt_iff_toNat_lt.mpr (by
    have bound := Nat.lt_mul_div_succ callSlot.toNat positive
    rw [epochNat, Nat.mul_comm, ← nextNat, ← firstNat] at bound
    exact bound)
  have callBefore : tu < begin.toNat := by
    obtain ⟨offset, offsetOk, summed⟩ := bind_ok_iff.mp callBeginOk
    obtain ⟨otherOffset, otherOffsetOk, otherSummed⟩ := bind_ok_iff.mp beginOk
    have a := (mulChecked_ok_iff.mp offsetOk).2
    have b := (addChecked_ok_iff.mp summed).2
    have c := (mulChecked_ok_iff.mp otherOffsetOk).2
    have d := (addChecked_ok_iff.mp otherSummed).2
    have strict := Nat.mul_lt_mul_of_pos_right
      (UInt64.lt_iff_toNat_lt.mp callBelow) (UInt64.lt_iff_toNat_lt.mp slots)
    rw [atCall]
    omega
  have firstPos : 1 ≤ first := UInt64.le_iff_toNat_le.mpr (by
    have := UInt64.lt_iff_toNat_lt.mp callBelow
    simp only [UInt64.toNat_one]
    omega)
  have lastOk : subChecked first 1 = .ok (first - 1) :=
    subChecked_ok_iff.mpr ⟨firstPos, UInt64.toNat_sub_of_le _ _ firstPos⟩
  have lastNat := (subChecked_ok_iff.mp lastOk).2
  simp only [UInt64.toNat_one] at lastNat
  -- The call is a tick of the caller, taken at the real time of its reading.
  have callTime : x.stamp n ≤ windowLast :=
    (tick_at_real_time x hclock hacts callerClock callTick).2.trans
      (by exact_mod_cast (show tu ≤ windowLast by omega))
  -- The caller's rollover, right after a tick of its own at the boundary.
  obtain ⟨m, mLt, t₀, online⟩ := exists_comesOnlineAt_of_nodes x n u (by simp [callerKnown])
  have onlineLe := le_clock_of_comesOnlineAt online mLt.le callerClock
  obtain ⟨k, lk, rolloverTick, rolloverKnown, rolloverClock, readyK⟩ :=
    prompt u first begin beginOk m t₀ online (by omega) bounded rolloverUp
  obtain ⟨hd, hdOk⟩ := rollover k lk rolloverTick rolloverKnown rolloverClock readyK
  have slotK := slot_at_later_start_direct slots callerKnown rolloverKnown callerClock
    rolloverClock callSlotOk callBeginOk atCall upToDate beginOk rfl readyK
  have nBound : tu ≤ time := by omega
  have hdDescends := covers begin.toNat (by omega) (by omega) u (k + 1) lk begin.toNat hd
    rolloverKnown rolloverClock rfl
    (fun m _ mTick _ _ _ mClock _ _ => ⟨rolloverRestarts m mTick mClock, callerRestartsAt,
      ⟨o₁, t₁, callerOnline, callerStarted⟩, callerUp⟩) readyK hdOk
  refine ⟨state, total, voters, stateOk, totalOk, bound, fun v member => ⟨(members v member).1,
    (members v member).2.2.1, ?_⟩⟩
  obtain ⟨honest, upSlots, active, signed | unseen⟩ := members v member
  · -- The vote was on the wire by the call, which is before the boundary.
    obtain ⟨j, before, rest⟩ := signed
    have callStamp := (tick_at_real_time x hclock hacts callerClock callTick).2
    refine ⟨j, before.trans (callStamp.trans ?_), rest⟩
    exact_mod_cast (show tu ≤ begin.toNat - 1 by omega)
  · have orderedMoved : windowFirst - ΔW ≤ windowLast := (Nat.sub_le _ _).trans ordered
    have honestN : v ∉ (x.cfg n).adv := UpHonest.not_adv honest orderedMoved callTime
    obtain ⟨dutySlot, index, low, high, duty⟩ := duty_of_active_direct x hclock hacts anchored
      anchorSlot positive registries retained windows fit callerKnown rolloverTick
      rolloverKnown rolloverClock bounded
      (agree u u n (k + 1) lu lk tu begin.toNat callerKnown callerClock nBound rolloverKnown
        rolloverClock bounded)
      originKnown originEpoch nextOk epochStartOk firstOk lastOk stateOk epochOk descends hdOk
      slotK hdDescends honest orderedMoved horizon active
    have after := duty_after_call_direct x anchored positive retained windows callerKnown
      callerClock nBound headOk callSlotOk (slotEpoch ▸ epochStartOk) lastCallOk participantsOk
      honestN unseen (by rw [← slotEpoch] at epochStartOk; exact low) duty
    have highLt : dutySlot < first := UInt64.lt_iff_toNat_lt.mpr (by
      have := UInt64.le_iff_toNat_le.mp high
      have := UInt64.le_iff_toNat_le.mp firstPos
      simp only [UInt64.toNat_one] at this
      omega)
    have dutyEpoch : computeEpochAtSlot preset dutySlot = target.epoch := by
      apply UInt64.toNat_inj.mp
      simp only [computeEpochAtSlot, UInt64.toNat_div]
      have lowNat := UInt64.le_iff_toNat_le.mp low
      have highNat := UInt64.lt_iff_toNat_lt.mp highLt
      have firstSum : first.toNat = target.epoch.toNat * preset.SLOTS_PER_EPOCH.toNat +
          preset.SLOTS_PER_EPOCH.toNat := by
        rw [firstNat, nextNat, Nat.add_mul, Nat.one_mul]
      exact Nat.div_eq_of_lt_le (by omega) (by rw [Nat.add_mul, Nat.one_mul]; omega)
    exact signs_of_duty_direct x hclock hacts anchored anchorSlot anchorAtBoundary fits votes
      nonzero agree callerKnown callerClock originKnown originEpoch descends targetRead
      epochStartOk beginOk bounded callBeginOk atCall
      (fun t low high => covers t low (by omega)) after highLt dutyEpoch duty
      (fun deadline deadlineOk => dutiesUp v honest dutySlot index deadline duty deadlineOk
        dutyEpoch)
      -- The voter is in the moved count, so it meets the condition at its votes after the call.
      (fun k s ci t l a ix vote low high =>
        voterCondition_of_upHonest x hclock hacts room loSince honest upSlots k s ci t l a ix vote
          (order.trans low) (Nat.lt_of_lt_of_le high horizon))

end EthLib.Consensus.Models.Network.Direct
