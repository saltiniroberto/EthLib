module

public import EthLib.Consensus.Proofs.ForkChoice.RstsDirectRootDuties
public import EthLib.Consensus.Proofs.ForkChoice.RstsDirectLateRoots
import all EthLib.Consensus.Proofs.ForkChoice.RstsDirectRootDuties
import all EthLib.Consensus.Proofs.ForkChoice.RstsDirectLateRoots
import all EthLib.Consensus.Proofs.ForkChoice.RstsDirectConsistency
import all EthLib.Consensus.Proofs.ForkChoice.RstsDirectMiddle
import all EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.RootViability

/-!
# Proofs: the voting sources above a confirmed root and the root in the filtered tree, on rsts runs

A receiver is read right after a tick of its own, and the call at a tick of the caller.

The counted voters of a call are up and honest from the first slot of its epoch to the horizon.
-/

@[expose] public section

namespace EthLib.Consensus.Models.Network.Direct

open Base Uint64 Models Serialization.Ssz

variable {preset : Preset} {fork : Fork}

variable {config : Config} {checks : SignatureChecks} {sources : BlockSources preset fork}
  {anchorState : BeaconState preset fork} {anchorBlock : BeaconBlock preset fork}
  {assignment : Assignment preset} {genesisTimeMs : UInt64} {anchor : Store preset fork}

/-! ## The honest voters of an earlier call -/

/-- An accepted current-target test has active honest signers with two thirds of the active balance.

Each votes for the target before the next epoch, unless two honest stores collide on a block.

The call's step is entered by a real time before the next epoch, its voters up and honest after.

Counted voters are up at their duties' deadlines, and the caller at its rollover. -/
private theorem honestTargetVotes_signed_before_direct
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
    {u : ValidatorIndex} {n : ℕ}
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
    {s : ℕ} (callStamp : x.stamp n ≤ (s : ℝ)) (sBefore : s < begin.toNat)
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
    callStamp.trans (by exact_mod_cast (show s ≤ windowLast by omega))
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
    refine ⟨j, before.trans (callStamp.trans ?_), rest⟩
    exact_mod_cast (show s ≤ begin.toNat - 1 by omega)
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


/-! ## A late receiver of a root of the call's epoch -/

open Framework.RealStsMulticastMultisetLog in
/-- A late receiver of a root of the call's epoch passes the justified test above the root.

A call of the epoch counted honest voters, and a seed above the root holds their target votes.

The call is at a tick of the caller, and the receiver is read right after a tick of its own.

Counted voters are up at their duties of the epoch, and the caller at the next epoch's start. -/
private theorem late_current_receiver_source_direct
    (x : Exec (honestNode config checks sources anchorState anchorBlock assignment genesisTimeMs
      anchor))
    (unforgeable : UnforgeableOnRun x) (noCut : NoCrashDuring x.toObservedRun)
    (hclock : ClockAtTime x.toObservedRun) (hacts : ActsWithinSkew 0 x.toObservedRun)
    {Δ ΔW time T : ℕ} {anchorEpoch horizon : Epoch} {margin : ℕ}
    (slots : 0 < config.SLOT_DURATION_MS) (positive : 0 < preset.SLOTS_PER_EPOCH.toNat)
    (registries : .glamsterdam ≤ fork → HonestRegistriesWithinLimit x time)
    (fits : DelayFits fork config genesisTimeMs Δ) (prompt : Prompt x time)
    (votes : ValidatedDutyVotes x time) (windows : AssignmentWindowAgreement x time)
    (fit : config.CommitteeWindowsFit preset) (params : DirectSafety.Parameters preset)
    (ring : preset.MIN_SEED_LOOKAHEAD.toNat + 3 < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    (anchorStore : getForkchoiceStore config anchorState anchorBlock = .ok anchor)
    (sound : Invariant anchorState) (anchorSlot : anchorBlock.slot = anchorState.slot)
    (anchorBoundary : isStartSlotAtEpoch preset anchorBlock.slot = .ok true)
    (anchorOk : anchor.justifiedCheckpoint.epoch = anchorEpoch)
    (inHorizon : HonestStoreEpochsBounded x horizon time)
    (roots : HeldBlockStateRootsNonzero x time)
    (agree : ∀ a b i j la lb ta tb, (x.cfg i).nodes a = some la → (x.cfg i).clock a = some ta →
      ta ≤ time → (x.cfg j).nodes b = some lb → (x.cfg j).clock b = some tb → tb ≤ time →
      ∀ (r : Root) (left right : BeaconBlock preset fork),
      la.st.state.blocks[r]? = some left → lb.st.state.blocks[r]? = some right → left = right)
    (selected : SelectedCheckpointsAgree x horizon time)
    (pinned : JustifiedPinned x anchorEpoch margin 0 time)
    {anchorTime : UInt64}
    (anchorTimeOk : computeTimeAtSlotMs config genesisTimeMs anchorBlock.slot = .ok anchorTime)
    {since signLo : ℕ} (signLoAnchor : signLo ≤ anchorTime.toNat) (signLoSince : signLo ≤ since)
    (signRoom : ΔW ≤ signLo)
    (signed : JustifiedHonestlySigned x anchorEpoch (signLo - ΔW) since 0 time)
    (drift : QuorumDriftWithin x horizon time) (unslashed : HonestCountedStatesUnslashed x time)
    (anchorGenesis : secondsToMilliseconds anchorState.genesisTime = genesisTimeMs)
    (included : TargetIncluded x 0 ΔW since time)
    {u : ValidatorIndex} {n : ℕ} (callTick : x.lbl n = .tick u) {lu : Local _ _ _}
    (callerKnown : (x.cfg n).nodes u = some lu) {tu : ℕ}
    (callerClock : (x.cfg n).clock u = some tu)
    (callerRestarts : RestartsBefore x 0 ΔW n u)
    (upToDate : UpToDate config checks sources tu lu.st.view lu.st.state)
    (atSlot : ∃ slot begin, lu.st.state.getCurrentSlot config = .ok slot ∧
      computeTimeAtSlotMs config genesisTimeMs slot = .ok begin ∧ tu = begin.toNat)
    {fcr : FastConfirmationStore} {head : ForkChoiceNode} {start root : Root}
    {chain later : List Root}
    (headOk : lu.st.state.getHead config = .ok head)
    (rollover : CallRolloverRead x u n head.root time)
    (inputs : CallCheckpointInputs x 0 ΔW since margin anchor.finalizedCheckpoint.root u n fcr head
      start root time)
    (walk : lu.st.state.getAncestorRoots head.root start = .ok (chain ++ root :: later))
    (low : tu ≤ T) (high : T ≤ time)
    (startCovers : HonestHeadsCover x 0 ΔW start since tu (time + 1))
    (covers : HonestHeadsCover x 0 ΔW root since tu T) {w : ValidatorIndex} {k : ℕ}
    (receiverTick : x.lbl k = .tick w) {lw : Local _ _ _}
    (receiverKnown : (x.cfg (k + 1)).nodes w = some lw) {tw : ℕ}
    (receiverClock : (x.cfg (k + 1)).clock w = some tw) {nodes : List ForkChoiceNode}
    (atTime : tw = T)
    (ready : UpToDate config checks sources tw lw.st.view lw.st.state)
    (tree : lw.st.state.getFilteredNodeTree config = .ok nodes)
    (descends : lw.st.state.isAncestor ⟨root, .pending⟩
      ⟨lw.st.state.justifiedCheckpoint.root, .pending⟩ = .ok true)
    (strict : root ≠ lw.st.state.justifiedCheckpoint.root)
    {rootBlock : BeaconBlock preset fork} {current callSlot : Slot}
    (rootFound : lw.st.state.blocks[root]? = some rootBlock)
    (currentOk : lw.st.state.getCurrentSlot config = .ok current)
    (callSlotOk : lu.st.state.getCurrentSlot config = .ok callSlot)
    (sameEpoch : computeEpochAtSlot preset rootBlock.slot = computeEpochAtSlot preset callSlot)
    (isLate : (computeEpochAtSlot preset rootBlock.slot).toNat + 1 <
      (computeEpochAtSlot preset current).toNat)
    -- The caller is up at a step where its clock reads the start of the epoch after the call's.
    (rolloverUp : ∀ epoch, lu.st.state.getCurrentStoreEpoch config = .ok epoch →
      ∀ (next : Epoch) (first : Slot) (begin : UInt64), addChecked epoch 1 = .ok next →
      computeStartSlotAtEpoch preset next = .ok first →
      computeTimeAtSlotMs config genesisTimeMs first = .ok begin →
      ∃ i, (x.cfg i).clock u = some begin.toNat ∧ (x.cfg i).nodes u ≠ none ∧
        u ∉ (x.cfg i).crashed)
    -- The caller restarted long enough before each of its ticks reading that start.
    (rolloverRestarts : ∀ epoch, lu.st.state.getCurrentStoreEpoch config = .ok epoch →
      ∀ (next : Epoch) (first : Slot) (begin : UInt64), addChecked epoch 1 = .ok next →
      computeStartSlotAtEpoch preset next = .ok first →
      computeTimeAtSlotMs config genesisTimeMs first = .ok begin →
      ∀ m, x.lbl m = .tick u → (x.cfg (m + 1)).clock u = some begin.toNat →
        RestartsBefore x 0 ΔW m u)
    -- The caller came online by `since`, and is up at each slot start after it, up to that start.
    {oc tc : ℕ} (callerOnline : ComesOnlineAt x u oc tc) (callerStarted : tc ≤ since)
    (callerUp : ∀ epoch, lu.st.state.getCurrentStoreEpoch config = .ok epoch →
      ∀ (next : Epoch) (first : Slot) (begin : UInt64), addChecked epoch 1 = .ok next →
      computeStartSlotAtEpoch preset next = .ok first →
      computeTimeAtSlotMs config genesisTimeMs first = .ok begin →
      UpAtSlotStarts x u since begin.toNat)
    -- It is restarted long enough before its ticks at those slot starts.
    (callerRestartsAt : ∀ epoch, lu.st.state.getCurrentStoreEpoch config = .ok epoch →
      ∀ (next : Epoch) (first : Slot) (begin : UInt64), addChecked epoch 1 = .ok next →
      computeStartSlotAtEpoch preset next = .ok first →
      computeTimeAtSlotMs config genesisTimeMs first = .ok begin →
      RestartsFromSlots x 0 ΔW u since begin.toNat)
    -- A validator up and honest from the call epoch's first slot is up at its duties there.
    (dutiesUp : ∀ epoch, lu.st.state.getCurrentStoreEpoch config = .ok epoch →
      ∀ (epochStart : Slot) (epochBegin : UInt64),
      computeStartSlotAtEpoch preset epoch = .ok epochStart →
      computeTimeAtSlotMs config genesisTimeMs epochStart = .ok epochBegin →
      ∀ v ∈ UpHonest x (epochBegin.toNat - ΔW) time, ∀ slot index deadline,
      assignment.committee v slot = some index →
      IsAttestationDeadline fork config genesisTimeMs slot deadline →
      computeEpochAtSlot preset slot = epoch →
      ∃ i, (x.cfg i).clock v = some deadline ∧ (x.cfg i).nodes v ≠ none ∧
        v ∉ (x.cfg i).crashed) :
    JustifiedTestAbove lw.st.state config root := by
  have window : 2 * preset.SLOTS_PER_EPOCH.toNat ≤ preset.SLOTS_PER_HISTORICAL_ROOT.toNat := by
    have := params.roots
    omega
  have justifiedLe := late_justified_le_root_direct x unforgeable noCut hclock hacts slots
    positive fits windows params ring anchorStore sound anchorSlot anchorBoundary anchorOk
    inHorizon roots agree selected pinned anchorTimeOk signLoAnchor signLoSince signRoom signed
    callTick callerKnown
    callerClock atSlot headOk
    inputs walk low high covers receiverTick receiverKnown receiverClock atTime ready tree descends
    strict rootFound currentOk isLate
  have forwardOf : ∀ v i (l : Local _ _ _), (x.cfg i).nodes v = some l →
      Store.ForwardReachable config anchorState anchorBlock l.st.state := fun v i l known =>
    (forwardReachable_direct x (fun _ => Store.ForwardReachable.anchor anchorStore) i v l
      known).1
  have callerBound : tu ≤ time := low.trans high
  have receiverBound : tw ≤ time := atTime ▸ high
  have reachedN := (forwardOf u n lu callerKnown).reachable
  have forwardK := forwardOf w (k + 1) lw receiverKnown
  have reachedK := forwardK.reachable
  have heldOf {s : Store preset fork} {a b : Root}
      (h : s.isAncestor ⟨a, .pending⟩ ⟨b, .pending⟩ = .ok true) :
      ∃ block, s.blocks[b]? = some block :=
    Store.held_of_isAncestor h
  -- The receiver's tick is taken at the real time of its reading.
  have receiverClock₀ : (x.cfg k).clock w = some tw :=
    ((x.step_at k).clock_eq (by rw [receiverTick]; intro _; simp)
      (by rw [receiverTick]; simp)).symm.trans receiverClock
  have receiverStamp : x.stamp (k + 1) ≤ time := by
    rw [(tick_at_real_time x hclock hacts receiverClock₀ receiverTick).1]
    exact_mod_cast receiverBound
  have inputsAt := inputs lu tu callerKnown callerClock
  -- The caller holds the root, the same block as the receiver.
  obtain ⟨callerBlock, rootFoundN⟩ := heldOf inputsAt.2.1
  have sameRoot := agree u w n (k + 1) lu lw tu tw callerKnown callerClock callerBound
    receiverKnown receiverClock receiverBound root callerBlock rootBlock rootFoundN rootFound
  rw [sameRoot] at rootFoundN
  have epochOk : lu.st.state.getCurrentStoreEpoch config =
      .ok (computeEpochAtSlot preset callSlot) := by
    simp [Store.getCurrentStoreEpoch, callSlotOk, bind, Except.bind, pure, Except.pure]
  have rootEpochOkN : lu.st.state.getBlockEpoch root =
      .ok (computeEpochAtSlot preset callSlot) := by
    simp [Store.getBlockEpoch, Store.block_ok_iff.mpr rootFoundN, sameEpoch, bind, Except.bind,
      pure, Except.pure]
  have callEpochs := inputsAt.2.2.2.2.2 _ epochOk
  have slotEpochNat (slot : Slot) :
      (computeEpochAtSlot preset slot).toNat = slot.toNat / preset.SLOTS_PER_EPOCH.toNat := by
    simp only [computeEpochAtSlot, UInt64.toNat_div]
  have lateNat : (computeEpochAtSlot preset callSlot).toNat + 1 <
      (computeEpochAtSlot preset current).toNat := by
    rw [← sameEpoch]
    exact isLate
  -- At an epoch's first slot, the root is of an earlier epoch.
  by_cases atBoundary : isStartSlotAtEpoch preset callSlot = .ok false
  swap
  · exfalso
    have startTrue : isStartSlotAtEpoch preset callSlot = .ok true := by
      rw [isStartSlotAtEpoch_eq] at atBoundary ⊢
      simpa using atBoundary
    exact inputsAt.2.2.2.2.1 callSlot _ _ callSlotOk startTrue epochOk rootEpochOkN rfl
  -- The call's slot and the next epoch's boundary start before the receiver's time.
  obtain ⟨callSlot', callBegin, callSlotOk', callBeginOk, atCall⟩ := id atSlot
  cases Except.ok.inj (callSlotOk'.symm.trans callSlotOk)
  have anchorClock : anchor.genesisTimeMs = genesisTimeMs :=
    (getForkchoiceStore_timeMs anchorStore).1.trans anchorGenesis
  have genesisK : lw.st.state.genesisTimeMs = genesisTimeMs := by
    obtain ⟨-, -, sameGenesis, -⟩ := clock_bounds_direct x w (k + 1) receiverKnown
    exact sameGenesis.trans anchorClock
  obtain ⟨currentBegin, currentBeginOk, currentBeginLe⟩ :=
    slotStart_le_clock genesisK currentOk (UInt64.le_refl _)
  rw [ready.1] at currentBeginLe
  have callLt : callSlot < current := UInt64.lt_iff_toNat_lt.mpr (Nat.lt_of_div_lt_div
    (c := preset.SLOTS_PER_EPOCH.toNat) (by rw [← slotEpochNat, ← slotEpochNat]; omega))
  have callBefore := fits.start_add_lt_of_lt slots callLt callBeginOk currentBeginOk
  have callBeforeT : tu < T := by omega
  obtain ⟨next, boundary, nextOk, boundaryOk, boundaryLt⟩ := exists_nextEpochStart_lt positive
      lateNat
  obtain ⟨begin, beginOk, -, -⟩ :=
    exists_timeAtSlotMs_of_le (UInt64.le_of_lt boundaryLt) currentBeginOk
  have beginBefore := fits.start_add_lt_of_lt slots boundaryLt beginOk currentBeginOk
  have beginLe : begin.toNat ≤ time := by omega
  -- The call is before the boundary, so its reading is too.
  have callBelow : callSlot < boundary := by
    have nextNat := (addChecked_ok_iff.mp nextOk).2
    have boundaryNat := (computeStartSlotAtEpoch_ok_iff.mp boundaryOk).2
    simp only [UInt64.toNat_one] at nextNat
    apply UInt64.lt_iff_toNat_lt.mpr
    rw [boundaryNat, nextNat, slotEpochNat, Nat.mul_comm]
    exact Nat.lt_mul_div_succ callSlot.toNat positive
  have tuBefore : tu < begin.toNat := by
    have := fits.start_add_lt_of_lt slots callBelow callBeginOk beginOk
    omega
  -- The first slot of the call's epoch, and its start, at most the call's reading.
  obtain ⟨epochStart, epochStartOk⟩ : ∃ s,
      computeStartSlotAtEpoch preset (computeEpochAtSlot preset callSlot) = .ok s := by
    have mulLe : (computeEpochAtSlot preset callSlot).toNat * preset.SLOTS_PER_EPOCH.toNat ≤
        callSlot.toNat := by
      rw [slotEpochNat]
      exact Nat.div_mul_le_self _ _
    have fitsWord := UInt64.toNat_lt callSlot
    refine ⟨UInt64.ofNat ((computeEpochAtSlot preset callSlot).toNat *
      preset.SLOTS_PER_EPOCH.toNat), computeStartSlotAtEpoch_ok_iff.mpr ⟨by omega, ?_⟩⟩
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  have epochStartLe : epochStart ≤ callSlot := by
    have startNat := (computeStartSlotAtEpoch_ok_iff.mp epochStartOk).2
    apply UInt64.le_iff_toNat_le.mpr
    rw [startNat, slotEpochNat]
    exact Nat.div_mul_le_self _ _
  obtain ⟨epochBegin, epochBeginOk, -, epochBeginLe⟩ :=
    exists_timeAtSlotMs_of_le epochStartLe callBeginOk
  have epochBeginNat := UInt64.le_iff_toNat_le.mp epochBeginLe
  have ordered : epochBegin.toNat ≤ time := by omega
  -- The record of the target check of the call's epoch.
  obtain ⟨readEpoch, readSlot, rootEpoch, startEpoch, readEpochOk, -, readRootOk, startEpochOk, -,
    branches⟩ := inputsAt.1
  cases Except.ok.inj (readEpochOk.symm.trans epochOk)
  cases Except.ok.inj (readRootOk.symm.trans rootEpochOkN)
  have record : ∃ q, q ≤ n ∧ ∃ (lq : Local _ _ _) (tq : ℕ) (origin : Root)
      (headQ : ForkChoiceNode), (x.cfg q).nodes u = some lq ∧ (x.cfg q).clock u = some tq ∧
      UpToDate config checks sources tq lq.st.view lq.st.state ∧
      (∃ slot begin, lq.st.state.getCurrentSlot config = .ok slot ∧
        computeTimeAtSlotMs config genesisTimeMs slot = .ok begin ∧ tq = begin.toNat) ∧
      lq.st.state.getCurrentStoreEpoch config = .ok (computeEpochAtSlot preset callSlot) ∧
      lq.st.state.getHead config = .ok headQ ∧
      lq.st.state.willCurrentTargetBeJustified config headQ.root = .ok true ∧
      lq.st.state.isAncestor ⟨headQ.root, .pending⟩ ⟨origin, .pending⟩ = .ok true ∧
      (∀ (epochStart : Slot) (epochBegin : UInt64),
        computeStartSlotAtEpoch preset (computeEpochAtSlot preset callSlot) = .ok epochStart →
        computeTimeAtSlotMs config genesisTimeMs epochStart = .ok epochBegin →
        0 + ΔW ≤ since ∧ since ≤ epochBegin.toNat ∧
          ReservedTargetVotes x since (since - ΔW) time margin u q headQ.root) ∧
      lu.st.state.getBlockEpoch origin = .ok (computeEpochAtSlot preset callSlot) ∧
      lu.st.state.isAncestor ⟨root, .pending⟩ ⟨origin, .pending⟩ = .ok true ∧
      HonestHeadsCover x 0 ΔW origin since tq (tu + 1) := by
    rcases branches with old | currentBranch
    · exact absurd rfl old.2.1
    by_cases sameStart : startEpoch = computeEpochAtSlot preset callSlot
    swap
    -- The call itself checked the target.
    · exact ⟨n, le_rfl, lu, tu, root, head, callerKnown, callerClock, upToDate, atSlot, epochOk,
        headOk, currentBranch.2.1 rfl sameStart, inputsAt.2.1,
        fun epochStart' epochBegin' startOk' beginOk' =>
          inputsAt.2.2.1 callSlot epochStart' epochBegin' callSlotOk atBoundary startOk' beginOk',
        rootEpochOkN, Store.isAncestor_self (node := ⟨root, .pending⟩) rootFoundN,
        fun t lo hi => covers t lo (by omega)⟩
    -- The start's record serves for the root above it.
    subst sameStart
    obtain ⟨q, qLe, origin, tq, clockQ, -, originEpoch, startAbove, arm, originCover⟩ :=
      inputsAt.2.2.2.1 _ epochOk startEpochOk lu callerKnown
    rcases arm with anchorOrigin | ⟨headQ, lq, knownQ, readyQ, epochQ, headQOk, checkQ,
      originBelow, countQ, atSlotQ⟩
    · exfalso
      obtain ⟨anchorKey, anchorHash, anchorKnown⟩ := reachedN.anchor_known
      obtain ⟨anchorRoot, rootHash, -, -, -, anchorFinal, -⟩ :=
        getForkchoiceStore_anchor anchorStore
      have sameKey := Except.ok.inj (anchorHash.symm.trans rootHash)
      subst sameKey
      simp only [anchorFinal] at anchorOrigin
      subst anchorOrigin
      simp only [Store.getBlockEpoch, Store.block_ok_iff.mpr anchorKnown, bind, Except.bind, pure,
        Except.pure, Except.ok.injEq] at originEpoch
      have after := callEpochs.2
      rw [← originEpoch, anchorSlot] at after
      exact absurd after (UInt64.lt_irrefl _)
    obtain ⟨originBlock, originFoundN⟩ := heldOf startAbove
    have startHead := startCovers tu le_rfl (by omega) u n lu tu head callerKnown callerClock rfl
      (fun m mn tickM none lm knownM clockM same sub =>
        ⟨formL_of_restartsBefore_at_call x hclock hacts callTick callerKnown callerClock
          callerRestarts m mn tickM none lm knownM clockM same sub,
          (callerRestartsAt _ epochOk next boundary begin nextOk boundaryOk beginOk).mono le_rfl
            tuBefore.le, ⟨oc, tc, callerOnline, callerStarted⟩,
          (callerUp _ epochOk next boundary begin nextOk boundaryOk beginOk).mono le_rfl
            tuBefore.le⟩) upToDate headOk
    rw [Store.isAncestor_getHead_root headOk] at startHead
    obtain ⟨startBlock, startFound⟩ := heldOf startHead
    obtain ⟨rootRead, startRead, rootReadOk, startReadOk, slotLt⟩ :=
      Store.slot_lt_of_mem_getAncestorRoots (member := root) walk (by simp) (by simp)
    rw [Store.block_ok_iff, rootFoundN, Option.some.injEq] at rootReadOk
    rw [Store.block_ok_iff, startFound, Option.some.injEq] at startReadOk
    rw [← rootReadOk, ← startReadOk] at slotLt
    -- Both are ancestors of the head, and the start is the earlier.
    have rootAboveStart := (Store.comparable_of_ancestors rootFoundN startFound inputsAt.2.1
      startHead).resolve_right fun startAbove => by
        obtain ⟨rootBlock', rootFound', le⟩ := Store.slot_le_of_isAncestor rootFoundN startAbove
        rw [startFound, Option.some.injEq] at rootFound'
        subst rootBlock'
        exact UInt64.lt_irrefl _ (UInt64.lt_of_lt_of_le slotLt le)
    exact ⟨q, qLe, lq, tq, origin, headQ, knownQ, clockQ, readyQ, atSlotQ, epochQ, headQOk,
      checkQ, originBelow, countQ, originEpoch, Store.isAncestor_trans startFound originFoundN
        rootAboveStart startAbove, originCover⟩
  obtain ⟨q, qLe, lq, tq, origin, headQ, knownQ, clockQ, readyQ, atSlotQ, epochQ, headQOk,
    checkQ, originBelow, countQ, originEpochN, rootAboveOrigin, originCover⟩ := record
  have qBound : tq ≤ time := (own_clock_mono x clockQ callerClock qLe).trans callerBound
  have forwardQ := forwardOf u q lq knownQ
  have reachedQ := forwardQ.reachable
  have sameQN := agree u u q n lq lu tq tu knownQ clockQ qBound callerKnown callerClock
    callerBound
  have sameQK := agree u w q (k + 1) lq lw tq tw knownQ clockQ qBound receiverKnown
    receiverClock receiverBound
  have sameNK := agree u w n (k + 1) lu lw tu tw callerKnown callerClock callerBound
    receiverKnown receiverClock receiverBound
  -- The reads of the record's call: its pulled-up state, its target and the target's state.
  obtain ⟨pulled, -, support, -, -, pulledOk, -, supportOk, -, -, -⟩ :=
    Store.willCurrentTargetBeJustified_eq_ok_true_iff.mp checkQ
  obtain ⟨target, targetOk⟩ : ∃ target,
      lq.st.state.getCurrentTarget config headQ.root = .ok target := by
    have score := supportOk
    unfold Store.computeHonestFfgSupportForCurrentTarget at score
    simp only [bind_ok_iff, mapError_ok_iff] at score
    obtain ⟨_, _, _, _, _, _, scoreValue, scoreOk, _⟩ := score
    unfold Store.getCurrentTargetScore at scoreOk
    obtain ⟨target, targetOk, _⟩ := bind_ok_iff.mp scoreOk
    exact ⟨target, targetOk⟩
  obtain ⟨tEpoch, tRoot, tEpochOk, tRead, targetEq⟩ := Store.getCurrentTarget_eq_ok_iff.mp targetOk
  have targetEpoch : target.epoch = computeEpochAtSlot preset callSlot := by
    rw [targetEq]
    exact Except.ok.inj (tEpochOk.symm.trans epochQ)
  have targetRead : lq.st.state.getCheckpointBlock headQ.root target.epoch = .ok target.root := by
    rw [targetEq]
    exact tRead
  have targetNat := congrArg UInt64.toNat targetEpoch
  obtain ⟨-, targetBlock, -, targetHeld, -, -⟩ :=
    Store.isAncestor_of_getCheckpointBlock targetRead
  obtain ⟨anc, ancStored, -⟩ := reachedQ.blockStatesFromParents targetHeld
  obtain ⟨fin, finRead, finAnchor, -⟩ :=
    Store.Reachable.finalizedState_of_blockState reachedQ sound anchorSlot params
      (roots u q lq tq knownQ clockQ qBound) ancStored
  obtain ⟨roomQ, sinceQ, reservedQ⟩ := countQ epochStart epochBegin epochStartOk epochBeginOk
  have count := reservedQ lq knownQ pulled anc fin target pulledOk targetOk ancStored finRead
    finAnchor
  -- The origin is the same block at the record's call, at the call and at the receiver.
  obtain ⟨originBlock, originHeldQ⟩ := heldOf originBelow
  have originHeldN := blocks_of_le_direct x qLe knownQ callerKnown originHeldQ
  have originEpochNat : computeEpochAtSlot preset originBlock.slot = target.epoch := by
    rw [targetEpoch]
    simpa [Store.getBlockEpoch, Store.block_ok_iff.mpr originHeldN, bind, Except.bind, pure,
      Except.pure] using originEpochN
  have originEpochQ : lq.st.state.getBlockEpoch origin = .ok target.epoch := by
    simp [Store.getBlockEpoch, Store.block_ok_iff.mpr originHeldQ, originEpochNat, bind,
      Except.bind, pure, Except.pure]
  have rootAboveOriginK := Store.isAncestor_of_same_blocks reachedK sameNK originHeldN
    (reachedN.anchorSlot_le (UInt64.le_of_eq anchorSlot) originHeldN) ⟨_, rootFound⟩
    rootAboveOrigin
  obtain ⟨originBlockK, originHeldK⟩ := heldOf rootAboveOriginK
  have sameOrigin := sameQK origin originBlock originBlockK originHeldQ originHeldK
  rw [← sameOrigin] at originHeldK
  -- The origin stays covered from the record's call through the next boundary.
  have coverage : HonestHeadsCover x 0 ΔW origin since tq (begin.toNat + 1) := by
    intro earlier lo hi a i l t hd known clock atI restartsI readyI hdOk
    by_cases early : earlier < tu + 1
    · exact originCover earlier lo early a i l t hd known clock atI restartsI readyI hdOk
    have iBound : t ≤ time := by omega
    have aboveRoot := covers earlier (by omega) (by omega) a i l t hd known clock atI restartsI
      readyI hdOk
    rw [Store.isAncestor_getHead_root hdOk] at aboveRoot ⊢
    obtain ⟨rootBlockI, rootHeldI⟩ := heldOf aboveRoot
    have copied := Store.isAncestor_of_same_blocks (forwardOf a i l known).reachable
      (agree u a n i lu l tu t callerKnown callerClock callerBound known clock iBound)
      originHeldN (reachedN.anchorSlot_le (UInt64.le_of_eq anchorSlot) originHeldN)
      ⟨_, rootHeldI⟩ rootAboveOrigin
    obtain ⟨originBlockI, originHeldI⟩ := heldOf copied
    exact Store.isAncestor_trans rootHeldI originHeldI aboveRoot copied
  -- The caller reads the same target, so the rollover read applies to it.
  have headAboveOrigin := Store.isAncestor_trans rootFoundN originHeldN
    inputsAt.2.1 rootAboveOrigin
  have targetN : lu.st.state.getCurrentTarget config head.root = .ok target :=
    Store.getCurrentTarget_eq_ok_iff.mpr ⟨target.epoch, target.root, targetEpoch ▸ epochOk,
      Store.getCheckpointBlock_of_shared_origin reachedQ reachedN anchorSlot sameQN
          targetRead originHeldQ
        originBelow originEpochNat headAboveOrigin, rfl⟩
  have nextOk' : addChecked target.epoch 1 = .ok next := targetEpoch ▸ nextOk
  have windowRead := rollover lu callerKnown target next boundary begin targetN nextOk'
    boundaryOk beginOk beginLe
  -- The record's call is entered by the call's tick, at the real time of the call's reading.
  have callStamp : x.stamp q ≤ (tu : ℝ) :=
    (x.stamp_mono qLe).trans (tick_at_real_time x hclock hacts callerClock callTick).2
  -- The count's window starts at the call epoch's first slot, by the record's call.
  have order : epochBegin.toNat ≤ tq := by
    obtain ⟨slotQ, beginQ, slotQOk, beginQOk, atQ⟩ := id atSlotQ
    have slotQEpoch : computeEpochAtSlot preset slotQ = computeEpochAtSlot preset callSlot := by
      simpa [Store.getCurrentStoreEpoch, slotQOk, bind, Except.bind, pure, Except.pure] using
        epochQ
    have startLe : epochStart ≤ slotQ := by
      have startNat := (computeStartSlotAtEpoch_ok_iff.mp epochStartOk).2
      apply UInt64.le_iff_toNat_le.mpr
      rw [startNat, ← slotQEpoch, slotEpochNat]
      exact Nat.div_mul_le_self _ _
    obtain ⟨epochBegin', epochBeginOk', -, epochBeginLe'⟩ :=
      exists_timeAtSlotMs_of_le startLe beginQOk
    rw [epochBeginOk, Except.ok.injEq] at epochBeginOk'
    subst epochBegin'
    have := UInt64.le_iff_toNat_le.mp epochBeginLe'
    omega
  -- The current-target step at the record's call names the honest voters of the target.
  obtain ⟨pulled', total, voters, pulledOk', totalOk, twoThirds, members⟩ :=
    (honestTargetVotes_signed_before_direct x hclock hacts slots (by omega)
      (fun gloas a i l t known clock le => (registries gloas a i l t known clock le).1) fits
      prompt votes windows fit roots anchorStore anchorSlot anchorBoundary knownQ clockQ readyQ
      atSlotQ headQOk checkQ (windowFirst := since) count (by omega) (sinceQ.trans order)
      (by simpa using roomQ) le_rfl targetOk originEpochQ originBelow nextOk' boundaryOk
      beginOk beginLe beginLe callStamp tuBefore coverage
      (rolloverUp _ epochOk next boundary begin nextOk boundaryOk beginOk)
      (rolloverRestarts _ epochOk next boundary begin nextOk boundaryOk beginOk) callerOnline
      callerStarted (callerUp _ epochOk next boundary begin nextOk boundaryOk beginOk)
      (callerRestartsAt _ epochOk next boundary begin nextOk boundaryOk beginOk) windowRead
      (fun v honest slot index deadline duty deadlineOk epochEq =>
        dutiesUp _ epochOk epochStart epochBegin epochStartOk epochBeginOk v
          (UpHonest.mono honest (by omega) le_rfl) slot index deadline duty deadlineOk
          (epochEq.trans targetEpoch))).resolve_right
      (not_honestCollision_of_agree_direct agree)
  cases Except.ok.inj (pulledOk'.symm.trans pulledOk)
  -- Assumption 3: a seed above the root carries the voters' target votes.
  have receiverEpochOk : lw.st.state.getCurrentStoreEpoch config =
      .ok (computeEpochAtSlot preset current) := by
    simp [Store.getCurrentStoreEpoch, currentOk, bind, Except.bind, pure, Except.pure]
  have rootEpochK : lw.st.state.getBlockEpoch root = .ok target.epoch := by
    simp [Store.getBlockEpoch, Store.block_ok_iff.mpr rootFound, sameEpoch, targetEpoch, bind,
      Except.bind, pure, Except.pure]
  have rootReadK := Store.getCheckpointBlock_of_shared_origin reachedQ reachedK anchorSlot sameQK
      targetRead
    originHeldQ originBelow originEpochNat rootAboveOriginK
  obtain ⟨seed, seedBlock, seedState, seedHeld, seedStored, seedAbove, seedLower, seedUpper,
      seedRead, seedVotes⟩ :=
    (included u q n lq lu tq tu qLe knownQ clockQ callerKnown callerClock callerBound headQ
      pulled total target voters headQOk pulledOk targetOk totalOk (targetEpoch ▸ epochQ)
      (targetEpoch ▸ epochOk) (by omega) next boundary begin nextOk' boundaryOk beginOk
      epochStart epochBegin (targetEpoch ▸ epochStartOk) epochBeginOk
      (fun v hv => ⟨UpHonest.mono (members v hv).1 (by omega) le_rfl, (members v hv).2.2⟩)
      w (k + 1) lw tw
      (computeEpochAtSlot preset current) receiverKnown receiverClock receiverBound (by omega)
      ready receiverEpochOk (by omega) root target.epoch rootEpochK (UInt64.le_refl _) rootReadK
      (by rw [atTime]; exact covers)).resolve_right (not_honestCollision_of_agree_direct agree)
  have seedSlot := reachedK.blockState_slot_eq anchorSlot seedHeld seedStored
  have seedEpochEq : getCurrentEpoch seedState = computeEpochAtSlot preset seedBlock.slot := by
    simp only [getCurrentEpoch, seedSlot]
  have seedLowerNat := UInt64.le_iff_toNat_le.mp seedLower
  have seedLate : computeEpochAtSlot preset seedBlock.slot < computeEpochAtSlot preset current :=
    UInt64.lt_iff_toNat_lt.mpr (by omega)
  have receiverHorizon := inHorizon w (k + 1) lw tw receiverKnown receiverClock receiverBound _
    receiverEpochOk
  have aboveOriginOf {P : Root}
      (above : lw.st.state.isAncestor ⟨P, .pending⟩ ⟨seed, .pending⟩ = .ok true) :
      lw.st.state.isAncestor ⟨P, .pending⟩ ⟨origin, .pending⟩ = .ok true :=
    Store.isAncestor_trans seedHeld originHeldK above
      (Store.isAncestor_trans rootFound originHeldK seedAbove rootAboveOriginK)
  -- The voters are active at the target epoch in each state above the seed.
  have active : ∀ (P : Root) (Ps : BeaconState preset fork),
      lw.st.state.blockStates[P]? = some Ps →
      lw.st.state.isAncestor ⟨P, .pending⟩ ⟨seed, .pending⟩ = .ok true →
      ∀ v ∈ voters, v ∈ getActiveValidatorIndices Ps target.epoch := by
    intro P Ps stored above v member
    have eq := active_eq_of_common_origin_direct x anchorStore anchorSlot knownQ receiverKnown
      sameQK originHeldQ originHeldK pulledOk (Store.blockState_ok_iff.mpr stored)
      originBelow (aboveOriginOf above)
    rw [originEpochNat] at eq
    have pulledEpoch := forwardQ.pulledUpHeadState_epoch positive epochQ pulledOk
    have act := (members v member).2.1
    simp only [activeVoters, List.mem_toFinset, pulledEpoch] at act
    rw [← eq, targetEpoch]
    exact act
  -- A counted state above the seed weighs the voters at two thirds, unslashed.
  have quorum : ∀ (P : Root) (Ps W : BeaconState preset fork) (totalW : Gwei),
      lw.st.state.blockStates[P]? = some Ps →
      lw.st.state.isAncestor ⟨P, .pending⟩ ⟨seed, .pending⟩ = .ok true →
      CountedState lw.st.state config W →
      (W = Ps ∨ ∃ slot, processSlots config checks Ps slot = .ok W) →
      getCurrentEpoch W = getCurrentEpoch seedState →
      getTotalActiveBalance W = .ok totalW →
      2 * totalW.toNat ≤ 3 * stake (fun v => balanceAt W v.toNat) voters ∧
        ∀ v ∈ voters, (slashedFlagAt W v.toNat).getD false = false := by
    intro P Ps W totalW stored above counted shape epochW totalWOk
    -- Each voter is up and honest through the receiver's step, at most the horizon.
    have clean : ∀ v ∈ voters, (slashedFlagAt W v.toNat).getD false = false := fun v member =>
      unslashed w (k + 1) lw tw W receiverKnown receiverClock receiverBound counted v
        (UpHonest.not_adv (members v member).1 (by omega) receiverStamp)
    have checkRead := Store.getCheckpointBlock_of_shared_origin reachedQ reachedK anchorSlot
        sameQK targetRead
      originHeldQ originBelow originEpochNat (aboveOriginOf above)
    have epochWEq : getCurrentEpoch W = computeEpochAtSlot preset seedBlock.slot :=
      epochW.trans seedEpochEq
    have drifted := (drift u q lq tq headQ.root pulled anc target knownQ clockQ qBound pulledOk
      targetOk ancStored w (k + 1) lw tw P Ps W receiverKnown receiverClock receiverBound stored
      checkRead shape (by rw [epochWEq]; exact seedLower) (by rw [epochWEq]; omega)
      (UInt64.le_trans (by rw [epochWEq]; exact UInt64.le_of_lt seedLate) receiverHorizon)
      voters totalW total (fun v member => ⟨(members v member).2.1, clean v member⟩) totalWOk
      totalOk).resolve_right (not_honestCollision_of_agree_direct agree)
    have reserveLe := quorumReserve_le_pinReserve config pulled anc fin
    exact ⟨by omega, clean⟩
  have sourceLower := fun tip source above read =>
    includedVotes_votingSource_ge reachedK sound anchorSlot positive window (by omega)
        seedHeld
      seedStored
      (by rw [targetEpoch]; exact callEpochs.1) (by rw [targetEpoch]; exact callEpochs.2)
      seedLower seedUpper seedRead receiverEpochOk seedLate seedVotes active quorum tip source above
      read
  -- Every leaf above the seed votes from the receiver's justified epoch.
  refine ⟨seed, seedBlock, seedHeld, seedAbove, ?_⟩
  intro tip source epoch tipAbove _ sourceOk
  have lower := sourceLower tip source tipAbove sourceOk
  have anchorLower : getCurrentEpoch anchorState ≤ lw.st.state.justifiedCheckpoint.epoch := by
    obtain ⟨_, _, _, _, justified, _⟩ := getForkchoiceStore_anchor anchorStore
    obtain ⟨m, le, l₀, firstKnown, first⟩ := exists_start_of_nodes x (k + 1) w lw receiverKnown
    have lowerJ := (checkpointsAdvance_of_le_direct x w le firstKnown receiverKnown).1.epoch_le
    rw [first] at lowerJ
    simp only [justified] at lowerJ
    exact lowerJ
  have upper := forwardK.votingSource_le_justified sound positive slots anchorLower sourceOk
  have jLe : lw.st.state.justifiedCheckpoint.epoch ≤ target.epoch := by
    rw [targetEpoch, ← sameEpoch]
    exact justifiedLe
  have sourceEq : source.epoch = lw.st.state.justifiedCheckpoint.epoch :=
    UInt64.le_antisymm upper (UInt64.le_trans jLe lower)
  exact .inr (.inl sourceEq)


/-! ## The root in the filtered tree -/

open Framework.RealStsMulticastMultisetLog in
/-- An up-to-date honest receiver passes the justified test above the root.

The call is at a tick of the caller, and the receiver is read right after a tick of its own.

The network delivers relayed blocks, and one clock is shared by all.

Counted voters are up at their duties of the epoch, and the caller at the next epoch's start. -/
private theorem receiver_source_above_root_direct
    (x : Exec (honestNode config checks sources anchorState anchorBlock assignment genesisTimeMs
      anchor))
    (unforgeable : UnforgeableOnRun x) (noCut : NoCrashDuring x.toObservedRun)
    (hclock : ClockAtTime x.toObservedRun) (hacts : ActsWithinSkew 0 x.toObservedRun)
    {Δ ΔW ΔR time T : ℕ} {anchorEpoch horizon : Epoch} {margin : ℕ} (pos : 0 < Δ)
    (delivery : Delivery x 0 Δ ΔW) (relays : RelaysWithin IsBlockOrEnvelope ΔR x)
    (slots : 0 < config.SLOT_DURATION_MS) (positive : 0 < preset.SLOTS_PER_EPOCH.toNat)
    (registries : .glamsterdam ≤ fork → HonestRegistriesWithinLimit x time)
    (admitted : BlocksAdmitted x 0 (ΔR + Δ) time)
    (fits : DelayFits fork config genesisTimeMs (ΔR + Δ)) (prompt : Prompt x time)
    (votes : ValidatedDutyVotes x time) (windows : AssignmentWindowAgreement x time)
    (fit : config.CommitteeWindowsFit preset) (params : DirectSafety.Parameters preset)
    (ring : preset.MIN_SEED_LOOKAHEAD.toNat + 3 < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    (anchorStore : getForkchoiceStore config anchorState anchorBlock = .ok anchor)
    (sound : Invariant anchorState) (anchorSlot : anchorBlock.slot = anchorState.slot)
    (anchorBoundary : isStartSlotAtEpoch preset anchorBlock.slot = .ok true)
    (anchorOk : anchor.justifiedCheckpoint.epoch = anchorEpoch)
    (inHorizon : HonestStoreEpochsBounded x horizon time)
    (roots : HeldBlockStateRootsNonzero x time) (anchorParent : AnchorParentAbsent x time)
    (agree : ∀ a b i j la lb ta tb, (x.cfg i).nodes a = some la → (x.cfg i).clock a = some ta →
      ta ≤ time → (x.cfg j).nodes b = some lb → (x.cfg j).clock b = some tb → tb ≤ time →
      ∀ (r : Root) (left right : BeaconBlock preset fork),
      la.st.state.blocks[r]? = some left → lb.st.state.blocks[r]? = some right → left = right)
    (selected : SelectedCheckpointsAgree x horizon time)
    (pinned : JustifiedPinned x anchorEpoch margin 0 time)
    {anchorTime : UInt64}
    (anchorTimeOk : computeTimeAtSlotMs config genesisTimeMs anchorBlock.slot = .ok anchorTime)
    {since signLo : ℕ} (signLoAnchor : signLo ≤ anchorTime.toNat) (signLoSince : signLo ≤ since)
    (signRoom : ΔW ≤ signLo)
    (signed : JustifiedHonestlySigned x anchorEpoch (signLo - ΔW) since 0 time)
    (drift : QuorumDriftWithin x horizon time) (unslashed : HonestCountedStatesUnslashed x time)
    (anchorGenesis : secondsToMilliseconds anchorState.genesisTime = genesisTimeMs)
    (included : TargetIncluded x 0 ΔW since time)
    (heldReads : ∀ a b i j la lb ta tb, (x.cfg i).nodes a = some la →
      (x.cfg i).clock a = some ta → ta ≤ time → (x.cfg j).nodes b = some lb →
      (x.cfg j).clock b = some tb → tb ≤ time → ∀ (r : Root) (st : BeaconState preset fork),
      lb.st.state.blockStates[r]? = some st →
      getCurrentEpoch anchorState < st.currentJustifiedCheckpoint.epoch →
      la.st.state.finalizedCheckpoint.epoch ≤ st.currentJustifiedCheckpoint.epoch →
      lb.st.state.getCheckpointBlock st.currentJustifiedCheckpoint.root
        la.st.state.finalizedCheckpoint.epoch = .ok la.st.state.finalizedCheckpoint.root)
    {u : ValidatorIndex} {n : ℕ} (callTick : x.lbl n = .tick u) {lu : Local _ _ _}
    (callerKnown : (x.cfg n).nodes u = some lu) {tu : ℕ}
    (callerClock : (x.cfg n).clock u = some tu)
    (callerRestarts : RestartsBefore x 0 ΔW n u)
    (upToDate : UpToDate config checks sources tu lu.st.view lu.st.state)
    (atSlot : ∃ slot begin, lu.st.state.getCurrentSlot config = .ok slot ∧
      computeTimeAtSlotMs config genesisTimeMs slot = .ok begin ∧ tu = begin.toNat)
    {fcr : FastConfirmationStore} {head : ForkChoiceNode} {start root : Root}
    {chain later : List Root}
    (headOk : lu.st.state.getHead config = .ok head)
    (rollover : CallRolloverRead x u n head.root time)
    (inputs : CallCheckpointInputs x 0 ΔW since margin anchor.finalizedCheckpoint.root u n fcr head
      start root time)
    (walk : lu.st.state.getAncestorRoots head.root start = .ok (chain ++ root :: later))
    (realized : AcceptedRealizedRecent lu.st.state (chain ++ [root]))
    (realizedHead : AcceptedRealizedHead lu.st.state config head.root (chain ++ [root]))
    (low : tu ≤ T) (high : T ≤ time)
    (startCovers : HonestHeadsCover x 0 ΔW start since tu (time + 1))
    (covers : HonestHeadsCover x 0 ΔW root since tu T) {w : ValidatorIndex} {k : ℕ}
    (receiverTick : x.lbl k = .tick w) (receiverRestarts : RestartsBefore x 0 ΔW k w)
    {lw : Local _ _ _}
    (receiverKnown : (x.cfg (k + 1)).nodes w = some lw) {tw : ℕ}
    (receiverClock : (x.cfg (k + 1)).clock w = some tw) {nodes : List ForkChoiceNode}
    (atTime : tw = T)
    (ready : UpToDate config checks sources tw lw.st.view lw.st.state)
    (tree : lw.st.state.getFilteredNodeTree config = .ok nodes)
    (descends : lw.st.state.isAncestor ⟨root, .pending⟩
      ⟨lw.st.state.justifiedCheckpoint.root, .pending⟩ = .ok true)
    (strict : root ≠ lw.st.state.justifiedCheckpoint.root)
    -- The caller is up at a step where its clock reads the start of the epoch after the call's.
    (rolloverUp : ∀ epoch, lu.st.state.getCurrentStoreEpoch config = .ok epoch →
      ∀ (next : Epoch) (first : Slot) (begin : UInt64), addChecked epoch 1 = .ok next →
      computeStartSlotAtEpoch preset next = .ok first →
      computeTimeAtSlotMs config genesisTimeMs first = .ok begin →
      ∃ i, (x.cfg i).clock u = some begin.toNat ∧ (x.cfg i).nodes u ≠ none ∧
        u ∉ (x.cfg i).crashed)
    -- The caller restarted long enough before each of its ticks reading that start.
    (rolloverRestarts : ∀ epoch, lu.st.state.getCurrentStoreEpoch config = .ok epoch →
      ∀ (next : Epoch) (first : Slot) (begin : UInt64), addChecked epoch 1 = .ok next →
      computeStartSlotAtEpoch preset next = .ok first →
      computeTimeAtSlotMs config genesisTimeMs first = .ok begin →
      ∀ m, x.lbl m = .tick u → (x.cfg (m + 1)).clock u = some begin.toNat →
        RestartsBefore x 0 ΔW m u)
    -- The caller came online by `since`, and is up at each slot start after it, up to that start.
    {oc tc : ℕ} (callerOnline : ComesOnlineAt x u oc tc) (callerStarted : tc ≤ since)
    (callerUp : ∀ epoch, lu.st.state.getCurrentStoreEpoch config = .ok epoch →
      ∀ (next : Epoch) (first : Slot) (begin : UInt64), addChecked epoch 1 = .ok next →
      computeStartSlotAtEpoch preset next = .ok first →
      computeTimeAtSlotMs config genesisTimeMs first = .ok begin →
      UpAtSlotStarts x u since begin.toNat)
    -- It is restarted long enough before its ticks at those slot starts.
    (callerRestartsAt : ∀ epoch, lu.st.state.getCurrentStoreEpoch config = .ok epoch →
      ∀ (next : Epoch) (first : Slot) (begin : UInt64), addChecked epoch 1 = .ok next →
      computeStartSlotAtEpoch preset next = .ok first →
      computeTimeAtSlotMs config genesisTimeMs first = .ok begin →
      RestartsFromSlots x 0 ΔW u since begin.toNat)
    -- A validator up and honest from the call epoch's first slot is up at its duties there.
    (dutiesUp : ∀ epoch, lu.st.state.getCurrentStoreEpoch config = .ok epoch →
      ∀ (epochStart : Slot) (epochBegin : UInt64),
      computeStartSlotAtEpoch preset epoch = .ok epochStart →
      computeTimeAtSlotMs config genesisTimeMs epochStart = .ok epochBegin →
      ∀ v ∈ UpHonest x (epochBegin.toNat - ΔW) time, ∀ slot index deadline,
      assignment.committee v slot = some index →
      IsAttestationDeadline fork config genesisTimeMs slot deadline →
      computeEpochAtSlot preset slot = epoch →
      ∃ i, (x.cfg i).clock v = some deadline ∧ (x.cfg i).nodes v ≠ none ∧
        v ∉ (x.cfg i).crashed) :
    JustifiedTestAbove lw.st.state config root := by
  have forwardOf : ∀ v i (l : Local _ _ _), (x.cfg i).nodes v = some l →
      Store.ForwardReachable config anchorState anchorBlock l.st.state := fun v i l known =>
    (forwardReachable_direct x (fun _ => Store.ForwardReachable.anchor anchorStore) i v l
      known).1
  obtain ⟨justifiedBlock, justifiedFound⟩ := Store.filterNodeTree_known tree
  obtain ⟨rootBlock, rootFound, -⟩ := Store.slot_le_of_isAncestor justifiedFound descends
  obtain ⟨current, currentOk, -, -⟩ :=
    (forwardOf w (k + 1) lw receiverKnown).slots_le_current slots (UInt64.le_of_eq anchorSlot)
  by_cases isEarly : (computeEpochAtSlot preset current).toNat ≤
      (computeEpochAtSlot preset rootBlock.slot).toNat + 1
  · exact early_receiver_source_direct x anchorStore sound anchorSlot agree callerKnown
      callerClock realized low high receiverKnown receiverClock atTime rootFound currentOk isEarly
  have isLate := Nat.lt_of_not_ge isEarly
  obtain ⟨callSlot, -, callSlotOk, -, -⟩ := id atSlot
  -- The caller holds the root, the same block, at or before its current slot.
  obtain ⟨callerBlock, callerFound⟩ := Store.held_of_isAncestor (inputs lu tu callerKnown
    callerClock).2.1
  have same := agree u w n (k + 1) lu lw tu tw callerKnown callerClock (low.trans high)
    receiverKnown receiverClock (atTime ▸ high) root callerBlock rootBlock callerFound rootFound
  subst same
  obtain ⟨readSlot, readSlotOk, blocksBelow, -⟩ :=
    (forwardOf u n lu callerKnown).slots_le_current slots (UInt64.le_of_eq anchorSlot)
  have slotEq := Except.ok.inj (readSlotOk.symm.trans callSlotOk)
  subst slotEq
  have below := Nat.div_le_div_right (c := preset.SLOTS_PER_EPOCH.toNat)
    (UInt64.le_iff_toNat_le.mp (blocksBelow root callerBlock callerFound))
  rcases Nat.lt_or_eq_of_le below with lt | eq
  · exact late_previous_receiver_source_direct x unforgeable noCut hclock hacts pos delivery
      relays slots positive admitted fits windows params ring anchorStore sound anchorSlot
      anchorBoundary anchorOk inHorizon roots anchorParent agree selected pinned anchorTimeOk
      signLoAnchor signLoSince signRoom signed
      anchorGenesis heldReads callTick callerKnown callerClock atSlot headOk inputs walk realized
      realizedHead low high covers receiverTick receiverRestarts receiverKnown receiverClock
      atTime ready tree descends strict rootFound currentOk readSlotOk
      (UInt64.lt_iff_toNat_lt.mpr (by simpa only [computeEpochAtSlot, UInt64.toNat_div] using lt))
      isLate
  · exact late_current_receiver_source_direct x unforgeable noCut hclock hacts slots positive
      registries fits prompt votes windows fit params ring anchorStore sound anchorSlot
      anchorBoundary anchorOk inHorizon roots agree selected pinned anchorTimeOk signLoAnchor
      signLoSince signRoom signed
      drift unslashed
      anchorGenesis included callTick callerKnown callerClock callerRestarts upToDate atSlot headOk
      rollover
      inputs walk low high startCovers covers receiverTick receiverKnown receiverClock atTime
      ready tree descends strict rootFound currentOk readSlotOk
      (UInt64.toNat_inj.mp (by simpa only [computeEpochAtSlot, UInt64.toNat_div] using eq))
      isLate rolloverUp rolloverRestarts callerOnline callerStarted callerUp callerRestartsAt
      dutiesUp

open Framework.RealStsMulticastMultisetLog in
/-- The root is in the receiver's filtered tree, given the finality reads of held states.

A viable leaf above the block of the justified test keeps the root in the tree.

The call is at a tick of the caller, and the receiver is read right after a tick of its own.

Counted voters are up at their duties of the epoch, and the caller at the next epoch's start. -/
private theorem root_mem_filtered_of_reads_direct
    (x : Exec (honestNode config checks sources anchorState anchorBlock assignment genesisTimeMs
      anchor))
    (unforgeable : UnforgeableOnRun x) (noCut : NoCrashDuring x.toObservedRun)
    (hclock : ClockAtTime x.toObservedRun) (hacts : ActsWithinSkew 0 x.toObservedRun)
    {Δ ΔW ΔR time T : ℕ} {anchorEpoch horizon : Epoch} {margin : ℕ} (pos : 0 < Δ)
    (delivery : Delivery x 0 Δ ΔW) (relays : RelaysWithin IsBlockOrEnvelope ΔR x)
    (slots : 0 < config.SLOT_DURATION_MS) (positive : 0 < preset.SLOTS_PER_EPOCH.toNat)
    (registries : .glamsterdam ≤ fork → HonestRegistriesWithinLimit x time)
    (admitted : BlocksAdmitted x 0 (ΔR + Δ) time)
    (fits : DelayFits fork config genesisTimeMs (ΔR + Δ)) (prompt : Prompt x time)
    (votes : ValidatedDutyVotes x time) (windows : AssignmentWindowAgreement x time)
    (fit : config.CommitteeWindowsFit preset) (params : DirectSafety.Parameters preset)
    (ring : preset.MIN_SEED_LOOKAHEAD.toNat + 3 < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    (anchorStore : getForkchoiceStore config anchorState anchorBlock = .ok anchor)
    (sound : Invariant anchorState) (anchorSlot : anchorBlock.slot = anchorState.slot)
    (anchorBoundary : isStartSlotAtEpoch preset anchorBlock.slot = .ok true)
    (anchorOk : anchor.justifiedCheckpoint.epoch = anchorEpoch)
    (inHorizon : HonestStoreEpochsBounded x horizon time)
    (roots : HeldBlockStateRootsNonzero x time) (anchorParent : AnchorParentAbsent x time)
    (agree : ∀ a b i j la lb ta tb, (x.cfg i).nodes a = some la → (x.cfg i).clock a = some ta →
      ta ≤ time → (x.cfg j).nodes b = some lb → (x.cfg j).clock b = some tb → tb ≤ time →
      ∀ (r : Root) (left right : BeaconBlock preset fork),
      la.st.state.blocks[r]? = some left → lb.st.state.blocks[r]? = some right → left = right)
    (selected : SelectedCheckpointsAgree x horizon time)
    (pinned : JustifiedPinned x anchorEpoch margin 0 time)
    {anchorTime : UInt64}
    (anchorTimeOk : computeTimeAtSlotMs config genesisTimeMs anchorBlock.slot = .ok anchorTime)
    {since signLo : ℕ} (signLoAnchor : signLo ≤ anchorTime.toNat) (signLoSince : signLo ≤ since)
    (signRoom : ΔW ≤ signLo)
    (signed : JustifiedHonestlySigned x anchorEpoch (signLo - ΔW) since 0 time)
    (drift : QuorumDriftWithin x horizon time) (unslashed : HonestCountedStatesUnslashed x time)
    (anchorGenesis : secondsToMilliseconds anchorState.genesisTime = genesisTimeMs)
    (included : TargetIncluded x 0 ΔW since time)
    (heldReads : ∀ a b i j la lb ta tb, (x.cfg i).nodes a = some la →
      (x.cfg i).clock a = some ta → ta ≤ time → (x.cfg j).nodes b = some lb →
      (x.cfg j).clock b = some tb → tb ≤ time → ∀ (r : Root) (st : BeaconState preset fork),
      lb.st.state.blockStates[r]? = some st →
      getCurrentEpoch anchorState < st.currentJustifiedCheckpoint.epoch →
      la.st.state.finalizedCheckpoint.epoch ≤ st.currentJustifiedCheckpoint.epoch →
      lb.st.state.getCheckpointBlock st.currentJustifiedCheckpoint.root
        la.st.state.finalizedCheckpoint.epoch = .ok la.st.state.finalizedCheckpoint.root)
    {u : ValidatorIndex} {n : ℕ} (callTick : x.lbl n = .tick u) {lu : Local _ _ _}
    (callerKnown : (x.cfg n).nodes u = some lu) {tu : ℕ}
    (callerClock : (x.cfg n).clock u = some tu)
    (callerRestarts : RestartsBefore x 0 ΔW n u)
    (upToDate : UpToDate config checks sources tu lu.st.view lu.st.state)
    (atSlot : ∃ slot begin, lu.st.state.getCurrentSlot config = .ok slot ∧
      computeTimeAtSlotMs config genesisTimeMs slot = .ok begin ∧ tu = begin.toNat)
    {fcr : FastConfirmationStore} {head : ForkChoiceNode} {start root : Root}
    {chain later : List Root}
    (headOk : lu.st.state.getHead config = .ok head)
    (rollover : CallRolloverRead x u n head.root time)
    (inputs : CallCheckpointInputs x 0 ΔW since margin anchor.finalizedCheckpoint.root u n fcr head
      start root time)
    (walk : lu.st.state.getAncestorRoots head.root start = .ok (chain ++ root :: later))
    (realized : AcceptedRealizedRecent lu.st.state (chain ++ [root]))
    (realizedHead : AcceptedRealizedHead lu.st.state config head.root (chain ++ [root]))
    (low : tu ≤ T) (high : T ≤ time)
    (startCovers : HonestHeadsCover x 0 ΔW start since tu (time + 1))
    (covers : HonestHeadsCover x 0 ΔW root since tu T) {w : ValidatorIndex} {k : ℕ}
    (receiverTick : x.lbl k = .tick w) (receiverRestarts : RestartsBefore x 0 ΔW k w)
    {lw : Local _ _ _}
    (receiverKnown : (x.cfg (k + 1)).nodes w = some lw) {tw : ℕ}
    (receiverClock : (x.cfg (k + 1)).clock w = some tw) {nodes : List ForkChoiceNode}
    (atTime : tw = T)
    (ready : UpToDate config checks sources tw lw.st.view lw.st.state)
    (tree : lw.st.state.getFilteredNodeTree config = .ok nodes)
    (descends : lw.st.state.isAncestor ⟨root, .pending⟩
      ⟨lw.st.state.justifiedCheckpoint.root, .pending⟩ = .ok true)
    (strict : root ≠ lw.st.state.justifiedCheckpoint.root)
    -- The caller is up at a step where its clock reads the start of the epoch after the call's.
    (rolloverUp : ∀ epoch, lu.st.state.getCurrentStoreEpoch config = .ok epoch →
      ∀ (next : Epoch) (first : Slot) (begin : UInt64), addChecked epoch 1 = .ok next →
      computeStartSlotAtEpoch preset next = .ok first →
      computeTimeAtSlotMs config genesisTimeMs first = .ok begin →
      ∃ i, (x.cfg i).clock u = some begin.toNat ∧ (x.cfg i).nodes u ≠ none ∧
        u ∉ (x.cfg i).crashed)
    -- The caller restarted long enough before each of its ticks reading that start.
    (rolloverRestarts : ∀ epoch, lu.st.state.getCurrentStoreEpoch config = .ok epoch →
      ∀ (next : Epoch) (first : Slot) (begin : UInt64), addChecked epoch 1 = .ok next →
      computeStartSlotAtEpoch preset next = .ok first →
      computeTimeAtSlotMs config genesisTimeMs first = .ok begin →
      ∀ m, x.lbl m = .tick u → (x.cfg (m + 1)).clock u = some begin.toNat →
        RestartsBefore x 0 ΔW m u)
    -- The caller came online by `since`, and is up at each slot start after it, up to that start.
    {oc tc : ℕ} (callerOnline : ComesOnlineAt x u oc tc) (callerStarted : tc ≤ since)
    (callerUp : ∀ epoch, lu.st.state.getCurrentStoreEpoch config = .ok epoch →
      ∀ (next : Epoch) (first : Slot) (begin : UInt64), addChecked epoch 1 = .ok next →
      computeStartSlotAtEpoch preset next = .ok first →
      computeTimeAtSlotMs config genesisTimeMs first = .ok begin →
      UpAtSlotStarts x u since begin.toNat)
    -- It is restarted long enough before its ticks at those slot starts.
    (callerRestartsAt : ∀ epoch, lu.st.state.getCurrentStoreEpoch config = .ok epoch →
      ∀ (next : Epoch) (first : Slot) (begin : UInt64), addChecked epoch 1 = .ok next →
      computeStartSlotAtEpoch preset next = .ok first →
      computeTimeAtSlotMs config genesisTimeMs first = .ok begin →
      RestartsFromSlots x 0 ΔW u since begin.toNat)
    -- A validator up and honest from the call epoch's first slot is up at its duties there.
    (dutiesUp : ∀ epoch, lu.st.state.getCurrentStoreEpoch config = .ok epoch →
      ∀ (epochStart : Slot) (epochBegin : UInt64),
      computeStartSlotAtEpoch preset epoch = .ok epochStart →
      computeTimeAtSlotMs config genesisTimeMs epochStart = .ok epochBegin →
      ∀ v ∈ UpHonest x (epochBegin.toNat - ΔW) time, ∀ slot index deadline,
      assignment.committee v slot = some index →
      IsAttestationDeadline fork config genesisTimeMs slot deadline →
      computeEpochAtSlot preset slot = epoch →
      ∃ i, (x.cfg i).clock v = some deadline ∧ (x.cfg i).nodes v ≠ none ∧
        v ∉ (x.cfg i).crashed) :
    (⟨root, .pending⟩ : ForkChoiceNode) ∈ nodes := by
  have src := receiver_source_above_root_direct x unforgeable noCut hclock hacts pos delivery
    relays slots positive registries admitted fits prompt votes windows fit params ring
    anchorStore sound anchorSlot anchorBoundary anchorOk inHorizon roots anchorParent agree
    selected pinned anchorTimeOk signLoAnchor signLoSince signRoom signed drift unslashed
    anchorGenesis included heldReads
    callTick callerKnown
    callerClock callerRestarts upToDate atSlot headOk rollover inputs walk realized realizedHead
    low high
    startCovers covers receiverTick receiverRestarts receiverKnown receiverClock atTime ready tree
    descends strict rolloverUp rolloverRestarts callerOnline callerStarted callerUp
    callerRestartsAt dutiesUp
  obtain ⟨top, topBlock, topFound, topAbove, sourceOk⟩ := src
  have reached := (reachable_direct x (fun _ => Store.Reachable.anchor anchorStore) (k + 1) w lw
    receiverKnown).1
  have receiverBound : tw ≤ time := atTime ▸ high
  have absent := anchorParent w (k + 1) lw tw receiverKnown receiverClock receiverBound
  have lower := reached.parentsBelow (UInt64.le_of_eq anchorSlot) absent
  obtain ⟨justifiedBlock, justifiedFound⟩ := Store.filterNodeTree_known tree
  obtain ⟨rootBlock, rootFound, -⟩ := Store.slot_le_of_isAncestor justifiedFound descends
  have rootPath := (Store.isAncestor_iff (lower := lower) justifiedFound rfl
    descends).mp rfl
  have topPath := (Store.isAncestor_iff (lower := lower) rootFound rfl topAbove).mp rfl
  obtain ⟨leaf, leafBlock, leafFound, leafPath, ⟨verdict, read⟩, member⟩ :=
    Store.exists_leaf_above_mem_filterNodeTree (lower := lower)
      (fun gloas => reached.fullParentsVerified absent gloas) rootFound topFound rootPath topPath
      tree
  have leafTop := Store.isAncestor_of_blockTree_ancestor leafFound topFound
    leafPath
  have leafRoot := Store.isAncestor_of_blockTree_ancestor leafFound rootFound
    (topPath.trans leafPath)
  have reads := read
  unfold Store.isViableLeaf at reads
  obtain ⟨epoch, epochOk, reads⟩ := bind_ok_iff.mp reads
  obtain ⟨voting, votingOk, -⟩ := bind_ok_iff.mp reads
  apply member
  rw [read, Store.isViableLeaf_eq_true read epochOk votingOk (sourceOk leaf voting epoch leafTop
      epochOk votingOk) (.inr (finalized_read_above_root_direct x unforgeable noCut hclock hacts
        slots positive fits windows params ring anchorStore sound anchorSlot anchorBoundary
        anchorOk inHorizon roots anchorParent agree selected pinned anchorTimeOk signLoAnchor
        signLoSince signRoom signed
        heldReads callTick
        callerKnown callerClock atSlot headOk inputs walk realized low high covers receiverTick
        receiverKnown receiverClock atTime ready tree descends strict leafRoot))]


end EthLib.Consensus.Models.Network.Direct
