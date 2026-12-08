module

public import EthLib.Consensus.Proofs.ForkChoice.RstsDirectPins
public import EthLib.Consensus.Proofs.ForkChoice.RstsDirectConsistency
public import EthLib.Consensus.Proofs.ForkChoice.RstsDirectBlockDelivery
public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.RootViability
import all EthLib.Consensus.Proofs.ForkChoice.RstsDirectMiddle
import all EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.RootViability

/-!
# Proofs: the justified checkpoint of a late receiver of a confirmed root, on rsts runs

A late receiver is read right after a tick of its own, and the call at a tick of the caller.

The counted voters of the call are up and honest from the first slot of its epoch to the horizon.
-/

@[expose] public section

namespace EthLib.Consensus.Models.Network.Direct

open Base Uint64 Models Serialization.Ssz

variable {preset : Preset} {fork : Fork}

variable {config : Config} {checks : SignatureChecks} {sources : BlockSources preset fork}
  {anchorState : BeaconState preset fork} {anchorBlock : BeaconBlock preset fork}
  {assignment : Assignment preset} {genesisTimeMs : UInt64} {anchor : Store preset fork}

/-! ## The justified checkpoint of a late receiver -/

open Framework.RealStsMulticastMultisetLog in
/-- A late receiver's justified checkpoint is not after the root's epoch and at most the call's.

Its honest signer votes in the call's epoch.

The call is at a tick of the caller, and the receiver is read right after a tick of its own. -/
private theorem late_justified_not_in_call_epoch_direct
    (x : Exec (honestNode config checks sources anchorState anchorBlock assignment genesisTimeMs
      anchor))
    (unforgeable : UnforgeableOnRun x) (noCut : NoCrashDuring x.toObservedRun)
    (hclock : ClockAtTime x.toObservedRun) (hacts : ActsWithinSkew 0 x.toObservedRun)
    {Δ ΔW time T : ℕ} {anchorEpoch horizon : Epoch} {margin : ℕ}
    (slots : 0 < config.SLOT_DURATION_MS) (positive : 0 < preset.SLOTS_PER_EPOCH.toNat)
    (fits : DelayFits fork config genesisTimeMs Δ)
    (windows : AssignmentWindowAgreement x time) (params : DirectSafety.Parameters preset)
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
    {u : ValidatorIndex} {n : ℕ} (callTick : x.lbl n = .tick u) {lu : Local _ _ _}
    (callerKnown : (x.cfg n).nodes u = some lu) {tu : ℕ}
    (callerClock : (x.cfg n).clock u = some tu)
    (atSlot : ∃ slot begin, lu.st.state.getCurrentSlot config = .ok slot ∧
      computeTimeAtSlotMs config genesisTimeMs slot = .ok begin ∧ tu = begin.toNat)
    {fcr : FastConfirmationStore} {head : ForkChoiceNode} {start root : Root}
    {chain later : List Root}
    (headOk : lu.st.state.getHead config = .ok head)
    (inputs : CallCheckpointInputs x 0 ΔW since margin anchor.finalizedCheckpoint.root u n fcr head
      start root time)
    (walk : lu.st.state.getAncestorRoots head.root start = .ok (chain ++ root :: later))
    (low : tu ≤ T) (high : T ≤ time)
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
    (isLate : (computeEpochAtSlot preset rootBlock.slot).toNat + 1 <
      (computeEpochAtSlot preset current).toNat)
    (above : computeEpochAtSlot preset rootBlock.slot < lw.st.state.justifiedCheckpoint.epoch)
    (notAfter : lw.st.state.justifiedCheckpoint.epoch ≤ computeEpochAtSlot preset callSlot) :
    False := by
  have window : 2 * preset.SLOTS_PER_EPOCH.toNat ≤ preset.SLOTS_PER_HISTORICAL_ROOT.toNat := by
    have := params.roots
    omega
  have forwardW := (forwardReachable_direct x (fun _ => Store.ForwardReachable.anchor anchorStore)
    (k + 1) w lw receiverKnown).1
  have reachedW := forwardW.reachable
  have reachedU := (reachable_direct x (fun _ => Store.Reachable.anchor anchorStore) n u lu
    callerKnown).1
  have callerBound : tu ≤ time := low.trans high
  have receiverBound : tw ≤ time := atTime ▸ high
  have oneBlock := agree u w n (k + 1) lu lw tu tw callerKnown callerClock callerBound
    receiverKnown receiverClock receiverBound
  -- The call and the receiver's tick are taken at the real times of their readings.
  have callStamp : x.stamp n ≤ tu := (tick_at_real_time x hclock hacts callerClock callTick).2
  have receiverClock₀ : (x.cfg k).clock w = some tw :=
    ((x.step_at k).clock_eq (by rw [receiverTick]; intro _; simp)
      (by rw [receiverTick]; simp)).symm.trans receiverClock
  have receiverStamp : x.stamp (k + 1) = tw :=
    (tick_at_real_time x hclock hacts receiverClock₀ receiverTick).1
  have slotEpochNat (slot : Slot) :
      (computeEpochAtSlot preset slot).toNat = slot.toNat / preset.SLOTS_PER_EPOCH.toNat := by
    simp only [computeEpochAtSlot, UInt64.toNat_div]
  have inputsAt := inputs lu tu callerKnown callerClock
  -- The caller holds the root, the same block.
  have headAbove := inputsAt.2.1
  obtain ⟨callerBlock, callerFound⟩ := Store.held_of_isAncestor headAbove
  have same := oneBlock root callerBlock rootBlock callerFound rootFound
  subst same
  obtain ⟨callSlot', callBegin, callSlotOk', callBeginOk, atCall⟩ := id atSlot
  have slotEq := Except.ok.inj (callSlotOk'.symm.trans callSlotOk)
  subst slotEq
  have callEpochOk : lu.st.state.getCurrentStoreEpoch config =
      .ok (computeEpochAtSlot preset callSlot') := by
    simp [Store.getCurrentStoreEpoch, callSlotOk, bind, Except.bind, pure, Except.pure]
  have epochOk : lw.st.state.getCurrentStoreEpoch config =
      .ok (computeEpochAtSlot preset current) := by
    simp [Store.getCurrentStoreEpoch, currentOk, bind, Except.bind, pure, Except.pure]
  -- The checked call: its epoch is at most one after the root's, and its tests.
  obtain ⟨cEpoch, cSlot, rEpoch, sEpoch, cEpochOk, cSlotOk, rEpochOk, sEpochOk, recent, tests⟩ :=
    inputsAt.1
  rw [callEpochOk, Except.ok.injEq] at cEpochOk
  subst cEpoch
  rw [callSlotOk, Except.ok.injEq] at cSlotOk
  subst cSlot
  have rEq : rEpoch = computeEpochAtSlot preset callerBlock.slot := by
    simpa [Store.getBlockEpoch, Store.block_ok_iff.mpr callerFound, bind, Except.bind, pure,
      Except.pure] using rEpochOk.symm
  subst rEq
  have callRecent := call_epoch_le_root_add_one inputsAt.1 walk callSlotOk callerFound
  -- So the receiver's justified epoch is the call's.
  have aboveNat := UInt64.lt_iff_toNat_lt.mp above
  have notAfterNat := UInt64.le_iff_toNat_le.mp notAfter
  have cpEpoch : lw.st.state.justifiedCheckpoint.epoch =
      computeEpochAtSlot preset callSlot' := UInt64.toNat_inj.mp (by omega)
  have rootBefore : computeEpochAtSlot preset callerBlock.slot <
      computeEpochAtSlot preset callSlot' := cpEpoch ▸ above
  have anchorEpochEq : anchorEpoch = getCurrentEpoch anchorState := by
    obtain ⟨_, _, _, _, justified, _⟩ := getForkchoiceStore_anchor anchorStore
    rw [← anchorOk, justified]
  have afterAnchor : anchorEpoch < lw.st.state.justifiedCheckpoint.epoch := by
    have le := UInt64.le_iff_toNat_le.mp
      (reachedU.anchorSlot_le (UInt64.le_of_eq anchorSlot) callerFound)
    have div := Nat.div_le_div_right (c := preset.SLOTS_PER_EPOCH.toNat) le
    apply UInt64.lt_iff_toNat_lt.mpr
    rw [anchorEpochEq, getCurrentEpoch_toNat, ← anchorSlot]
    rw [slotEpochNat] at aboveNat
    omega
  obtain ⟨justifiedBlock, justifiedFound⟩ := Store.filterNodeTree_known tree
  -- A justified block above the root contradicts the strict descent.
  have close : lw.st.state.isAncestor
      ⟨lw.st.state.justifiedCheckpoint.root, .pending⟩ ⟨root, .pending⟩ = .ok true →
      False := fun up =>
    strict (Store.eq_of_isAncestor_antisymm rootFound justifiedFound descends up)
  -- A read of the justified checkpoint on the caller's head above the root contradicts it too.
  have viaCaller (read : lu.st.state.getCheckpointBlock head.root
      lw.st.state.justifiedCheckpoint.epoch = .ok lw.st.state.justifiedCheckpoint.root) :
      False := by
    have up := Store.isAncestor_of_getCheckpointBlock_above callerFound headAbove read
      (slot_le_of_epoch_lt positive above)
    exact close (Store.isAncestor_of_same_blocks reachedW oneBlock callerFound
      (reachedU.anchorSlot_le (UInt64.le_of_eq anchorSlot) callerFound)
      ⟨_, justifiedFound⟩ up)
  -- A vote for it from the call's slot on is cast on a head above the root.
  --
  -- That contradicts the strict descent.
  have viaDuty := fun {v : ValidatorIndex} {k' : ℕ} {lv : Local _ _ _} {tv : ℕ}
      {data : AttestationData} (signerKnown : (x.cfg k').nodes v = some lv)
      (signerClock : (x.cfg k').clock v = some tv)
      (duty : MaySign config checks sources anchorState anchorBlock assignment genesisTimeMs v
        tv lv.st.view lv.st.state data) restarts target after before =>
    let window := duty_window_of_slot_le_direct x fits callBeginOk receiverKnown receiverClock
      ready currentOk signerKnown signerClock duty after before
    (justified_descends_of_duty_direct x anchorStore anchorSlot anchorBoundary roots
      callerKnown callerClock callerFound callerBound covers high receiverKnown receiverClock
      atTime ⟨_, justifiedFound⟩ (slot_le_of_epoch_lt positive above) signerKnown signerClock
      duty restarts target (atCall.trans_le window.1) window.2).resolve_right
      (not_honestCollision_of_agree_direct agree)
  -- The justification's own signer.
  obtain ⟨v, signerMem, signerUp, i, honest, -, m, sent, data, member, target, dataBefore⟩ :=
    signed w k lw tw current receiverTick receiverKnown receiverClock (Nat.zero_le _) receiverBound
      ready currentOk afterAnchor
  -- The anchor block's slot starts by the call: the caller holds it, by its current slot.
  have anchorLeCall : anchorTime.toNat ≤ tu := by
    obtain ⟨_, -, anchorFound⟩ := reachedU.anchor_known
    obtain ⟨cur, curOk, blocksLe, -⟩ := (forwardReachable_direct x
      (fun _ => Store.ForwardReachable.anchor anchorStore) n u lu callerKnown).1.slots_le_current
      slots (UInt64.le_of_eq anchorSlot)
    rw [callSlotOk, Except.ok.injEq] at curOk
    subst curOk
    obtain ⟨anchorTime', anchorTimeOk', -, anchorLeBegin⟩ :=
      exists_timeAtSlotMs_of_le (blocksLe _ _ anchorFound) callBeginOk
    rw [anchorTimeOk, Except.ok.injEq] at anchorTimeOk'
    subst anchorTime'
    have := UInt64.le_iff_toNat_le.mp anchorLeBegin
    omega
  obtain ⟨k', -, lv, tv, signerKnown, signerClock, duty⟩ :=
    exists_maySign_of_signed_direct x unforgeable sent member honest
  obtain ⟨boundary, boundaryOk⟩ : ∃ boundary,
      computeStartSlotAtEpoch preset (computeEpochAtSlot preset callSlot') = .ok boundary :=
    ⟨_, computeStartSlotAtEpoch_computeEpochAtSlot callSlot'⟩
  have dataEpoch : data.target.epoch = computeEpochAtSlot preset callSlot' := by
    rw [target, cpEpoch]
  -- At the epoch's first slot, the signer votes from the call's slot on.
  by_cases callAtStart : callSlot' ≤ boundary
  -- The signer is in the moved honest set, so it meets the condition at its signings after a call.
  · exact close (viaDuty signerKnown signerClock duty
      (fun n l t data known clock may low lt =>
        signerCondition_of_upHonest x hclock hacts signRoom signLoSince signerMem signerUp n l t
          data known clock may (signLoAnchor.trans (anchorLeCall.trans low))
          (Nat.lt_of_lt_of_le lt high)) target
      (UInt64.le_trans callAtStart (boundary_le_of_duty duty (dataEpoch ▸ boundaryOk)))
      dataBefore)
  have offStart : isStartSlotAtEpoch preset callSlot' = .ok false := by
    rw [isStartSlotAtEpoch_eq, Except.ok.injEq, decide_eq_false_iff_not]
    intro zero
    have boundaryNat := (computeStartSlotAtEpoch_ok_iff.mp boundaryOk).2
    simp only [computeEpochAtSlot, UInt64.toNat_div] at boundaryNat
    have slotDiv := Nat.mod_add_div callSlot'.toNat preset.SLOTS_PER_EPOCH.toNat
    rw [Nat.mul_comm] at boundaryNat
    exact callAtStart (UInt64.le_iff_toNat_le.mpr (by omega))
  -- The window of the call's count starts at the first slot of the call's epoch.
  obtain ⟨epochBegin, epochBeginOk, -, epochBeginLe⟩ :=
    exists_timeAtSlotMs_of_le (UInt64.le_of_lt (UInt64.not_le.mp callAtStart)) callBeginOk
  have ordered : epochBegin.toNat ≤ time := by
    have := UInt64.le_iff_toNat_le.mp epochBeginLe
    omega
  -- Before the call's slot, the no-conflict test gives an honest third that pins the checkpoint.
  --
  -- It pins it to the call's target.
  --
  -- Or a voter unseen by the call signs it from the call's slot on.
  --
  -- Off the first slot, the no-conflict test passes with an honest count.
  obtain ⟨roomN, sinceBegin, reservedN⟩ := inputsAt.2.2.1 callSlot' boundary epochBegin callSlotOk
    offStart boundaryOk epochBeginOk
  have rootNe : computeEpochAtSlot preset callerBlock.slot ≠ computeEpochAtSlot preset callSlot' :=
    UInt64.ne_of_lt rootBefore
  have check : lu.st.state.willNoConflictingCheckpointBeJustified config head.root =
      .ok true := by
    rcases tests with old | fresh
    · exact (old.2.2.2 offStart).1
    · exact (fresh.2.2 rootNe).2 offStart
  have cpHorizon : lw.st.state.justifiedCheckpoint.epoch ≤ horizon :=
    UInt64.le_trans
      (forwardW.justified_epoch_le_current sound slots (UInt64.le_of_eq anchorSlot) epochOk).1
      (inHorizon w (k + 1) lw tw receiverKnown receiverClock receiverBound _ epochOk)
  -- The call's unrealized justification as its target: the receiver has justified it.
  have viaUnrealized : lu.st.state.getCurrentTarget config head.root =
      .ok lu.st.state.unrealizedJustifiedCheckpoint → False := by
    intro targetOk
    obtain ⟨epoch', block, epochOk', readTarget, eq⟩ :=
      Store.getCurrentTarget_eq_ok_iff.mp targetOk
    cases Except.ok.inj (epochOk'.symm.trans callEpochOk)
    have sameCheckpoint := selected w u (k + 1) n lw lu tw tu receiverKnown receiverClock
      receiverBound callerKnown callerClock callerBound _ _ (.inl rfl) (.inr rfl)
      (by rw [eq, cpEpoch]) cpHorizon
    rw [eq] at sameCheckpoint
    apply viaCaller
    rw [sameCheckpoint]
    exact readTarget
  -- The test reads the call's pulled-up state and target, and the target block's state.
  have nonzeroU := roots u n lu tu callerKnown callerClock callerBound
  obtain ⟨target0, target0Ok, -⟩ := bind_ok_iff.mp check
  rcases (Store.willNoConflictingCheckpointBeJustified_eq_ok_true_iff target0Ok).mp check with
    same | ⟨state0, -, -, -, state0Ok, -⟩
  · exact viaUnrealized (same ▸ target0Ok)
  have read0 : lu.st.state.getCheckpointBlock head.root target0.epoch = .ok target0.root := by
    obtain ⟨_, _, _, blockRead, rfl⟩ := Store.getCurrentTarget_eq_ok_iff.mp target0Ok
    exact blockRead
  obtain ⟨-, block0, -, held0, -, -⟩ := Store.isAncestor_of_getCheckpointBlock read0
  obtain ⟨anc, ancStored, -⟩ := reachedU.blockStatesFromParents held0
  obtain ⟨fin, finRead, finAnchor, -⟩ :=
    Store.Reachable.finalizedState_of_blockState reachedU sound anchorSlot params nonzeroU ancStored
  -- The count with its pin reserve gives the pinned quorum.
  rcases quorum_of_no_conflicting_checkpoint_direct (reservedN lu callerKnown state0 anc fin
      target0 state0Ok target0Ok ancStored finRead finAnchor) callerKnown callerClock check with
    targetOk |
    ⟨state, total, target', slot', first, last, participants, voters, stateOk, totalOk, targetOk',
      slotOk', targetEpochOk, firstOk, lastOk, participantsOk, read, members, large⟩
  · exact viaUnrealized targetOk
  have sameState := Except.ok.inj (stateOk.symm.trans state0Ok)
  have sameTarget := Except.ok.inj (targetOk'.symm.trans target0Ok)
  subst sameState sameTarget
  -- A counted honest third pins the receiver's justification.
  cases Except.ok.inj (slotOk'.symm.trans callSlotOk)
  have targetEpoch := Except.ok.inj (targetEpochOk.symm.trans callEpochOk)
  obtain ⟨v, voter, i, iBefore, m, sent, data, member, dataTarget, dataBefore⟩ :=
    (pinned u n lu tu head.root state total _ voters callerKnown callerClock callerBound
      ⟨head, headOk, rfl⟩ stateOk totalOk callEpochOk target' anc fin targetOk' ancStored finRead
      finAnchor boundary epochBegin boundaryOk epochBeginOk ordered
      (fun v hv => ⟨UpHonest.mono (members v hv).1 (by omega) le_rfl, (members v hv).2.2.1⟩)
      large w k lw tw current receiverTick
      receiverKnown receiverClock (Nat.zero_le _) receiverBound ready currentOk cpEpoch
      (cpEpoch ▸ afterAnchor)).resolve_right (not_honestCollision_of_agree_direct agree)
  obtain ⟨upHonest, upSlots, -, signsOrUnseen⟩ := members v voter
  -- The voter is up and honest from the epoch's first slot to the horizon.
  --
  -- So it is honest at the wire step, which is no later than the receiver's tick.
  have orderedMoved : since - ΔW ≤ time := by omega
  have honest : v ∉ (x.cfg i).adv := UpHonest.not_adv upHonest orderedMoved (by
    have : x.stamp i ≤ (tw : ℝ) := iBefore.trans receiverStamp.le
    have cast : (tw : ℝ) ≤ time := by exact_mod_cast receiverBound
    linarith)
  have honestCall : v ∉ (x.cfg n).adv := UpHonest.not_adv upHonest orderedMoved (by
    have cast : (tu : ℝ) ≤ time := by exact_mod_cast callerBound
    linarith)
  rcases signsOrUnseen with ⟨j, jBefore, other, otherSent, otherData, otherSigned, otherTarget⟩ |
    unseen
  · -- The voter signed the call's target: one honest target per epoch.
    have honestJ : v ∉ (x.cfg j).adv := UpHonest.not_adv upHonest orderedMoved (by
      have cast : (tu : ℝ) ≤ time := by exact_mod_cast callerBound
      linarith)
    have sameData := data_eq_of_signed_of_target_epoch_direct x unforgeable noCut slots sent
      otherSent member otherSigned honest honestJ
      (by rw [dataTarget, otherTarget, cpEpoch, targetEpoch])
    apply viaCaller
    rw [← dataTarget, sameData, otherTarget]
    exact read
  · -- A voter unseen by the call votes from the call's slot on.
    obtain ⟨k'', -, lv', tv', signerKnown', signerClock', duty'⟩ :=
      exists_maySign_of_signed_direct x unforgeable sent member honest
    have dutyCopy := duty'
    obtain ⟨index, assigned, -⟩ := dutyCopy
    have epochSlot : data.target.epoch = computeEpochAtSlot preset callSlot' := by
      rw [dataTarget, cpEpoch]
    have lowSlot := boundary_le_of_duty duty' (by rw [epochSlot]; exact firstOk)
    have after := duty_after_call_direct x anchorStore positive (by omega) windows callerKnown
      callerClock callerBound headOk callSlotOk firstOk lastOk participantsOk honestCall unseen
      lowSlot assigned
    -- The voter is in the call's moved count, so it meets the condition at its votes after a call.
    have callLe : epochBegin.toNat ≤ tu := by
      have := UInt64.le_iff_toNat_le.mp epochBeginLe
      omega
    exact close (viaDuty signerKnown' signerClock' duty'
      (fun n l t data known clock may low lt =>
        signerCondition_of_upHonest x hclock hacts (by omega) le_rfl upHonest upSlots n l t data
          known clock may (sinceBegin.trans (callLe.trans low)) (Nat.lt_of_lt_of_le lt high))
      dataTarget after dataBefore)

open Framework.RealStsMulticastMultisetLog in
/-- A late receiver's justified checkpoint is at or before the root's epoch.

A checkpoint after the call's epoch has an honest signer with a duty after the call.

That duty puts the checkpoint above the root, against the strict descent.

The call is at a tick of the caller, and the receiver is read right after a tick of its own. -/
private theorem late_justified_le_root_direct
    (x : Exec (honestNode config checks sources anchorState anchorBlock assignment genesisTimeMs
      anchor))
    (unforgeable : UnforgeableOnRun x) (noCut : NoCrashDuring x.toObservedRun)
    (hclock : ClockAtTime x.toObservedRun) (hacts : ActsWithinSkew 0 x.toObservedRun)
    {Δ ΔW time T : ℕ} {anchorEpoch horizon : Epoch} {margin : ℕ}
    (slots : 0 < config.SLOT_DURATION_MS) (positive : 0 < preset.SLOTS_PER_EPOCH.toNat)
    (fits : DelayFits fork config genesisTimeMs Δ)
    (windows : AssignmentWindowAgreement x time) (params : DirectSafety.Parameters preset)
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
    {u : ValidatorIndex} {n : ℕ} (callTick : x.lbl n = .tick u) {lu : Local _ _ _}
    (callerKnown : (x.cfg n).nodes u = some lu) {tu : ℕ}
    (callerClock : (x.cfg n).clock u = some tu)
    (atSlot : ∃ slot begin, lu.st.state.getCurrentSlot config = .ok slot ∧
      computeTimeAtSlotMs config genesisTimeMs slot = .ok begin ∧ tu = begin.toNat)
    {fcr : FastConfirmationStore} {head : ForkChoiceNode} {start root : Root}
    {chain later : List Root}
    (headOk : lu.st.state.getHead config = .ok head)
    (inputs : CallCheckpointInputs x 0 ΔW since margin anchor.finalizedCheckpoint.root u n fcr head
      start root time)
    (walk : lu.st.state.getAncestorRoots head.root start = .ok (chain ++ root :: later))
    (low : tu ≤ T) (high : T ≤ time)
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
    {rootBlock : BeaconBlock preset fork} {current : Slot}
    (rootFound : lw.st.state.blocks[root]? = some rootBlock)
    (currentOk : lw.st.state.getCurrentSlot config = .ok current)
    (isLate : (computeEpochAtSlot preset rootBlock.slot).toNat + 1 <
      (computeEpochAtSlot preset current).toNat) :
    lw.st.state.justifiedCheckpoint.epoch ≤ computeEpochAtSlot preset rootBlock.slot := by
  by_contra notBelow
  have above := UInt64.not_le.mp notBelow
  have callerBound : tu ≤ time := low.trans high
  have receiverBound : tw ≤ time := atTime ▸ high
  obtain ⟨callSlot, callBegin, callSlotOk, callBeginOk, atCall⟩ := id atSlot
  by_cases afterCall : computeEpochAtSlot preset callSlot < lw.st.state.justifiedCheckpoint.epoch
  swap
  · exact late_justified_not_in_call_epoch_direct x unforgeable noCut hclock hacts slots positive
      fits windows params ring anchorStore sound anchorSlot anchorBoundary anchorOk inHorizon
      roots agree selected pinned anchorTimeOk signLoAnchor signLoSince signRoom signed callTick
      callerKnown callerClock
      atSlot headOk inputs
      walk low high covers receiverTick receiverKnown receiverClock atTime ready tree descends
      strict rootFound currentOk callSlotOk isLate above (UInt64.not_lt.mp afterCall)
  have inputsAt := inputs lu tu callerKnown callerClock
  -- The caller holds the root, the same block.
  obtain ⟨callerBlock, callerFound⟩ := Store.held_of_isAncestor inputsAt.2.1
  have same := agree u w n (k + 1) lu lw tu tw callerKnown callerClock callerBound receiverKnown
    receiverClock receiverBound root callerBlock rootBlock callerFound rootFound
  subst same
  -- The signer of the receiver's justified checkpoint.
  have callEpochOk : lu.st.state.getCurrentStoreEpoch config =
      .ok (computeEpochAtSlot preset callSlot) := by
    simp [Store.getCurrentStoreEpoch, callSlotOk, bind, Except.bind, pure, Except.pure]
  have anchorBefore := (inputsAt.2.2.2.2.2 _ callEpochOk).2
  have anchorEpochEq : anchorEpoch = getCurrentEpoch anchorState := by
    obtain ⟨_, _, _, _, justified, _⟩ := getForkchoiceStore_anchor anchorStore
    rw [← anchorOk, justified]
  obtain ⟨v, signerMem, signerUp, i, honest, -, m, sent, data, member, target, before⟩ :=
    signed w k lw tw current receiverTick receiverKnown receiverClock (Nat.zero_le _) receiverBound
      ready currentOk (by rw [anchorEpochEq]; exact UInt64.lt_trans anchorBefore afterCall)
  have reachedU := (reachable_direct x (fun _ => Store.Reachable.anchor anchorStore) n u lu
    callerKnown).1
  -- The anchor block's slot starts by the call: the caller holds it, by its current slot.
  have anchorLeCall : anchorTime.toNat ≤ tu := by
    obtain ⟨_, -, anchorFound⟩ := reachedU.anchor_known
    obtain ⟨cur, curOk, blocksLe, -⟩ := (forwardReachable_direct x
      (fun _ => Store.ForwardReachable.anchor anchorStore) n u lu callerKnown).1.slots_le_current
      slots (UInt64.le_of_eq anchorSlot)
    rw [callSlotOk, Except.ok.injEq] at curOk
    subst curOk
    obtain ⟨anchorTime', anchorTimeOk', -, anchorLeBegin⟩ :=
      exists_timeAtSlotMs_of_le (blocksLe _ _ anchorFound) callBeginOk
    rw [anchorTimeOk, Except.ok.injEq] at anchorTimeOk'
    subst anchorTime'
    have := UInt64.le_iff_toNat_le.mp anchorLeBegin
    omega
  obtain ⟨k', -, lv, tv, signerKnown, signerClock, duty⟩ :=
    exists_maySign_of_signed_direct x unforgeable sent member honest
  -- Its duty is in the justified epoch, after the call's, so after the call's slot.
  have after : callSlot ≤ data.slot := by
    obtain ⟨_, -, -, -, -, ⟨_, _, _, _, _, _, _, _, dataOk⟩, -⟩ := id duty
    have epochLt := UInt64.lt_iff_toNat_lt.mp (target ▸ afterCall)
    rw [target_epoch_eq_of_getAttestationData dataOk] at epochLt
    simp only [computeEpochAtSlot, UInt64.toNat_div] at epochLt
    exact UInt64.le_of_lt (UInt64.lt_iff_toNat_lt.mpr (Nat.lt_of_div_lt_div epochLt))
  obtain ⟨justifiedBlock, justifiedFound⟩ := Store.filterNodeTree_known tree
  obtain ⟨low', high'⟩ := duty_window_of_slot_le_direct x fits callBeginOk receiverKnown
    receiverClock ready currentOk signerKnown signerClock duty after before
  have up := (justified_descends_of_duty_direct x anchorStore anchorSlot anchorBoundary roots
    callerKnown callerClock callerFound callerBound covers high receiverKnown receiverClock atTime
    ⟨justifiedBlock, justifiedFound⟩ (slot_le_of_epoch_lt positive above) signerKnown signerClock
    duty (fun n l t data known clock may low lt =>
      signerCondition_of_upHonest x hclock hacts signRoom signLoSince signerMem signerUp n l t data
        known clock may (signLoAnchor.trans (anchorLeCall.trans low)) (Nat.lt_of_lt_of_le lt high))
    target (atCall.trans_le low') high').resolve_right
    (not_honestCollision_of_agree_direct agree)
  exact strict (Store.eq_of_isAncestor_antisymm rootFound justifiedFound descends up)

open Framework.RealStsMulticastMultisetLog in
/-- A late receiver of a root before the call's epoch passes the justified test above the head.

The call's head realizes the root's epoch, and the network delivers the head to the receiver.

Each voting source above the head is then at least the receiver's justified epoch.

The call is at a tick of the caller, and the receiver is read right after a tick of its own. -/
private theorem late_previous_receiver_source_direct
    (x : Exec (honestNode config checks sources anchorState anchorBlock assignment genesisTimeMs
      anchor))
    (unforgeable : UnforgeableOnRun x) (noCut : NoCrashDuring x.toObservedRun)
    (hclock : ClockAtTime x.toObservedRun) (hacts : ActsWithinSkew 0 x.toObservedRun)
    {Δ ΔW ΔR time T : ℕ} {anchorEpoch horizon : Epoch} {margin : ℕ} (pos : 0 < Δ)
    (delivery : Delivery x 0 Δ ΔW) (relays : RelaysWithin IsBlockOrEnvelope ΔR x)
    (slots : 0 < config.SLOT_DURATION_MS) (positive : 0 < preset.SLOTS_PER_EPOCH.toNat)
    (admitted : BlocksAdmitted x 0 (ΔR + Δ) time)
    (fits : DelayFits fork config genesisTimeMs (ΔR + Δ))
    (windows : AssignmentWindowAgreement x time) (params : DirectSafety.Parameters preset)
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
    (anchorGenesis : secondsToMilliseconds anchorState.genesisTime = genesisTimeMs)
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
    (atSlot : ∃ slot begin, lu.st.state.getCurrentSlot config = .ok slot ∧
      computeTimeAtSlotMs config genesisTimeMs slot = .ok begin ∧ tu = begin.toNat)
    {fcr : FastConfirmationStore} {head : ForkChoiceNode} {start root : Root}
    {chain later : List Root}
    (headOk : lu.st.state.getHead config = .ok head)
    (inputs : CallCheckpointInputs x 0 ΔW since margin anchor.finalizedCheckpoint.root u n fcr head
      start root time)
    (walk : lu.st.state.getAncestorRoots head.root start = .ok (chain ++ root :: later))
    (realized : AcceptedRealizedRecent lu.st.state (chain ++ [root]))
    (realizedHead : AcceptedRealizedHead lu.st.state config head.root (chain ++ [root]))
    (low : tu ≤ T) (high : T ≤ time)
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
    {rootBlock : BeaconBlock preset fork} {current callSlot : Slot}
    (rootFound : lw.st.state.blocks[root]? = some rootBlock)
    (currentOk : lw.st.state.getCurrentSlot config = .ok current)
    (callSlotOk : lu.st.state.getCurrentSlot config = .ok callSlot)
    (previous : computeEpochAtSlot preset rootBlock.slot < computeEpochAtSlot preset callSlot)
    (isLate : (computeEpochAtSlot preset rootBlock.slot).toNat + 1 <
      (computeEpochAtSlot preset current).toNat) :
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
  -- The anchor store runs on the model's time of genesis.
  have anchorClock : anchor.genesisTimeMs = genesisTimeMs :=
    (getForkchoiceStore_timeMs anchorStore).1.trans anchorGenesis
  have forwardW := (forwardReachable_direct x (fun _ => Store.ForwardReachable.anchor anchorStore)
    (k + 1) w lw receiverKnown).1
  have reachedW := forwardW.reachable
  have reachedU := (reachable_direct x (fun _ => Store.Reachable.anchor anchorStore) n u lu
    callerKnown).1
  have callerBound : tu ≤ time := low.trans high
  have receiverBound : tw ≤ time := atTime ▸ high
  have oneBlock := agree u w n (k + 1) lu lw tu tw callerKnown callerClock callerBound
    receiverKnown receiverClock receiverBound
  have slotEpochNat (slot : Slot) :
      (computeEpochAtSlot preset slot).toNat = slot.toNat / preset.SLOTS_PER_EPOCH.toNat := by
    simp only [computeEpochAtSlot, UInt64.toNat_div]
  have inputsAt := inputs lu tu callerKnown callerClock
  -- The caller holds the root, the same block.
  have rootMem : root ∈ chain ++ [root] := by simp
  obtain ⟨callerBlock, callerState, callerFound, callerStored, rootRecent⟩ := realized root rootMem
  have same := oneBlock root callerBlock rootBlock callerFound rootFound
  subst same
  have callEpochOk : lu.st.state.getCurrentStoreEpoch config =
      .ok (computeEpochAtSlot preset callSlot) := by
    simp [Store.getCurrentStoreEpoch, callSlotOk, bind, Except.bind, pure, Except.pure]
  -- The call's epoch is the one after the root's: the walk starts at most one epoch back.
  have callRecent := call_epoch_le_root_add_one inputsAt.1 walk callSlotOk callerFound
  -- The caller's head realized the root's epoch.
  obtain ⟨headState, headStored, headAbove, headRealized⟩ :=
    realizedHead root rootMem _ callerBlock callEpochOk callerFound previous
  obtain ⟨headBlock, headKnown, -⟩ := Store.slot_le_of_isAncestor callerFound headAbove
  -- The receiver's slot starts more than one delay after the call.
  have genesisW : lw.st.state.genesisTimeMs = genesisTimeMs := by
    obtain ⟨-, -, sameGenesis, -⟩ := clock_bounds_direct x w (k + 1) receiverKnown
    exact sameGenesis.trans anchorClock
  obtain ⟨currentBegin, currentBeginOk, currentBeginLe⟩ :=
    slotStart_le_clock genesisW currentOk (UInt64.le_refl _)
  rw [ready.1] at currentBeginLe
  obtain ⟨callSlot', callBegin, callSlotOk', callBeginOk, atCall⟩ := atSlot
  have slotEq := Except.ok.inj (callSlotOk'.symm.trans callSlotOk)
  subst slotEq
  have callBefore : callSlot' < current := by
    apply UInt64.lt_iff_toNat_lt.mpr
    by_contra notLt
    have mono := Nat.div_le_div_right (c := preset.SLOTS_PER_EPOCH.toNat) (Nat.le_of_not_lt notLt)
    rw [slotEpochNat, slotEpochNat] at isLate
    rw [slotEpochNat, slotEpochNat] at callRecent
    omega
  have delay := fits.start_add_lt_of_lt slots callBefore callBeginOk currentBeginOk
  -- The receiver's finality is held, as the anchor state's root is not zero.
  obtain ⟨anchorKey, -, anchorFound⟩ := reachedW.anchor_known
  have nonzero := roots w (k + 1) lw tw receiverKnown receiverClock receiverBound anchorKey
    anchorBlock anchorFound
  have finalizedKnown := reachedW.finalized_known sound (UInt64.le_of_eq anchorSlot) positive
    window nonzero
  -- The caller's head reads the receiver's finality.
  have finalRead : lu.st.state.getCheckpointBlock head.root
      lw.st.state.finalizedCheckpoint.epoch = .ok lw.st.state.finalizedCheckpoint.root := by
    by_cases atAnchor : lw.st.state.finalizedCheckpoint.epoch ≤ getCurrentEpoch anchorState
    · obtain ⟨epochEq, rootHash⟩ := reachedW.finalized_eq_anchor_of_epoch_le atAnchor
      obtain ⟨anchorRoot, anchorHash, -⟩ := getForkchoiceStore_anchor anchorStore
      have rootEq := Except.ok.inj (anchorHash.symm.trans rootHash)
      rw [epochEq, ← rootEq]
      exact reachedU.getCheckpointBlock_anchor anchorSlot anchorBoundary
        (anchorParent u n lu tu callerKnown callerClock callerBound) headKnown anchorHash
    have finalBelow := (reachedW.finalized_lt_justified_or_anchor sound).resolve_left atAnchor
    -- The root's realized justification is a selected checkpoint at or after the finality.
    obtain ⟨rootState, rootStored, -⟩ := reachedW.blockStatesFromParents rootFound
    have stateEq := blockStates_eq_direct x anchorStore rfl rfl callerKnown receiverKnown
      oneBlock callerStored rootStored
    subst stateEq
    have finalNat := UInt64.lt_iff_toNat_lt.mp finalBelow
    have justifiedNat := UInt64.le_iff_toNat_le.mp justifiedLe
    have finalLe : lw.st.state.finalizedCheckpoint.epoch ≤
        callerState.currentJustifiedCheckpoint.epoch :=
      UInt64.le_iff_toNat_le.mpr (by omega)
    have later : getCurrentEpoch anchorState < callerState.currentJustifiedCheckpoint.epoch :=
      UInt64.lt_of_lt_of_le (UInt64.not_le.mp atAnchor) finalLe
    have sliceRead := heldReads w w (k + 1) (k + 1) lw lw tw tw receiverKnown receiverClock
      receiverBound receiverKnown receiverClock receiverBound root callerState rootStored later
      finalLe
    have rootRead : lw.st.state.getCheckpointBlock root
        callerState.currentJustifiedCheckpoint.epoch =
          .ok callerState.currentJustifiedCheckpoint.root := by
      rcases reachedW.getCheckpointBlock_of_blockState sound (UInt64.le_of_eq anchorSlot) positive
          window rootStored (.inl (by simp)) later with ⟨ok, -⟩ | zero
      · exact ok
      · rw [reachedW.anchorState_root, Except.ok.injEq] at zero
        exact absurd zero nonzero
    have composed := (Store.getCheckpointBlock_trans rootRead finalLe).trans sliceRead
    -- The read moves to the caller's store, and up to its head.
    have boundaryRead := composed
    unfold Store.getCheckpointBlock at boundaryRead
    obtain ⟨boundary, boundaryOk, -⟩ := bind_ok_iff.mp boundaryRead
    have boundaryOk := mapError_ok_iff.mp boundaryOk
    have boundaryNat := (computeStartSlotAtEpoch_ok_iff.mp boundaryOk).2
    have anchorNat := UInt64.lt_iff_toNat_lt.mp (UInt64.not_le.mp atAnchor)
    rw [getCurrentEpoch_toNat] at anchorNat
    have aboveAnchor : anchorBlock.slot ≤ boundary := by
      apply UInt64.le_iff_toNat_le.mpr
      rw [anchorSlot, boundaryNat]
      have split := Nat.lt_div_mul_add (a := anchorState.slot.toNat) positive
      have mono := Nat.mul_le_mul_right preset.SLOTS_PER_EPOCH.toNat (Nat.succ_le_of_lt anchorNat)
      rw [Nat.succ_mul] at mono
      omega
    have moved := Store.getCheckpointBlock_of_same_blocks reachedU
      (agree w u (k + 1) n lw lu tw tu receiverKnown receiverClock receiverBound callerKnown
        callerClock callerBound) boundaryOk aboveAnchor ⟨_, callerFound⟩ composed
    have below : boundary ≤ callerBlock.slot := by
      apply UInt64.le_iff_toNat_le.mpr
      rw [boundaryNat]
      rw [slotEpochNat] at justifiedNat
      have mono := Nat.mul_le_mul_right preset.SLOTS_PER_EPOCH.toNat
        (show lw.st.state.finalizedCheckpoint.epoch.toNat ≤
          callerBlock.slot.toNat / preset.SLOTS_PER_EPOCH.toNat by omega)
      have back := Nat.div_mul_le_self callerBlock.slot.toNat preset.SLOTS_PER_EPOCH.toNat
      omega
    exact Store.getCheckpointBlock_of_isAncestor (node := ⟨head.root, .pending⟩)
      callerFound headAbove boundaryOk below moved
  -- The receiver holds the head: the head was held more than one delay before.
  --
  -- The call and the receiver's tick are taken at the real times of their readings.
  have receiverClock₀ : (x.cfg k).clock w = some tw :=
    ((x.step_at k).clock_eq (by rw [receiverTick]; intro _; simp)
      (by rw [receiverTick]; simp)).symm.trans receiverClock
  have late := deadline_le_of_clocks x hclock hacts (GST := 0) (Δ := ΔR + Δ) callerClock callTick
    receiverClock₀ (by rw [Nat.max_zero, atCall]; omega)
  push_cast at late
  obtain ⟨headHeld, -⟩ := (blocks_of_partiallySynchronous_of_anchorSlot_direct x pos delivery
    hclock hacts relays (fun _ => UInt64.le_of_eq anchorSlot) admitted anchorStore callerKnown
    receiverTick receiverRestarts (known_before_tick_direct x receiverTick).choose_spec
    receiverKnown receiverClock (by simpa using late) receiverBound
    (store_upToDate_with_record_before_of_after_direct x
      (known_before_tick_direct x receiverTick).choose_spec receiverKnown ready)
    finalizedKnown headKnown finalRead).resolve_right
    (not_honestCollision_of_agree_direct agree)
  have headAboveW := Store.isAncestor_of_same_blocks reachedW oneBlock callerFound
    (reachedU.anchorSlot_le (UInt64.le_of_eq anchorSlot) callerFound) ⟨_, headHeld⟩ headAbove
  obtain ⟨receiverHeadState, receiverHeadStored, -⟩ := reachedW.blockStatesFromParents headHeld
  have stateEq := blockStates_eq_direct x anchorStore rfl rfl callerKnown receiverKnown oneBlock
    headStored receiverHeadStored
  subst stateEq
  -- Every tip above the head reads the receiver's justified epoch as its source.
  refine ⟨head.root, headBlock, headHeld, headAboveW, ?_⟩
  intro tip source epoch above _ sourceOk
  have lower := reachedW.realized_le_source sound (UInt64.le_of_eq anchorSlot) headHeld
      receiverHeadStored above
    sourceOk
  have anchorLower : getCurrentEpoch anchorState ≤ lw.st.state.justifiedCheckpoint.epoch := by
    obtain ⟨_, _, _, _, justified, _⟩ := getForkchoiceStore_anchor anchorStore
    obtain ⟨m, le, l₀, firstKnown, first⟩ := exists_start_of_nodes x (k + 1) w lw receiverKnown
    have lower := (checkpointsAdvance_of_le_direct x w le firstKnown receiverKnown).1.epoch_le
    rw [first] at lower
    simp only [justified] at lower
    exact lower
  have upper := forwardW.votingSource_le_justified sound positive slots anchorLower sourceOk
  have sameEpoch : source.epoch = lw.st.state.justifiedCheckpoint.epoch :=
    UInt64.le_antisymm upper (UInt64.le_trans justifiedLe (UInt64.le_trans headRealized lower))
  exact .inr (.inl sameEpoch)

open Framework.RealStsMulticastMultisetLog in
/-- Each block above the root reads the receiver's finalized checkpoint.

The root's realized justification is at or after that checkpoint, and it reads it.

The call is at a tick of the caller, and the receiver is read right after a tick of its own. -/
private theorem finalized_read_above_root_direct
    (x : Exec (honestNode config checks sources anchorState anchorBlock assignment genesisTimeMs
      anchor))
    (unforgeable : UnforgeableOnRun x) (noCut : NoCrashDuring x.toObservedRun)
    (hclock : ClockAtTime x.toObservedRun) (hacts : ActsWithinSkew 0 x.toObservedRun)
    {Δ ΔW time T : ℕ} {anchorEpoch horizon : Epoch} {margin : ℕ}
    (slots : 0 < config.SLOT_DURATION_MS) (positive : 0 < preset.SLOTS_PER_EPOCH.toNat)
    (fits : DelayFits fork config genesisTimeMs Δ)
    (windows : AssignmentWindowAgreement x time) (params : DirectSafety.Parameters preset)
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
    (atSlot : ∃ slot begin, lu.st.state.getCurrentSlot config = .ok slot ∧
      computeTimeAtSlotMs config genesisTimeMs slot = .ok begin ∧ tu = begin.toNat)
    {fcr : FastConfirmationStore} {head : ForkChoiceNode} {start root : Root}
    {chain later : List Root}
    (headOk : lu.st.state.getHead config = .ok head)
    (inputs : CallCheckpointInputs x 0 ΔW since margin anchor.finalizedCheckpoint.root u n fcr head
      start root time)
    (walk : lu.st.state.getAncestorRoots head.root start = .ok (chain ++ root :: later))
    (realized : AcceptedRealizedRecent lu.st.state (chain ++ [root]))
    (low : tu ≤ T) (high : T ≤ time)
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
    {tip : Root}
    (above : lw.st.state.isAncestor ⟨tip, .pending⟩ ⟨root, .pending⟩ = .ok true) :
    lw.st.state.getCheckpointBlock tip lw.st.state.finalizedCheckpoint.epoch =
      .ok lw.st.state.finalizedCheckpoint.root := by
  have window : 2 * preset.SLOTS_PER_EPOCH.toNat ≤ preset.SLOTS_PER_HISTORICAL_ROOT.toNat := by
    have := params.roots
    omega
  have forward := (forwardReachable_direct x (fun _ => Store.ForwardReachable.anchor anchorStore)
    (k + 1) w lw receiverKnown).1
  have reached := forward.reachable
  have callerBound : tu ≤ time := low.trans high
  have receiverBound : tw ≤ time := atTime ▸ high
  obtain ⟨justifiedBlock, justifiedFound⟩ := Store.filterNodeTree_known tree
  obtain ⟨rootBlock, rootFound, -⟩ := Store.slot_le_of_isAncestor justifiedFound descends
  obtain ⟨tipBlock, tipFound, -⟩ := Store.slot_le_of_isAncestor rootFound above
  obtain ⟨anchorRoot, anchorHash, -⟩ := getForkchoiceStore_anchor anchorStore
  have unknown := anchorParent w (k + 1) lw tw receiverKnown receiverClock receiverBound
  by_cases atAnchor : lw.st.state.finalizedCheckpoint.epoch ≤ getCurrentEpoch anchorState
  -- Finality at the anchor's epoch is the anchor, which every held block reads.
  · obtain ⟨epochEq, rootHash⟩ := reached.finalized_eq_anchor_of_epoch_le atAnchor
    have rootEq := Except.ok.inj (anchorHash.symm.trans rootHash)
    rw [epochEq, ← rootEq]
    exact reached.getCheckpointBlock_anchor anchorSlot anchorBoundary unknown tipFound anchorHash
  -- A later finality is before the root's epoch.
  obtain ⟨current, currentOk, -, -⟩ := forward.slots_le_current slots (UInt64.le_of_eq anchorSlot)
  have epochOk : lw.st.state.getCurrentStoreEpoch config =
      .ok (computeEpochAtSlot preset current) := by
    simp [Store.getCurrentStoreEpoch, currentOk, bind, Except.bind, pure, Except.pure]
  have below : lw.st.state.finalizedCheckpoint.epoch.toNat + 1 ≤
      (computeEpochAtSlot preset rootBlock.slot).toNat := by
    by_cases isEarly : (computeEpochAtSlot preset current).toNat ≤
        (computeEpochAtSlot preset rootBlock.slot).toNat + 1
    · rcases forward.finalized_add_two_le_or_anchor sound slots epochOk with old | old
      · omega
      · exact absurd old atAnchor
    · have justifiedLe := UInt64.le_iff_toNat_le.mp (late_justified_le_root_direct x unforgeable
        noCut hclock hacts slots positive fits windows params ring anchorStore sound anchorSlot
        anchorBoundary anchorOk inHorizon roots agree selected pinned anchorTimeOk signLoAnchor
        signLoSince signRoom signed callTick callerKnown
        callerClock atSlot headOk inputs walk low high covers receiverTick receiverKnown
        receiverClock atTime ready tree descends strict rootFound currentOk (by omega))
      rcases reached.finalized_lt_justified_or_anchor sound with old | old
      · exact absurd old atAnchor
      · have := UInt64.lt_iff_toNat_lt.mp old
        omega
  -- The root's realized justification reads the finality, by the finality reads of held states.
  obtain ⟨callerBlock, callerState, callerFound, callerStored, recent⟩ :=
    realized root (by simp)
  have sameBlocks := agree u w n (k + 1) lu lw tu tw callerKnown callerClock callerBound
    receiverKnown receiverClock receiverBound
  have same := sameBlocks root callerBlock rootBlock callerFound rootFound
  subst same
  obtain ⟨state, stored, -⟩ := reached.blockStatesFromParents rootFound
  have stateEq := blockStates_eq_direct x anchorStore rfl rfl callerKnown receiverKnown
    sameBlocks callerStored stored
  subst stateEq
  have finalLe : lw.st.state.finalizedCheckpoint.epoch ≤
      callerState.currentJustifiedCheckpoint.epoch := UInt64.le_iff_toNat_le.mpr (by omega)
  have later : getCurrentEpoch anchorState < callerState.currentJustifiedCheckpoint.epoch :=
    UInt64.lt_of_lt_of_le (UInt64.not_le.mp atAnchor) finalLe
  have finalRead := heldReads w w (k + 1) (k + 1) lw lw tw tw receiverKnown receiverClock
    receiverBound receiverKnown receiverClock receiverBound root callerState stored later finalLe
  obtain ⟨anchorKey, -, anchorFound⟩ := reached.anchor_known
  have nonzero := roots w (k + 1) lw tw receiverKnown receiverClock receiverBound anchorKey
    anchorBlock anchorFound
  rcases reached.getCheckpointBlock_of_blockState sound (UInt64.le_of_eq anchorSlot) positive
      window stored (.inl (by simp)) later with ⟨rootRead, -⟩ | zero
  swap
  · rw [reached.anchorState_root, Except.ok.injEq] at zero
    exact absurd zero nonzero
  obtain ⟨boundary, boundaryOk⟩ : ∃ boundary, computeStartSlotAtEpoch preset
      lw.st.state.finalizedCheckpoint.epoch = .ok boundary := by
    have split := finalRead
    unfold Store.getCheckpointBlock at split
    obtain ⟨boundary, boundaryOk, -⟩ := bind_ok_iff.mp split
    exact ⟨boundary, mapError_ok_iff.mp boundaryOk⟩
  have boundaryLe : boundary ≤ callerBlock.slot := by
    have boundaryNat := (computeStartSlotAtEpoch_ok_iff.mp boundaryOk).2
    have epochNat : (computeEpochAtSlot preset callerBlock.slot).toNat =
        callerBlock.slot.toNat / preset.SLOTS_PER_EPOCH.toNat := by
      simp only [computeEpochAtSlot, UInt64.toNat_div]
    rw [epochNat] at below
    have mono := Nat.mul_le_mul_right preset.SLOTS_PER_EPOCH.toNat below
    have back := Nat.div_mul_le_self callerBlock.slot.toNat preset.SLOTS_PER_EPOCH.toNat
    apply UInt64.le_iff_toNat_le.mpr
    rw [boundaryNat]
    rw [Nat.add_mul, Nat.one_mul] at mono
    omega
  exact Store.getCheckpointBlock_of_isAncestor rootFound above boundaryOk boundaryLe
    ((Store.getCheckpointBlock_trans rootRead finalLe).trans finalRead)

end EthLib.Consensus.Models.Network.Direct
