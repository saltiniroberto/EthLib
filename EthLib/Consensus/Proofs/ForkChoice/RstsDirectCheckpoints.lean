module

public import EthLib.Consensus.Proofs.ForkChoice.RstsDirectPins
public import EthLib.Consensus.Proofs.ForkChoice.RstsDirectConsistency
public import EthLib.Consensus.Proofs.ForkChoice.RstsDirectHistorical
import all EthLib.Consensus.Proofs.ForkChoice.RstsDirectConsistency
import all EthLib.Consensus.Proofs.ForkChoice.RstsDirectMiddle
import all EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.CheckpointConsistency
import all EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.PinJustified

/-!
# Proofs: the checkpoints that a call's honest count pins, directly on the runs of rsts

A pinned justified checkpoint of a call's epoch is the call's target, or meets the confirmed root.

From Electra until Gloas, the setting pins the justified checkpoints of each call's epoch.

A counted voter is up and honest from the first slot of the call's epoch to the horizon.

The call and each receiver are read at a tick of their own, at the real time of their reading.
-/

@[expose] public section

namespace EthLib.Consensus.Models.Network.Direct

open Base Uint64 Models Serialization.Ssz

variable {preset : Preset} {fork : Fork}

variable {config : Config} {checks : SignatureChecks} {sources : BlockSources preset fork}
  {anchorState : BeaconState preset fork} {anchorBlock : BeaconBlock preset fork}
  {assignment : Assignment preset} {genesisTimeMs : UInt64} {anchor : Store preset fork}

/-! ## Ticks and the first slot of an epoch -/

open Framework.RealStsMulticastMultisetLog in
/-- With one shared clock, a tick is taken at the reading its validator's clock shows right after.

The configuration that the tick leaves was entered no later than that reading. -/
private theorem stamp_of_tick_direct
    {x : Framework.RealStsMulticastMultisetLog.Exec
      (honestNode config checks sources anchorState anchorBlock assignment genesisTimeMs anchor)}
    (hclock : ClockAtTime x.toObservedRun) (hacts : ActsWithinSkew 0 x.toObservedRun)
    {k : ℕ} {w : ValidatorIndex} (tick : x.lbl k = .tick w) {t : ℕ}
    (clock : (x.cfg (k + 1)).clock w = some t) :
    x.stamp (k + 1) = t ∧ x.stamp k ≤ t :=
  tick_at_real_time x hclock hacts
    (((x.step_at k).clock_eq (by rw [tick]; intro _; simp) (by rw [tick]; simp)).symm.trans
      clock) tick

/-- The first slot of a slot's epoch starts no later than that slot. -/
private theorem epochBegin_le_direct {slot epochStart : Slot} {callBegin : UInt64}
    (firstOk : computeStartSlotAtEpoch preset (computeEpochAtSlot preset slot) = .ok epochStart)
    (callBeginOk : computeTimeAtSlotMs config genesisTimeMs slot = .ok callBegin) :
    ∃ begin, computeTimeAtSlotMs config genesisTimeMs epochStart = .ok begin ∧
      begin.toNat ≤ callBegin.toNat := by
  have startLe : epochStart ≤ slot := by
    have value := (computeStartSlotAtEpoch_ok_iff.mp firstOk).2
    apply UInt64.le_iff_toNat_le.mpr
    rw [value]
    simp only [computeEpochAtSlot, UInt64.toNat_div]
    exact Nat.div_mul_le_self _ _
  obtain ⟨begin, beginOk, -, le⟩ := exists_timeAtSlotMs_of_le startLe callBeginOk
  exact ⟨begin, beginOk, UInt64.le_iff_toNat_le.mp le⟩

/-! ## The target or a signer outside the committees -/

/-- A pinned justified checkpoint of the target's epoch is the call's target, or a voter signed it.

The call and the receiver are ticks of their own, and one clock is shared by all.

The counted voters are up and honest from the first slot of the call's epoch to the horizon.

Otherwise two honest stores collide. -/
private theorem target_eq_or_unseen_signer_direct
    (x : Framework.RealStsMulticastMultisetLog.Exec
      (honestNode config checks sources anchorState anchorBlock assignment genesisTimeMs anchor))
    (unforgeable : UnforgeableOnRun x)
    (noCut : Framework.RealStsMulticastMultisetLog.NoCrashDuring x.toObservedRun)
    (hclock : Framework.RealStsMulticastMultisetLog.ClockAtTime x.toObservedRun)
    (hacts : Framework.RealStsMulticastMultisetLog.ActsWithinSkew 0 x.toObservedRun)
    (slots : 0 < config.SLOT_DURATION_MS)
    {anchorEpoch : Epoch} {margin first last : ℕ}
    (pins : JustifiedPinned x anchorEpoch margin first last)
    {u : ValidatorIndex} {n : ℕ} (callTick : x.lbl n = .tick u)
    {lu : Framework.RealStsMulticastMultisetLog.Local _ _ _}
    (callerKnown : (x.cfg n).nodes u = some lu) {tu : ℕ}
    (callerClock : (x.cfg n).clock u = some tu) (nBound : tu ≤ last)
    {head : Root} {state anc fin : BeaconState preset fork} {total : Gwei} {epoch : Epoch}
    {target : Checkpoint} {voters : Finset ValidatorIndex}
    {participants : Std.TreeSet ValidatorIndex}
    (headOk : ∃ node, lu.st.state.getHead config = .ok node ∧ node.root = head)
    (stateOk : lu.st.state.getPulledUpHeadState config head = .ok state)
    (totalOk : getTotalActiveBalance state = .ok total)
    (epochOk : lu.st.state.getCurrentStoreEpoch config = .ok epoch)
    (targetOk : lu.st.state.getCurrentTarget config head = .ok target)
    (ancOk : lu.st.state.blockStates[target.root]? = some anc)
    (finRead : getCurrentEpoch anchorState < anc.finalizedCheckpoint.epoch →
      lu.st.state.blockStates[anc.finalizedCheckpoint.root]? = some fin)
    (finAnchor : anc.finalizedCheckpoint.epoch ≤ getCurrentEpoch anchorState → fin = anchorState)
    (afterAnchor : anchorEpoch < epoch) (targetEpoch : target.epoch = epoch)
    {epochStart : Slot} {begin : UInt64}
    (startOk : computeStartSlotAtEpoch preset epoch = .ok epochStart)
    (beginOk : computeTimeAtSlotMs config genesisTimeMs epochStart = .ok begin)
    (ordered : begin.toNat ≤ last)
    (members : ∀ v ∈ voters, v ∈ UpHonest x begin.toNat last ∧ v ∈ activeVoters state ∧
      (SignsTarget x v target (x.stamp n) ∨ v ∉ participants))
    (quorum : total.toNat + (margin + pinReserve config state anc fin) <
      3 * stake (fun v => balanceAt state v.toNat) voters)
    {w : ValidatorIndex} {k : ℕ} (tick : x.lbl k = .tick w)
    {lw : Framework.RealStsMulticastMultisetLog.Local _ _ _}
    (receiverKnown : (x.cfg (k + 1)).nodes w = some lw) {tw : ℕ}
    (receiverClock : (x.cfg (k + 1)).clock w = some tw)
    (kFirst : first ≤ tw) (kLast : tw ≤ last)
    (upToDate : UpToDate config checks sources tw lw.st.view lw.st.state) {slot : Slot}
    (slotOk : lw.st.state.getCurrentSlot config = .ok slot)
    (justifiedEpoch : lw.st.state.justifiedCheckpoint.epoch = epoch) :
    (lw.st.state.justifiedCheckpoint = target ∨
      -- That voter is outside the committees seen so far, and signed before the receiver's slot.
      --
      -- Its vote is on the wire by the real time of the receiver's tick.
      ∃ v ∈ voters, v ∉ participants ∧ ∃ i, x.stamp i ≤ x.stamp (k + 1) ∧
        ∃ m ∈ sentOf (x.cfg i), ∃ data,
          (v, data) ∈ statements config checks anchorState anchorBlock m ∧
          data.target = lw.st.state.justifiedCheckpoint ∧ data.slot < slot) ∨
      HonestCollision x last := by
  -- The pin gives a voter that signed the justified checkpoint.
  rcases pins u n lu tu head state total epoch voters callerKnown callerClock nBound headOk stateOk
      totalOk epochOk target anc fin targetOk ancOk finRead finAnchor epochStart begin startOk
      beginOk ordered (fun v hv => ⟨(members v hv).1, (members v hv).2.1⟩) quorum w k lw tw slot
      tick receiverKnown receiverClock kFirst kLast upToDate slotOk justifiedEpoch afterAnchor with
    ⟨v, member, i, iLe, m, sent, data, signed, dataTarget, dataSlot⟩ | collision
  swap
  · exact .inr collision
  refine .inl ?_
  -- The receiver's tick and the call's tick are at their readings, both within the window.
  have kTime := (stamp_of_tick_direct hclock hacts tick receiverClock).1
  have nTime := (tick_at_real_time x hclock hacts callerClock callTick).2
  have iTime : x.stamp i ≤ last := by
    have cast : (tw : ℝ) ≤ last := by exact_mod_cast kLast
    linarith
  have iLe' : x.stamp i ≤ x.stamp (k + 1) := iLe
  -- If that voter was counted for the target, it signed both.
  --
  -- Two honest votes of one target epoch carry one data, so the two checkpoints are one.
  rcases (members v member).2.2 with
    ⟨j, jLe, other, otherSent, otherData, otherSigned, otherTarget⟩ | unseen
  · have jTime : x.stamp j ≤ last := by
      have cast : (tu : ℝ) ≤ last := by exact_mod_cast nBound
      linarith
    have same := data_eq_of_signed_of_target_epoch_direct x unforgeable noCut slots sent
      otherSent signed otherSigned (UpHonest.not_adv (members v member).1 ordered iTime)
      (UpHonest.not_adv (members v member).1 ordered jTime)
      (by rw [dataTarget, otherTarget, justifiedEpoch, targetEpoch])
    exact .inl (dataTarget.symm.trans ((congrArg AttestationData.target same).trans otherTarget))
  · exact .inr ⟨v, member, unseen, i, iLe', m, sent, data, signed, dataTarget, dataSlot⟩

/-- A pinned quorum at the call's count gives the call's target, or an honest duty from its slot.

The pin hypothesis gives the target or an unseen signer, on the wire by the receiver's tick.

The voters are up and honest through a window that reaches the call and the receiver's tick.

The duty is for the store's justified checkpoint, and its slot is before `current`. -/
private theorem eq_target_or_later_duty_of_pin_direct
    (x : Framework.RealStsMulticastMultisetLog.Exec
      (honestNode config checks sources anchorState anchorBlock assignment genesisTimeMs anchor))
    (unforgeable : UnforgeableOnRun x)
    (hclock : Framework.RealStsMulticastMultisetLog.ClockAtTime x.toObservedRun)
    (hacts : Framework.RealStsMulticastMultisetLog.ActsWithinSkew 0 x.toObservedRun)
    {n k time margin M s : ℕ} {u w : ValidatorIndex}
    {head : ForkChoiceNode} {slot first last current : Slot} {target : Checkpoint}
    {participants : Std.TreeSet ValidatorIndex} {voters : Finset ValidatorIndex}
    {state : BeaconState preset fork} {total : Gwei}
    (anchored : getForkchoiceStore config anchorState anchorBlock = .ok anchor)
    (anchorSlot : anchorBlock.slot = anchorState.slot)
    (sound : Invariant anchorState) (params : DirectSafety.Parameters preset)
    (windows : AssignmentWindowAgreement x time)
    (callTick : x.lbl n = .tick u) {lu : Framework.RealStsMulticastMultisetLog.Local _ _ _}
    (callerKnown : (x.cfg n).nodes u = some lu) {tu : ℕ}
    (callerClock : (x.cfg n).clock u = some tu) (callBound : tu ≤ time)
    (nonzero : HeldStateRootsNonzero lu.st.state)
    (headOk : lu.st.state.getHead config = .ok head)
    (callOk : lu.st.state.getCurrentSlot config = .ok slot)
    (firstOk : computeStartSlotAtEpoch preset (computeEpochAtSlot preset slot) = .ok first)
    (lastOk : subChecked slot 1 = .ok last)
    (participantsOk : lu.st.state.getCommitteesBetweenSlots head.root first last =
      .ok participants)
    (tick : x.lbl k = .tick w) {lw : Framework.RealStsMulticastMultisetLog.Local _ _ _}
    (_receiverKnown : (x.cfg (k + 1)).nodes w = some lw)
    {tw : ℕ} (receiverClock : (x.cfg (k + 1)).clock w = some tw) (receiverBound : tw ≤ time)
    (epoch : lw.st.state.justifiedCheckpoint.epoch = computeEpochAtSlot preset slot)
    (targetOk : lu.st.state.getCurrentTarget config head.root = .ok target)
    (ordered : s ≤ time) (honest : ∀ v ∈ voters, v ∈ UpHonest x s time)
    (quorum : total.toNat + M < 3 * stake (fun v => balanceAt state v.toNat) voters)
    (countMargin : ∀ anc fin : BeaconState preset fork,
      lu.st.state.blockStates[target.root]? = some anc →
      (getCurrentEpoch anchorState < anc.finalizedCheckpoint.epoch →
        lu.st.state.blockStates[anc.finalizedCheckpoint.root]? = some fin) →
      (anc.finalizedCheckpoint.epoch ≤ getCurrentEpoch anchorState → fin = anchorState) →
      M = margin + pinReserve config state anc fin)
    (pin : ∀ anc fin : BeaconState preset fork,
      lu.st.state.blockStates[target.root]? = some anc →
      (getCurrentEpoch anchorState < anc.finalizedCheckpoint.epoch →
        lu.st.state.blockStates[anc.finalizedCheckpoint.root]? = some fin) →
      (anc.finalizedCheckpoint.epoch ≤ getCurrentEpoch anchorState → fin = anchorState) →
      total.toNat + (margin + pinReserve config state anc fin) <
        3 * stake (fun v => balanceAt state v.toNat) voters →
      lw.st.state.justifiedCheckpoint = target ∨ ∃ v ∈ voters, v ∉ participants ∧
        ∃ i, x.stamp i ≤ x.stamp (k + 1) ∧ ∃ m ∈ sentOf (x.cfg i), ∃ data,
          (v, data) ∈ statements config checks anchorState anchorBlock m ∧
          data.target = lw.st.state.justifiedCheckpoint ∧ data.slot < current) :
    lw.st.state.justifiedCheckpoint = target ∨ ∃ v ∈ voters, ∃ j data,
      ∃ lv : Framework.RealStsMulticastMultisetLog.Local _ _ _, ∃ tv,
      (x.cfg j).nodes v = some lv ∧ (x.cfg j).clock v = some tv ∧
      MaySign config checks sources anchorState anchorBlock assignment genesisTimeMs v
        tv lv.st.view lv.st.state data ∧
      data.target = lw.st.state.justifiedCheckpoint ∧
      slot ≤ data.slot ∧ data.slot < current := by
  have reached := (reachable_direct x (fun _ => Store.Reachable.anchor anchored) n u lu
    callerKnown).1
  -- The count's reserve reads the target block's state and that state's finalized state.
  obtain ⟨anc, ancOk⟩ := exists_blockState_of_currentTarget_direct x callerKnown reached targetOk
  obtain ⟨fin, finRead, finAnchor, -⟩ :=
    Store.Reachable.finalizedState_of_blockState reached sound anchorSlot params nonzero ancOk
  rw [countMargin anc fin ancOk finRead finAnchor] at quorum
  rcases pin anc fin ancOk finRead finAnchor quorum with
    eq | ⟨v, voter, unseen, i, iLe, m, sent, data, member, dataTarget, dataBefore⟩
  · exact .inl eq
  -- The voter is honest at the wire step and at the call, both within the window.
  have kTime := (stamp_of_tick_direct hclock hacts tick receiverClock).1
  have iTime : x.stamp i ≤ time := by
    have cast : (tw : ℝ) ≤ time := by exact_mod_cast receiverBound
    linarith
  have nTime : x.stamp n ≤ time := by
    have cast : (tu : ℝ) ≤ time := by exact_mod_cast callBound
    linarith [(tick_at_real_time x hclock hacts callerClock callTick).2]
  have honestI := UpHonest.not_adv (honest v voter) ordered iTime
  have honestN := UpHonest.not_adv (honest v voter) ordered nTime
  -- A voter outside the committees seen so far has its duty at or after the call's slot.
  obtain ⟨j, -, lv, tv, signerKnown, signerClock, duty⟩ :=
    exists_maySign_of_signed_direct x unforgeable sent member honestI
  have dutyCopy := duty
  obtain ⟨index, assigned, -⟩ := dutyCopy
  have epochSlot : data.target.epoch = computeEpochAtSlot preset slot := by
    rw [dataTarget, epoch]
  have low := boundary_le_of_duty duty (by rw [epochSlot]; exact firstOk)
  have after := duty_after_call_direct x anchored params.slots params.lookahead windows
    callerKnown callerClock callBound headOk callOk firstOk lastOk participantsOk honestN unseen
    low assigned
  exact .inr ⟨v, voter, j, data, lv, tv, signerKnown, signerClock, duty, dataTarget, after,
    dataBefore⟩

/-! ## The receiver's justified checkpoint and the confirmed root -/

/-- The receiver's justified checkpoint is comparable with the root, given the pin at the count.

The pin `pin` is the target-or-unseen-signer step at the caller's count, read at both ticks.

The call is at a slot start, and the receiver right after its tick, with restarts long before.

The receiver is up at a step reading the call's time, and the count up and honest throughout. -/
private theorem justified_comparable_of_pin_direct
    (x : Framework.RealStsMulticastMultisetLog.Exec
      (honestNode config checks sources anchorState anchorBlock assignment genesisTimeMs anchor))
    (unforgeable : UnforgeableOnRun x)
    (hclock : Framework.RealStsMulticastMultisetLog.ClockAtTime x.toObservedRun)
    (hacts : Framework.RealStsMulticastMultisetLog.ActsWithinSkew 0 x.toObservedRun)
    {Δ ΔW time T : ℕ} {anchorEpoch horizon : Epoch} {margin : ℕ}
    (anchored : getForkchoiceStore config anchorState anchorBlock = .ok anchor)
    (sound : Invariant anchorState) (anchorSlot : anchorBlock.slot = anchorState.slot)
    (anchorBoundary : isStartSlotAtEpoch preset anchorBlock.slot = .ok true)
    (slots : 0 < config.SLOT_DURATION_MS)
    (fits : DelayFits fork config genesisTimeMs Δ)
    (windows : AssignmentWindowAgreement x time)
    (params : DirectSafety.Parameters preset)
    (_incrementPositive : 0 < preset.EFFECTIVE_BALANCE_INCREMENT.toNat)
    (anchorOk : anchor.justifiedCheckpoint.epoch = anchorEpoch)
    (bounded : HonestStoreEpochsBounded x horizon time)
    (roots : HeldBlockStateRootsNonzero x time)
    (agree : ∀ a b i j la lb ta tb, (x.cfg i).nodes a = some la → (x.cfg i).clock a = some ta →
      ta ≤ time → (x.cfg j).nodes b = some lb → (x.cfg j).clock b = some tb → tb ≤ time →
      ∀ (r : Root) (left right : BeaconBlock preset fork),
      la.st.state.blocks[r]? = some left → lb.st.state.blocks[r]? = some right → left = right)
    (selected : SelectedCheckpointsAgree x horizon time)
    {anchorTime : UInt64}
    (anchorTimeOk : computeTimeAtSlotMs config genesisTimeMs anchorBlock.slot = .ok anchorTime)
    {since signLo : ℕ} (signLoAnchor : signLo ≤ anchorTime.toNat) (signLoSince : signLo ≤ since)
    (signRoom : ΔW ≤ signLo)
    (signed : JustifiedHonestlySigned x anchorEpoch (signLo - ΔW) since 0 time)
    {u : ValidatorIndex} {n : ℕ} (callTick : x.lbl n = .tick u)
    {lu : Framework.RealStsMulticastMultisetLog.Local _ _ _}
    (callerKnown : (x.cfg n).nodes u = some lu) {tu : ℕ}
    (callerClock : (x.cfg n).clock u = some tu)
    (callerRestarts : RestartsBefore x 0 ΔW n u)
    -- The caller came online by `since`, and is up at each slot start after it, up to the call.
    {oc tc : ℕ} (callerOnline : ComesOnlineAt x u oc tc) (callerStarted : tc ≤ since)
    (callerUp : UpAtSlotStarts x u since tu)
    -- It is restarted long enough before its ticks at those slot starts.
    (callerRestartsAt : RestartsFromSlots x 0 ΔW u since tu)
    (upToDate : UpToDate config checks sources tu lu.st.view lu.st.state)
    (atSlot : ∃ slot begin, lu.st.state.getCurrentSlot config = .ok slot ∧
      computeTimeAtSlotMs config genesisTimeMs slot = .ok begin ∧ tu = begin.toNat)
    {fcr : FastConfirmationStore} {head : ForkChoiceNode} {base root : Root}
    {callerEpoch : Epoch}
    (headOk : lu.st.state.getHead config = .ok head)
    (callerEpochOk : lu.st.state.getCurrentStoreEpoch config = .ok callerEpoch)
    (inputs : CallCheckpointInputs x 0 ΔW since margin anchor.finalizedCheckpoint.root u n fcr head
      base root time)
    (callLe : tu ≤ T) (high : T ≤ time)
    (baseCovers : HonestHeadsCover x 0 ΔW base since tu (time + 1))
    (covers : HonestHeadsCover x 0 ΔW root since tu T)
    (holds : HonestHoldsFrom x 0 ΔW root since tu time)
    {w : ValidatorIndex} {k : ℕ} (tick : x.lbl k = .tick w)
    (restarts : RestartsBefore x 0 ΔW k w)
    {lw : Framework.RealStsMulticastMultisetLog.Local _ _ _}
    (receiverKnown : (x.cfg (k + 1)).nodes w = some lw) {tw : ℕ}
    (receiverClock : (x.cfg (k + 1)).clock w = some tw)
    -- The receiver is restarted long enough before its ticks at the slot starts after `since`.
    (restartsSlots : RestartsFromSlots x 0 ΔW w since tw)
    -- It came online by `since`, and is up at each slot start after it, up to its reading.
    {ow tw₀ : ℕ} (receiverOnline : ComesOnlineAt x w ow tw₀) (receiverStarted : tw₀ ≤ since)
    (receiverUp : UpAtSlotStarts x w since tw) (atTime : tw = T)
    (ready : UpToDate config checks sources tw lw.st.view lw.st.state) {hd : ForkChoiceNode}
    (hdOk : lw.st.state.getHead config = .ok hd)
    (early : lw.st.state.justifiedCheckpoint.epoch ≤ callerEpoch)
    (pin : ∀ {state anc fin : BeaconState preset fork} {total : Gwei} {target : Checkpoint}
      {voters : Finset ValidatorIndex} {participants : Std.TreeSet ValidatorIndex} {slot : Slot}
      {epochStart : Slot} {begin : UInt64},
      lu.st.state.getPulledUpHeadState config head.root = .ok state →
      getTotalActiveBalance state = .ok total →
      lu.st.state.getCurrentTarget config head.root = .ok target →
      lu.st.state.blockStates[target.root]? = some anc →
      (getCurrentEpoch anchorState < anc.finalizedCheckpoint.epoch →
        lu.st.state.blockStates[anc.finalizedCheckpoint.root]? = some fin) →
      (anc.finalizedCheckpoint.epoch ≤ getCurrentEpoch anchorState → fin = anchorState) →
      anchorEpoch < callerEpoch → target.epoch = callerEpoch →
      computeStartSlotAtEpoch preset callerEpoch = .ok epochStart →
      computeTimeAtSlotMs config genesisTimeMs epochStart = .ok begin → begin.toNat ≤ time →
      (∀ v ∈ voters, v ∈ UpHonest x begin.toNat time ∧ v ∈ activeVoters state ∧
        (SignsTarget x v target (x.stamp n) ∨ v ∉ participants)) →
      total.toNat + (margin + pinReserve config state anc fin) <
        3 * stake (fun v => balanceAt state v.toNat) voters →
      lw.st.state.getCurrentSlot config = .ok slot →
      lw.st.state.justifiedCheckpoint.epoch = callerEpoch →
      lw.st.state.justifiedCheckpoint = target ∨
        ∃ v ∈ voters, v ∉ participants ∧ ∃ i, x.stamp i ≤ x.stamp (k + 1) ∧
          ∃ m ∈ sentOf (x.cfg i), ∃ data,
          (v, data) ∈ statements config checks anchorState anchorBlock m ∧
          data.target = lw.st.state.justifiedCheckpoint ∧ data.slot < slot) :
    lw.st.state.isAncestor
        ⟨lw.st.state.justifiedCheckpoint.root, .pending⟩ ⟨root, .pending⟩ = .ok true ∨
      lw.st.state.isAncestor ⟨root, .pending⟩
        ⟨lw.st.state.justifiedCheckpoint.root, .pending⟩ = .ok true := by
  have nBound : tu ≤ time := callLe.trans high
  have kBound : tw ≤ time := atTime ▸ high
  have positive : 0 < preset.SLOTS_PER_EPOCH.toNat := params.slots
  have forwardU := (forwardReachable_direct x (fun _ => Store.ForwardReachable.anchor anchored) n u
    lu callerKnown).1
  have forwardW := (forwardReachable_direct x (fun _ => Store.ForwardReachable.anchor anchored)
    (k + 1) w lw receiverKnown).1
  have sr := forwardU.reachable
  have rr := forwardW.reachable
  have common := agree u w n (k + 1) lu lw tu tw callerKnown callerClock nBound receiverKnown
    receiverClock kBound
  obtain ⟨checked, onChain, targetVotes, -, -, -⟩ := inputs lu tu callerKnown callerClock
  have rootAbove : lu.st.state.isAncestor head ⟨root, .pending⟩ = .ok true := by
    rw [Store.isAncestor_getHead_root headOk]
    exact onChain
  -- The caller restarted long before its call tick, so long before its last tick before it.
  have callerBase := baseCovers tu le_rfl (by omega) u n lu tu head callerKnown callerClock rfl
    (fun m mn tickM none lm knownM clockM same sub =>
      ⟨formL_of_restartsBefore_at_call x hclock hacts callTick callerKnown callerClock
        callerRestarts m mn tickM none lm knownM clockM same sub, callerRestartsAt,
        ⟨oc, tc, callerOnline, callerStarted⟩, callerUp⟩) upToDate headOk
  -- The receiver's last tick before its step is the tick right before it.
  have receiverLast : ∀ m < k + 1, x.lbl m = .tick w →
      (∀ j, m < j → j < k + 1 → x.lbl j ≠ .tick w) → ReceiverCondition x 0 ΔW w since m tw := by
    intro m mLt _ between
    rcases Nat.lt_succ_iff_lt_or_eq.mp mLt with lt | rfl
    · exact absurd tick (between k lt (Nat.lt_succ_self k))
    · exact ⟨restarts, restartsSlots, ⟨ow, tw₀, receiverOnline, receiverStarted⟩, receiverUp⟩
  have receiverBase := baseCovers tw (by omega) (by omega) w (k + 1) lw tw hd receiverKnown
    receiverClock rfl (fun m mLt mTick between _ _ _ _ _ => receiverLast m mLt mTick between)
    ready hdOk
  have receiverJ := Store.isAncestor_getHead hdOk
  obtain ⟨sb, sk⟩ := Store.held_of_isAncestor callerBase
  obtain ⟨rb, rk⟩ := Store.held_of_isAncestor rootAbove
  obtain ⟨rsb, rsk⟩ := Store.held_of_isAncestor receiverBase
  have seq := common _ _ _ sk rsk
  subst rsb
  obtain ⟨jb, jk⟩ := Store.held_of_isAncestor receiverJ
  -- The receiver holds the root, as it is read right after its tick with restarts long before.
  obtain ⟨rootBlock, known⟩ := holds w k lw tw tick receiverKnown receiverClock
    ⟨restarts, restartsSlots, ⟨ow, tw₀, receiverOnline, receiverStarted⟩, receiverUp⟩ (by omega)
    kBound ready
  -- Compare the base with the root before comparing the receiver's justification with the base.
  rcases Store.comparable_of_ancestors sk rk callerBase rootAbove with below | above
  · have copied := copy_ancestor anchorSlot sr rr common rsk below
    have supported := Store.isAncestor_trans rsk known receiverBase copied
    exact Store.comparable_of_ancestors jk known receiverJ supported
  have baseBelow := copy_ancestor anchorSlot sr rr common known above
  rcases Store.comparable_of_ancestors jk rsk receiverJ receiverBase with aboveJ | belowJ
  swap
  · exact .inr (Store.isAncestor_trans rsk jk baseBelow belowJ)
  by_cases reverse : lw.st.state.isAncestor ⟨base, .pending⟩
      ⟨lw.st.state.justifiedCheckpoint.root, .pending⟩ = .ok true
  · exact .inr (Store.isAncestor_trans rsk jk baseBelow reverse)
  -- The justified block strictly descends from the base.
  have baseStrict : sb.slot < jb.slot := by
    by_contra notLt
    obtain ⟨reached, walk, rooted⟩ := Store.getAncestor_of_isAncestor rsk aboveJ
    rw [Store.getAncestor_of_le jk (UInt64.not_lt.mp notLt), Except.ok.injEq] at walk
    rw [← walk] at rooted
    apply reverse
    rw [← show lw.st.state.justifiedCheckpoint.root = base from rooted]
    exact Store.isAncestor_self jk
  obtain ⟨epoch, slot, rootEpoch, baseEpoch, epochOk, slotOk, rootEpochOk, baseEpochOk,
    age, tests⟩ := checked
  have callerEq := Except.ok.inj (callerEpochOk.symm.trans epochOk)
  subst callerEpoch
  obtain ⟨current, currentOk, -, -⟩ := forwardW.slots_le_current slots (UInt64.le_of_eq anchorSlot)
  have currentEpochOk : lw.st.state.getCurrentStoreEpoch config =
      .ok (computeEpochAtSlot preset current) := by
    simp [Store.getCurrentStoreEpoch, currentOk, bind, Except.bind, pure, Except.pure]
  have cpHorizon : lw.st.state.justifiedCheckpoint.epoch ≤ horizon := UInt64.le_trans
    (forwardW.justified_epoch_le_current sound slots (UInt64.le_of_eq anchorSlot)
      currentEpochOk).1
    (bounded w (k + 1) lw tw receiverKnown receiverClock kBound _ currentEpochOk)
  -- The receiver's justification is after the anchor: the anchor's block is below every block.
  obtain ⟨anchorRoot, hashed, -, -, aj, -⟩ := getForkchoiceStore_anchor anchored
  have anchorEq : anchorEpoch = getCurrentEpoch anchorState := by rw [← anchorOk, aj]
  have afterAnchor : anchorEpoch < lw.st.state.justifiedCheckpoint.epoch := by
    have finalLower : getCurrentEpoch anchorState ≤ lw.st.state.finalizedCheckpoint.epoch := by
      rcases UInt64.le_total lw.st.state.finalizedCheckpoint.epoch
          (getCurrentEpoch anchorState) with le | le
      · exact UInt64.le_of_eq (rr.finalized_eq_anchor_of_epoch_le le).1.symm
      · exact le
    have lower := UInt64.le_trans finalLower (rr.finalized_le_justified sound)
    rw [← anchorEq] at lower
    by_contra old
    have eq := UInt64.le_antisymm (UInt64.not_lt.mp old) lower
    -- The receiver came online from the anchor store, whose justified checkpoint it then had.
    obtain ⟨m, mLe, l₀, startKnown, initial⟩ := exists_start_of_nodes x (k + 1) w lw receiverKnown
    obtain ⟨t₀, startClock⟩ := clock_of_known x (q := w) (i := m) (by rw [startKnown]; simp)
    have startBound : t₀ ≤ time := (own_clock_mono x startClock receiverClock mLe).trans kBound
    have zeroJ : l₀.st.state.justifiedCheckpoint = anchor.justifiedCheckpoint := by
      rw [initial]
    have same := selected w w (k + 1) m lw l₀ tw t₀ receiverKnown receiverClock kBound startKnown
      startClock startBound _ _ (.inl rfl) (.inl rfl) (by rw [zeroJ, eq, anchorOk]) cpHorizon
    rw [same, zeroJ, aj] at jk
    obtain ⟨r, hr, held⟩ := rr.anchor_known
    cases Except.ok.inj (hr.symm.trans hashed)
    rw [held, Option.some.injEq] at jk
    subst jb
    exact UInt64.not_le.mpr baseStrict (sr.anchorSlot_le (UInt64.le_of_eq anchorSlot) sk)
  -- An honest signer of the justified checkpoint places its block at its epoch boundary.
  obtain ⟨v, signerMem, signerUp, i, honest, iLe, m, sent, data, member, target, dataBefore⟩ :=
    signed w k lw tw current tick receiverKnown receiverClock (Nat.zero_le _) kBound ready
      currentOk afterAnchor
  obtain ⟨k', k'Lt, lv, tv, signerKnown, signerClock, duty⟩ :=
    exists_maySign_of_signed_direct x unforgeable sent member honest
  -- The signer's reading is at most the receiver's: both read one shared clock, at their steps.
  have k'Le : tv ≤ tw := by
    have signerTime := clock_le_stamp x hclock signerClock
    have wire : x.stamp k' ≤ x.stamp i := x.stamp_mono k'Lt.le
    have receiverTime := (stamp_of_tick_direct hclock hacts tick receiverClock).1
    have cast : (tv : ℝ) ≤ tw := by linarith
    exact_mod_cast cast
  have jkData : lw.st.state.blocks[data.target.root]? = some jb := by
    rw [target]
    exact jk
  obtain ⟨boundary, boundaryOk, cpBefore⟩ := checkpoint_slot_le_of_duty_direct x anchored
    anchorSlot anchorBoundary roots agree signerKnown signerClock receiverKnown receiverClock duty
    (by omega) kBound jkData
  have baseEpochEq : computeEpochAtSlot preset sb.slot = baseEpoch := by
    simpa [Store.getBlockEpoch, Store.block_ok_iff.mpr sk, bind, Except.bind, pure,
      Except.pure] using baseEpochOk
  have epochStrict : baseEpoch < data.target.epoch := by
    have lt := UInt64.lt_iff_toNat_lt.mp (UInt64.lt_of_lt_of_le baseStrict cpBefore)
    have boundaryNat := (computeStartSlotAtEpoch_ok_iff.mp boundaryOk).2
    rw [← baseEpochEq, UInt64.lt_iff_toNat_lt, computeEpochAtSlot, UInt64.toNat_div]
    exact (Nat.div_lt_iff_lt_mul positive).mpr (by omega)
  have epochEq : data.target.epoch = epoch := by
    have lt := UInt64.lt_iff_toNat_lt.mp epochStrict
    have le := UInt64.le_iff_toNat_le.mp early
    rw [← target] at le
    exact UInt64.toNat_inj.mp (by omega)
  have cpEpoch : lw.st.state.justifiedCheckpoint.epoch = epoch := target ▸ epochEq
  have boundaryEpochOk : computeStartSlotAtEpoch preset epoch = .ok boundary := epochEq ▸ boundaryOk
  obtain ⟨callSlot, callBegin, callSlotOk, callBeginOk, atCall⟩ := atSlot
  have callEq := Except.ok.inj (callSlotOk.symm.trans slotOk)
  subst callSlot
  have slotEpoch : computeEpochAtSlot preset slot = epoch := by
    simpa [Store.getCurrentStoreEpoch, slotOk, bind, Except.bind, pure, Except.pure] using epochOk
  -- An honest duty for the receiver's checkpoint from the call's slot on settles it.
  have viaDuty {v : ValidatorIndex} {k' : ℕ}
      {lv : Framework.RealStsMulticastMultisetLog.Local _ _ _}
      (signerKnown : (x.cfg k').nodes v = some lv) {tv : ℕ}
      (signerClock : (x.cfg k').clock v = some tv) {data : AttestationData}
      (duty : MaySign config checks sources anchorState anchorBlock assignment genesisTimeMs v
        tv lv.st.view lv.st.state data)
      (restarts : ∀ n (l : Framework.RealStsMulticastMultisetLog.Local _ _ _) t data,
          (x.cfg n).nodes v = some l → (x.cfg n).clock v = some t →
          MaySign config checks sources anchorState anchorBlock assignment genesisTimeMs v t
            l.st.view l.st.state data →
          tu ≤ t → t < T →
          ∀ m < n, x.lbl m = .tick v → (∀ j, m < j → j < n → x.lbl j ≠ .tick v) →
            ∀ lm : Framework.RealStsMulticastMultisetLog.Local _ _ _,
              (x.cfg (m + 1)).nodes v = some lm → (x.cfg (m + 1)).clock v = some t →
              lm.st.state = l.st.state → lm.st.view ⊆ l.st.view →
              ReceiverCondition x 0 ΔW v since m t)
      (dataTarget : data.target = lw.st.state.justifiedCheckpoint)
      (after : slot ≤ data.slot) (before : data.slot < current) :
      lw.st.state.isAncestor
          ⟨lw.st.state.justifiedCheckpoint.root, .pending⟩ ⟨root, .pending⟩ = .ok true ∨
        lw.st.state.isAncestor ⟨root, .pending⟩
          ⟨lw.st.state.justifiedCheckpoint.root, .pending⟩ = .ok true := by
    obtain ⟨low, lt⟩ := duty_window_of_slot_le_direct x fits callBeginOk receiverKnown
      receiverClock ready currentOk signerKnown signerClock duty after before
    have jk' : lw.st.state.blocks[data.target.root]? = some jb := by
      rw [dataTarget]
      exact jk
    have result := comparable_of_duty_direct x anchored anchorSlot anchorBoundary roots agree
      covers high signerKnown signerClock receiverKnown receiverClock duty restarts (by omega)
      (by omega) kBound known jk'
    rwa [dataTarget] at result
  have reachedU := forwardU.reachable
  -- The anchor block's slot starts by the call: the caller holds it, by its current slot.
  have anchorLeCall : anchorTime.toNat ≤ tu := by
    obtain ⟨_, -, anchorFound⟩ := reachedU.anchor_known
    obtain ⟨cur, curOk, blocksLe, -⟩ := (forwardReachable_direct x
      (fun _ => Store.ForwardReachable.anchor anchored) n u lu callerKnown).1.slots_le_current
      slots (UInt64.le_of_eq anchorSlot)
    rw [slotOk, Except.ok.injEq] at curOk
    subst curOk
    obtain ⟨anchorTime', anchorTimeOk', -, anchorLeBegin⟩ :=
      exists_timeAtSlotMs_of_le (blocksLe _ _ anchorFound) callBeginOk
    rw [anchorTimeOk, Except.ok.injEq] at anchorTimeOk'
    subst anchorTime'
    have := UInt64.le_iff_toNat_le.mp anchorLeBegin
    omega
  -- At the epoch's first slot, the justification's own signer votes from the call on.
  --
  -- It is in the moved honest set, so it meets the condition at its signings after the call.
  by_cases callBefore : slot ≤ boundary
  · exact viaDuty signerKnown signerClock duty
      (fun n l t data known clock may low lt =>
        signerCondition_of_upHonest x hclock hacts signRoom signLoSince signerMem signerUp n l t
          data known clock may (signLoAnchor.trans (anchorLeCall.trans low))
          (Nat.lt_of_lt_of_le lt high)) target
      (UInt64.le_trans callBefore (boundary_le_of_duty duty boundaryOk)) dataBefore
  have offStart : isStartSlotAtEpoch preset slot = .ok false := by
    unfold isStartSlotAtEpoch computeSlotsSinceEpochStart
    rw [slotEpoch, boundaryEpochOk]
    simp only [Except.mapError, bind, Except.bind, pure, Except.pure, Except.ok.injEq]
    apply decide_eq_false
    intro zero
    have below := UInt64.le_of_lt (UInt64.not_le.mp callBefore)
    have eqNat := congrArg UInt64.toNat zero
    rw [UInt64.toNat_sub_of_le _ _ below] at eqNat
    exact callBefore (UInt64.le_iff_toNat_le.mpr (by simpa using Nat.le_of_sub_eq_zero eqNat))
  -- The count's window starts at the first slot of the call's epoch, no later than the call.
  have startSlotOk : computeStartSlotAtEpoch preset (computeEpochAtSlot preset slot) =
      .ok boundary := by
    rw [slotEpoch]
    exact boundaryEpochOk
  obtain ⟨begin, beginOk, beginLe⟩ := epochBegin_le_direct startSlotOk callBeginOk
  have ordered : begin.toNat ≤ time := by omega
  -- The count carries the pin reserve of the call's pulled-up, target and finalized states.
  have nonzero := roots u n lu tu callerKnown callerClock nBound
  obtain ⟨roomB, sinceB, reservedB⟩ := targetVotes slot boundary begin slotOk offStart startSlotOk
    beginOk
  obtain ⟨M, count, countMargin⟩ := pinned_count_direct callerKnown sr sound anchorSlot params
    nonzero reservedB
  -- Off the first slot, a counted quorum pins the justification to the target, or an unseen voter.
  have numeric {state : BeaconState preset fork} {total : Gwei} {target' : Checkpoint}
      {first last : Slot} {participants : Std.TreeSet ValidatorIndex}
      {voters : Finset ValidatorIndex}
      (stateOk : lu.st.state.getPulledUpHeadState config head.root = .ok state)
      (totalOk : getTotalActiveBalance state = .ok total)
      (targetOk : lu.st.state.getCurrentTarget config head.root = .ok target')
      (targetEpochOk : lu.st.state.getCurrentStoreEpoch config = .ok target'.epoch)
      (firstOk : computeStartSlotAtEpoch preset (computeEpochAtSlot preset slot) = .ok first)
      (lastOk : subChecked slot 1 = .ok last)
      (participantsOk : lu.st.state.getCommitteesBetweenSlots head.root first last =
        .ok participants)
      (read : lu.st.state.getCheckpointBlock head.root target'.epoch = .ok target'.root)
      (members : ∀ v ∈ voters, v ∈ UpHonest x (since - ΔW) time ∧ UpAtSlotStarts x v since time ∧
        v ∈ (getActiveValidatorIndices state (getCurrentEpoch state)).toFinset ∧
        (SignsTarget x v target' (x.stamp n) ∨ v ∉ participants))
      {support : Gwei} (check : total.toNat < 3 * support.toNat)
      (bound : 3 * support.toNat + M ≤ 3 * stake (fun v => balanceAt state v.toNat) voters) :
      lw.st.state.isAncestor
          ⟨lw.st.state.justifiedCheckpoint.root, .pending⟩ ⟨root, .pending⟩ = .ok true ∨
        lw.st.state.isAncestor ⟨root, .pending⟩
          ⟨lw.st.state.justifiedCheckpoint.root, .pending⟩ = .ok true := by
    have targetEpoch : target'.epoch = epoch := Except.ok.inj (targetEpochOk.symm.trans epochOk)
    rcases eq_target_or_later_duty_of_pin_direct x unforgeable hclock hacts anchored anchorSlot
        sound params windows callTick callerKnown callerClock nBound nonzero headOk slotOk firstOk
        lastOk participantsOk tick receiverKnown receiverClock kBound
        (cpEpoch.trans slotEpoch.symm) targetOk (by omega)
        (fun v hv => (members v hv).1)
        (by omega)
        (fun _ _ ancOk finRead finAnchor => countMargin stateOk targetOk ancOk finRead finAnchor)
        (fun _ _ ancOk finRead finAnchor quorum => pin stateOk totalOk targetOk ancOk finRead
          finAnchor (cpEpoch ▸ afterAnchor) targetEpoch boundaryEpochOk beginOk ordered
          (fun v hv => ⟨UpHonest.mono (members v hv).1 (by omega) le_rfl, (members v hv).2.2⟩)
          quorum currentOk cpEpoch) with
      eq | ⟨v, voter, k', data, lv, tv, signerKnown, signerClock, duty, dataTarget, after,
        dataBefore⟩
    · rw [← eq] at read
      exact comparable_of_target_read anchorSlot sr rr common known jk onChain read
    · -- The voter is in the call's moved count, so it meets the condition at its votes after it.
      exact viaDuty signerKnown signerClock duty
        (fun n l t data known clock may low lt =>
          signerCondition_of_upHonest x hclock hacts (by omega) le_rfl (members v voter).1
            (members v voter).2.1 n l t data known clock may (by omega)
            (Nat.lt_of_lt_of_le lt high))
        dataTarget after dataBefore
  have baseNe : baseEpoch ≠ epoch := by
    rw [← epochEq]
    exact UInt64.ne_of_lt epochStrict
  by_cases rootCurrent : rootEpoch = epoch
  · have check : lu.st.state.willCurrentTargetBeJustified config head.root = .ok true := by
      rcases tests with old | current
      · exact (old.2.1 rootCurrent).elim
      · exact current.2.1 rootCurrent baseNe
    obtain ⟨state, total, support, -, -, stateOk, totalOk, supportOk, -, -, -⟩ :=
      Store.willCurrentTargetBeJustified_eq_ok_true_iff.mp check
    have twoThirds := Store.two_mul_le_three_mul_of_willCurrentTargetBeJustified stateOk totalOk
      supportOk check
    obtain ⟨target', slot', first, last, participants, voters, targetOk, slotOk', targetEpochOk,
      firstOk, lastOk, participantsOk, read, members, bound⟩ :=
      quorum_of_count_direct count callerKnown callerClock stateOk supportOk
    cases Except.ok.inj (slotOk'.symm.trans slotOk)
    have floor := UInt64.le_iff_toNat_le.mp (le_getTotalBalance (getTotalActiveBalance_ok totalOk))
    exact numeric stateOk totalOk targetOk targetEpochOk firstOk lastOk participantsOk read members
      (by omega) bound
  · have check : lu.st.state.willNoConflictingCheckpointBeJustified config head.root =
        .ok true := by
      rcases tests with old | current
      · exact (old.2.2.2 offStart).1
      · exact (current.2.2 rootCurrent).2 offStart
    obtain ⟨target0, target0Ok, _⟩ := bind_ok_iff.mp check
    rcases (Store.willNoConflictingCheckpointBeJustified_eq_ok_true_iff target0Ok).mp check with
      unrealized | ⟨state, total, support, thrice, stateOk, totalOk, supportOk, productOk, lt⟩
    · have targetOk := unrealized ▸ target0Ok
      obtain ⟨epoch', block, epochOk', read, eq⟩ := Store.getCurrentTarget_eq_ok_iff.mp targetOk
      cases Except.ok.inj (epochOk'.symm.trans epochOk)
      have same := selected w u (k + 1) n lw lu tw tu receiverKnown receiverClock kBound
        callerKnown callerClock nBound _ _ (.inl rfl) (.inr rfl) (by rw [eq, cpEpoch]) cpHorizon
      rw [same, eq] at jk ⊢
      exact comparable_of_target_read anchorSlot sr rr common known jk onChain read
    · obtain ⟨target', slot', first, last, participants, voters, targetOk, slotOk', targetEpochOk,
        firstOk, lastOk, participantsOk, read, members, bound⟩ :=
        quorum_of_count_direct count callerKnown callerClock stateOk supportOk
      cases Except.ok.inj (slotOk'.symm.trans slotOk)
      have productNat := (mulChecked_ok_iff.mp productOk).2
      have less := UInt64.lt_iff_toNat_lt.mp lt
      simp only [UInt64.toNat_ofNat] at productNat
      exact numeric stateOk totalOk targetOk targetEpochOk firstOk lastOk participantsOk read
        members (by omega) bound

/-- At a time `T`, an honest store's justified checkpoint is comparable with the confirmed root.

The call is a tick at a slot start; the receiver is read after its tick, up at the call's time.

The checkpoint is of the call's epoch or earlier, and one clock is shared by all.

Otherwise two honest stores collide on a block, or hold conflicting justified checkpoints. -/
theorem justified_comparable_of_checked_direct
    (x : Framework.RealStsMulticastMultisetLog.Exec
      (honestNode config checks sources anchorState anchorBlock assignment genesisTimeMs anchor))
    (unforgeable : UnforgeableOnRun x)
    (noCut : Framework.RealStsMulticastMultisetLog.NoCrashDuring x.toObservedRun)
    (hclock : Framework.RealStsMulticastMultisetLog.ClockAtTime x.toObservedRun)
    (hacts : Framework.RealStsMulticastMultisetLog.ActsWithinSkew 0 x.toObservedRun)
    {Δ ΔW time T : ℕ} {anchorEpoch horizon : Epoch} {margin : ℕ}
    {g : ForkedBeaconState preset}
    (anchored : getForkchoiceStore config anchorState anchorBlock = .ok anchor)
    (sound : Invariant anchorState) (anchorSlot : anchorBlock.slot = anchorState.slot)
    (anchorBoundary : isStartSlotAtEpoch preset anchorBlock.slot = .ok true)
    (slots : 0 < config.SLOT_DURATION_MS)
    (fits : DelayFits fork config genesisTimeMs Δ)
    (windows : AssignmentWindowAgreement x time)
    (params : DirectSafety.Parameters preset)
    (incrementPositive : 0 < preset.EFFECTIVE_BALANCE_INCREMENT.toNat)
    (anchorOk : anchor.justifiedCheckpoint.epoch = anchorEpoch)
    (bounded : HonestStoreEpochsBounded x horizon time)
    (roots : HeldBlockStateRootsNonzero x time)
    (absent : AnchorParentAbsent x time) (genesis : Genesis config checks g)
    (pre : Run config checks g ⟨fork, anchorState⟩)
    (heldEarly : HeldStatesBeforeUpgrade x time)
    (enough : HeldRunStakeFloor x pre horizon time)
    (terminal : HeldTerminalStakeFloor x horizon time)
    (pins : JustifiedPinned x anchorEpoch margin 0 time)
    {anchorTime : UInt64}
    (anchorTimeOk : computeTimeAtSlotMs config genesisTimeMs anchorBlock.slot = .ok anchorTime)
    {since signLo : ℕ} (signLoAnchor : signLo ≤ anchorTime.toNat) (signLoSince : signLo ≤ since)
    (signRoom : ΔW ≤ signLo)
    (signed : JustifiedHonestlySigned x anchorEpoch (signLo - ΔW) since 0 time)
    {u : ValidatorIndex} {n : ℕ} (callTick : x.lbl n = .tick u)
    {lu : Framework.RealStsMulticastMultisetLog.Local _ _ _}
    (callerKnown : (x.cfg n).nodes u = some lu) {tu : ℕ}
    (callerClock : (x.cfg n).clock u = some tu)
    (callerRestarts : RestartsBefore x 0 ΔW n u)
    -- The caller came online by `since`, and is up at each slot start after it, up to the call.
    {oc tc : ℕ} (callerOnline : ComesOnlineAt x u oc tc) (callerStarted : tc ≤ since)
    (callerUp : UpAtSlotStarts x u since tu)
    -- It is restarted long enough before its ticks at those slot starts.
    (callerRestartsAt : RestartsFromSlots x 0 ΔW u since tu)
    (upToDate : UpToDate config checks sources tu lu.st.view lu.st.state)
    (atSlot : ∃ slot begin, lu.st.state.getCurrentSlot config = .ok slot ∧
      computeTimeAtSlotMs config genesisTimeMs slot = .ok begin ∧ tu = begin.toNat)
    {fcr : FastConfirmationStore} {head : ForkChoiceNode} {base root : Root}
    {callerEpoch : Epoch}
    (headOk : lu.st.state.getHead config = .ok head)
    (callerEpochOk : lu.st.state.getCurrentStoreEpoch config = .ok callerEpoch)
    (inputs : CallCheckpointInputs x 0 ΔW since margin anchor.finalizedCheckpoint.root u n fcr head
      base root time)
    (callLe : tu ≤ T) (high : T ≤ time)
    (baseCovers : HonestHeadsCover x 0 ΔW base since tu (time + 1))
    (covers : HonestHeadsCover x 0 ΔW root since tu T)
    (holds : HonestHoldsFrom x 0 ΔW root since tu time)
    {w : ValidatorIndex} {k : ℕ} (tick : x.lbl k = .tick w)
    (restarts : RestartsBefore x 0 ΔW k w)
    {lw : Framework.RealStsMulticastMultisetLog.Local _ _ _}
    (receiverKnown : (x.cfg (k + 1)).nodes w = some lw) {tw : ℕ}
    (receiverClock : (x.cfg (k + 1)).clock w = some tw)
    -- The receiver is restarted long enough before its ticks at the slot starts after `since`.
    (restartsSlots : RestartsFromSlots x 0 ΔW w since tw)
    -- It came online by `since`, and is up at each slot start after it, up to its reading.
    {ow tw₀ : ℕ} (receiverOnline : ComesOnlineAt x w ow tw₀) (receiverStarted : tw₀ ≤ since)
    (receiverUp : UpAtSlotStarts x w since tw) (atTime : tw = T)
    (ready : UpToDate config checks sources tw lw.st.view lw.st.state) {hd : ForkChoiceNode}
    (hdOk : lw.st.state.getHead config = .ok hd)
    (early : lw.st.state.justifiedCheckpoint.epoch ≤ callerEpoch) :
    (lw.st.state.isAncestor
        ⟨lw.st.state.justifiedCheckpoint.root, .pending⟩ ⟨root, .pending⟩ = .ok true ∨
      lw.st.state.isAncestor ⟨root, .pending⟩
        ⟨lw.st.state.justifiedCheckpoint.root, .pending⟩ = .ok true) ∨
      HonestCollision x time ∨ CrossStoreJustifiedEvidence x pre time := by
  rcases blocksAgree_or_collision_direct x time with agree | collision
  swap
  · exact .inr (.inl collision)
  rcases selectedCheckpointsAgree_or_evidence_direct x anchored anchorSlot roots absent params
      genesis pre heldEarly enough terminal with selected | evidence
  swap
  · exact .inr (.inr evidence)
  exact .inl (justified_comparable_of_pin_direct x unforgeable hclock hacts anchored sound
    anchorSlot anchorBoundary slots fits windows params incrementPositive anchorOk bounded roots
    agree selected anchorTimeOk signLoAnchor signLoSince signRoom signed callTick callerKnown
    callerClock callerRestarts callerOnline callerStarted callerUp callerRestartsAt
    upToDate atSlot headOk callerEpochOk
    inputs callLe high baseCovers covers holds tick restarts receiverKnown receiverClock
    restartsSlots receiverOnline receiverStarted receiverUp atTime ready hdOk early
    (fun stateOk totalOk targetOk ancOk finRead finAnchor after targetEpoch startOk beginOk
        ordered members quorum currentOk cpEpoch =>
      (target_eq_or_unseen_signer_direct x unforgeable noCut hclock hacts slots pins callTick
        callerKnown callerClock (callLe.trans high) ⟨head, headOk, rfl⟩ stateOk totalOk
        callerEpochOk targetOk ancOk finRead finAnchor after targetEpoch startOk beginOk ordered
        members quorum tick receiverKnown receiverClock (Nat.zero_le _) (atTime ▸ high) ready
        currentOk cpEpoch).resolve_right (not_honestCollision_of_agree_direct agree)))

/-- By `time`, an up-to-date honest receiver justified at the target epoch has the call's target.

The call is a tick at a slot start, and the receiver is read right after a tick of its own.

The count is up and honest from the first slot of the target's epoch to `time`.

Otherwise two honest stores collide on a block, or give cross-store justified evidence. -/
theorem justified_eq_currentTarget_of_noConflictingCheckpoint_direct
    (x : Framework.RealStsMulticastMultisetLog.Exec
      (honestNode config checks sources anchorState anchorBlock assignment genesisTimeMs anchor))
    (unforgeable : UnforgeableOnRun x)
    (noCut : Framework.RealStsMulticastMultisetLog.NoCrashDuring x.toObservedRun)
    (hclock : Framework.RealStsMulticastMultisetLog.ClockAtTime x.toObservedRun)
    (hacts : Framework.RealStsMulticastMultisetLog.ActsWithinSkew 0 x.toObservedRun)
    {Δ ΔW time : ℕ} {horizon : Epoch} {margin : ℕ} {g : ForkedBeaconState preset}
    -- The anchor and its store: every honest store starts there, at an epoch boundary.
    (anchored : getForkchoiceStore config anchorState anchorBlock = .ok anchor)
    (anchorSlot : anchorBlock.slot = anchorState.slot)
    (anchorBoundary : isStartSlotAtEpoch preset anchorBlock.slot = .ok true)
    -- The slot duration is positive, the delay fits a slot, and stores agree on duty windows.
    (slots : 0 < config.SLOT_DURATION_MS) (fits : DelayFits fork config genesisTimeMs Δ)
    (windows : AssignmentWindowAgreement x time) (params : DirectSafety.Parameters preset)
    -- Through the limit, honest stores hold only blocks with nonzero state roots.
    (roots : HeldBlockStateRootsNonzero x time)
    -- Through the limit, no honest store holds the anchor's parent.
    (absent : AnchorParentAbsent x time)
    -- The anchor state comes from genesis by a run.
    (genesis : Genesis config checks g) (pre : Run config checks g ⟨fork, anchorState⟩)
    -- Honest store epochs are within the horizon, with the run and terminal stake floors.
    (storeBound : HonestStoreEpochsBounded x horizon time)
    (enough : HeldRunStakeFloor x pre horizon time)
    (terminal : HeldTerminalStakeFloor x horizon time)
    {u w : ValidatorIndex} {n k : ℕ} {head : ForkChoiceNode} {origin : Root} {target : Checkpoint}
    -- The call is a tick of the caller, whose store is read at the step the tick acts on.
    (callTick : x.lbl n = .tick u) {lu : Framework.RealStsMulticastMultisetLog.Local _ _ _}
    (callerKnown : (x.cfg n).nodes u = some lu) {tu : ℕ}
    (callerClock : (x.cfg n).clock u = some tu)
    -- The caller's head passes the no-conflict test for its current target.
    (headOk : lu.st.state.getHead config = .ok head)
    (check : lu.st.state.willNoConflictingCheckpointBeJustified config head.root = .ok true)
    (targetOk : lu.st.state.getCurrentTarget config head.root = .ok target)
    -- The call's count is reserved, up and honest from the first slot of the target's epoch.
    {since : ℕ}
    (reserved : ∀ epochStart begin, computeStartSlotAtEpoch preset target.epoch = .ok epochStart →
      computeTimeAtSlotMs config genesisTimeMs epochStart = .ok begin →
      ΔW ≤ since ∧ since ≤ begin.toNat ∧
        ReservedTargetVotes x since (since - ΔW) time margin u n head.root)
    -- The target is after the anchor's justified epoch.
    (afterAnchor : anchor.justifiedCheckpoint.epoch < target.epoch)
    -- The call is at the start of its slot.
    {callSlot : Slot} {callBegin : UInt64}
    (callOk : lu.st.state.getCurrentSlot config = .ok callSlot)
    (callBeginOk : computeTimeAtSlotMs config genesisTimeMs callSlot = .ok callBegin)
    (atCall : tu = callBegin.toNat)
    -- The origin is a block of the target epoch on the caller's head chain.
    (originEpochOk : lu.st.state.getBlockEpoch origin = .ok target.epoch)
    (descends : lu.st.state.isAncestor ⟨head.root, .pending⟩ ⟨origin, .pending⟩ = .ok true)
    -- Up-to-date honest heads descend from the origin from the call through the next epoch's start.
    {nextEpoch : Epoch} {first : Slot} {begin : UInt64}
    (nextOk : addChecked target.epoch 1 = .ok nextEpoch)
    (firstOk : computeStartSlotAtEpoch preset nextEpoch = .ok first)
    (beginOk : computeTimeAtSlotMs config genesisTimeMs first = .ok begin)
    (covers : HonestHeadsCover x 0 ΔW origin since tu (begin.toNat + 1))
    -- The caller's and the receiver's clocks read at most the limit there.
    (callBound : tu ≤ time)
    -- The receiver is read right after a tick of its own.
    (tick : x.lbl k = .tick w) {lw : Framework.RealStsMulticastMultisetLog.Local _ _ _}
    (receiverKnown : (x.cfg (k + 1)).nodes w = some lw) {tw : ℕ}
    (receiverClock : (x.cfg (k + 1)).clock w = some tw) (byTime : tw ≤ time)
    -- The receiver is up to date, and its justified checkpoint is of the target epoch.
    (ready : UpToDate config checks sources tw lw.st.view lw.st.state)
    (sameEpoch : lw.st.state.justifiedCheckpoint.epoch = target.epoch)
    (early : HeldStatesBeforeUpgrade x time)
    (pins : JustifiedPinned x anchor.justifiedCheckpoint.epoch margin 0 time) :
    lw.st.state.justifiedCheckpoint = target ∨ HonestCollision x time ∨
      CrossStoreJustifiedEvidence x pre time := by
  rcases blocksAgree_or_collision_direct x time with agree | collision
  swap
  · exact .inr (.inl collision)
  rcases selectedCheckpointsAgree_or_evidence_direct x anchored anchorSlot roots absent params
      genesis pre early enough terminal with selected | evidence
  swap
  · exact .inr (.inr evidence)
  left
  obtain ⟨sound, -, -⟩ := DirectSafety.run_justified_separated pre genesis
  have forwardU := (forwardReachable_direct x (fun _ => Store.ForwardReachable.anchor anchored) n u
    lu callerKnown).1
  have forwardW := (forwardReachable_direct x (fun _ => Store.ForwardReachable.anchor anchored)
    (k + 1) w lw receiverKnown).1
  have sr := forwardU.reachable
  have rr := forwardW.reachable
  have nonzero := roots u n lu tu callerKnown callerClock callBound
  -- The target carries the caller's store epoch, which is within the horizon.
  have epochOk : lu.st.state.getCurrentStoreEpoch config = .ok target.epoch := by
    obtain ⟨epoch, root, epochOk, -, eq⟩ := Store.getCurrentTarget_eq_ok_iff.mp targetOk
    rw [eq]
    exact epochOk
  have inHorizon := storeBound u n lu tu callerKnown callerClock callBound target.epoch epochOk
  have slotEpoch : target.epoch = computeEpochAtSlot preset callSlot := by
    have callEpochOk : lu.st.state.getCurrentStoreEpoch config =
        .ok (computeEpochAtSlot preset callSlot) := by
      simp [Store.getCurrentStoreEpoch, callOk, bind, Except.bind, pure, Except.pure]
    exact Except.ok.inj (epochOk.symm.trans callEpochOk)
  -- The count's window starts at the first slot of the target's epoch, no later than the call.
  have windowStartOk := computeStartSlotAtEpoch_computeEpochAtSlot (preset := preset) callSlot
  obtain ⟨windowBegin, windowBeginOk, windowBeginLe⟩ :=
    epochBegin_le_direct windowStartOk callBeginOk
  have ordered : windowBegin.toNat ≤ time := by omega
  have targetStartOk : computeStartSlotAtEpoch preset target.epoch =
      .ok (callSlot / preset.SLOTS_PER_EPOCH * preset.SLOTS_PER_EPOCH) := by
    rw [slotEpoch]
    exact windowStartOk
  obtain ⟨roomW, sinceW, reservedW⟩ := reserved _ _ targetStartOk windowBeginOk
  obtain ⟨M, count, countMargin⟩ := pinned_count_direct callerKnown sr sound anchorSlot params
    nonzero reservedW
  rcases quorum_of_no_conflicting_checkpoint_direct count callerKnown callerClock check with
    unrealized | ⟨state, total, target', slot, epochStart, last, participants, voters, stateOk,
      totalOk, targetOk', slotOk, -, epochStartOk, lastOk, participantsOk, read, members, quorum⟩
  -- The target is the caller's unrealized justified checkpoint, of the receiver's epoch.
  · have same := Except.ok.inj (targetOk.symm.trans unrealized)
    have agreed := selected w u (k + 1) n lw lu tw tu receiverKnown receiverClock byTime
      callerKnown callerClock callBound _ _ (.inl rfl) (.inr rfl)
      (by rw [← same, sameEpoch]) (sameEpoch ▸ inHorizon)
    exact agreed.trans same.symm
  have targetEq := Except.ok.inj (targetOk'.symm.trans targetOk)
  subst target'
  have slotEq := Except.ok.inj (slotOk.symm.trans callOk)
  subst slot
  obtain ⟨current, currentOk, -, -⟩ := forwardW.slots_le_current slots (UInt64.le_of_eq anchorSlot)
  -- The pin at the caller's count gives the target, or an honest duty after the call.
  rcases eq_target_or_later_duty_of_pin_direct x unforgeable hclock hacts anchored anchorSlot sound
      params windows callTick callerKnown callerClock callBound nonzero headOk callOk epochStartOk
      lastOk participantsOk tick receiverKnown receiverClock byTime (sameEpoch.trans slotEpoch)
      targetOk (by omega) (fun v hv => (members v hv).1) quorum
      (fun _ _ ancOk finRead finAnchor => countMargin stateOk targetOk ancOk finRead finAnchor)
      (fun _ _ ancOk finRead finAnchor quorum =>
        (target_eq_or_unseen_signer_direct x unforgeable noCut hclock hacts slots pins callTick
          callerKnown callerClock callBound ⟨head, headOk, rfl⟩ stateOk totalOk epochOk targetOk
          ancOk finRead finAnchor afterAnchor rfl targetStartOk windowBeginOk ordered
          (fun v hv => ⟨UpHonest.mono (members v hv).1 (by omega) le_rfl, (members v hv).2.2⟩)
          quorum tick receiverKnown receiverClock (Nat.zero_le _) byTime ready currentOk
          sameEpoch).resolve_right (not_honestCollision_of_agree_direct agree)) with
    eq | ⟨v, voter, j, data, lv, tv, signerKnown, signerClock, duty, dataTarget, after, before⟩
  · exact eq
  -- The duty falls between the call and the receiver's tick, so by the limit.
  obtain ⟨low, high⟩ := duty_window_of_slot_le_direct x fits callBeginOk receiverKnown
    receiverClock ready currentOk signerKnown signerClock duty after before
  have jBound : tv ≤ time := by omega
  have dataEpoch : data.target.epoch = target.epoch := by rw [dataTarget, sameEpoch]
  -- The duty's slot is of the target epoch, so before the next epoch's first slot.
  have dutyCopy := duty
  obtain ⟨_, -, deadline, -, -, made, -⟩ := dutyCopy
  obtain ⟨_, _, _, _, _, _, _, _, dataOk⟩ := made
  have slotOfEpoch := target_epoch_eq_of_getAttestationData dataOk
  have slotLt : data.slot < first := by
    have nextNat := (addChecked_ok_iff.mp nextOk).2
    have firstNat := (computeStartSlotAtEpoch_ok_iff.mp firstOk).2
    have epochNat := congrArg UInt64.toNat (dataEpoch.symm.trans slotOfEpoch)
    simp only [computeEpochAtSlot, UInt64.toNat_div] at epochNat
    simp only [UInt64.toNat_one] at nextNat
    rw [UInt64.lt_iff_toNat_lt, firstNat, nextNat, epochNat]
    exact Nat.lt_mul_of_div_lt (Nat.lt_succ_self _) params.slots
  -- The duty's deadline plus the delay is by the start of that slot, so the duty is covered.
  have covered : tv + Δ ≤ begin.toNat :=
    fits.deadline_add_le deadline (computeSlotAtTimeMs_computeTimeAtSlotMs slots beginOk) slotLt
  -- The receiver holds its justified block: the anchor's zero state root is excluded.
  obtain ⟨justifiedBlock, justifiedKnown⟩ :
      ∃ b, lw.st.state.blocks[lw.st.state.justifiedCheckpoint.root]? = some b := by
    rcases rr.checkpoints_known sound (UInt64.le_of_eq anchorSlot) params.slots
        (by have := params.roots; omega) (checkpoint := lw.st.state.justifiedCheckpoint)
        (by simp) with ⟨-, -, known⟩ | ⟨-, known⟩ | zero
    · rw [Std.TreeMap.contains_eq_isSome_getElem?] at known
      exact Option.isSome_iff_exists.mp known
    · rw [Std.TreeMap.contains_eq_isSome_getElem?] at known
      exact Option.isSome_iff_exists.mp known
    · rw [rr.anchorState_root, Except.ok.injEq] at zero
      exact absurd zero (anchor_stateRoot_nonzero_direct anchored roots receiverKnown receiverClock
        byTime)
  have checkpointKnown : lw.st.state.blocks[data.target.root]? = some justifiedBlock := by
    rw [dataTarget]
    exact justifiedKnown
  -- The voter is in the call's moved count, so it meets the condition at its votes after the call.
  have signerCondition := signerCondition_of_upHonest x hclock hacts roomW le_rfl
    (members v voter).1 (members v voter).2.1 j lv tv data signerKnown signerClock duty (by omega)
    (by omega)
  -- The signer reads the duty's target on a head above the origin.
  obtain ⟨signerHead, supports, signerRead⟩ := signerHead_of_duty_direct x anchored anchorSlot
    anchorBoundary roots covers signerKnown signerClock receiverKnown duty signerCondition
    (by omega) (by omega) jBound checkpointKnown
  -- The caller's target read carries to that head at the target epoch.
  have sv := (reachable_direct x (fun _ => Store.Reachable.anchor anchored) j v lv signerKnown).1
  obtain ⟨originBlock, originHeld⟩ := Store.held_of_isAncestor descends
  have originEpoch : computeEpochAtSlot preset originBlock.slot = target.epoch := by
    simpa [Store.getBlockEpoch, Store.block_ok_iff.mpr originHeld, bind, Except.bind, pure,
      Except.pure] using originEpochOk
  have carried := Store.getCheckpointBlock_of_shared_origin sr sv anchorSlot
    (agree u v n j lu lv tu tv callerKnown callerClock callBound signerKnown signerClock jBound)
    read originHeld descends originEpoch supports
  rw [dataEpoch] at signerRead
  have rootEq := Except.ok.inj (signerRead.symm.trans carried)
  rw [← dataTarget]
  cases data_target : data.target
  cases target
  simp only [data_target] at dataEpoch rootEq
  simp only [dataEpoch, rootEq]

/-! ## The voters of a call pin the justification -/

section PinSetting

open DirectSafety PinDrift

/-- The voters of a call pin the justified checkpoints of the call's epoch.

The receivers are read right after a tick of their own, and one clock is shared by all. -/
theorem justifiedPinned_of_setting_direct
    (x : Framework.RealStsMulticastMultisetLog.Exec
      (honestNode config checks sources anchorState anchorBlock assignment genesisTimeMs anchor))
    (hclock : Framework.RealStsMulticastMultisetLog.ClockAtTime x.toObservedRun)
    (hacts : Framework.RealStsMulticastMultisetLog.ActsWithinSkew 0 x.toObservedRun)
    {g : ForkedBeaconState preset} {horizon anchorEpoch : Epoch} {margin first last : ℕ}
    (bls : checks = .bls)
    (anchored : getForkchoiceStore config anchorState anchorBlock = .ok anchor)
    (anchorSlot : anchorBlock.slot = anchorState.slot)
    (anchorEpochOk : anchor.justifiedCheckpoint.epoch = anchorEpoch)
    (anchorHeader : anchorState.latestBlockHeader.slot = anchorBlock.slot ∧
      anchorState.latestBlockHeader.proposerIndex = anchorBlock.proposerIndex ∧
      anchorState.latestBlockHeader.parentRoot = anchorBlock.parentRoot ∧
      SszType.hashTreeRoot anchorBlock.body = .ok anchorState.latestBlockHeader.bodyRoot)
    (anchorZero : anchorState.latestBlockHeader.stateRoot = Vector.replicate 32 0)
    (parameters : DirectSafety.Parameters preset)
    (delay : preset.InclusionDelayPositive)
    (genesis : Genesis config checks g) (pre : Run config checks g ⟨fork, anchorState⟩)
    (roots : HeldBlockStateRootsNonzero x last) (absent : AnchorParentAbsent x last)
    (bounded : HonestStoreEpochsBounded x horizon last)
    (enough : HeldRunStakeFloor x pre horizon last)
    (terminal : HeldTerminalStakeFloor x horizon last)
    (unslashed : HonestCountedStatesUnslashed x last)
    -- The receiver's justified chain agrees with the caller's finalized checkpoint at its epoch.
    --
    -- This agreement is required only if the receiver's justified epoch reaches that epoch.
    (finality : ∀ a b i j la lb ta tb, (x.cfg i).nodes a = some la →
      (x.cfg i).clock a = some ta → ta ≤ last → (x.cfg j).nodes b = some lb →
      (x.cfg j).clock b = some tb → tb ≤ last →
      la.st.state.finalizedCheckpoint.epoch ≤ lb.st.state.justifiedCheckpoint.epoch →
      lb.st.state.getCheckpointBlock lb.st.state.justifiedCheckpoint.root
        la.st.state.finalizedCheckpoint.epoch = .ok la.st.state.finalizedCheckpoint.root)
    -- The a priori guard holds at the selected head's finalized state, within the withdrawal delay.
    (guarded : PinGuarded x last)
    -- The theorem covers only `pectra ≤ fork < glamsterdam`.
    (preGloas : fork < .glamsterdam) (electra : .pectra ≤ fork)
    (forkWindow : ∀ next ∈ config.nextFork fork, horizon.toNat < next.2.toNat)
    (bands : preset.IncrementWithinUpwardBand) (caps : CapOrder preset)
    (exitWindow : preset.SeedLookaheadAtLeastThree)
    (maxAligned : MaxEffectiveBalancesAligned preset)
    (long : 1 < preset.SLOTS_PER_EPOCH)
    (facts : PinPresetFacts preset) :
    -- Take honest voters with more than a third of the sum of the total, margin and pin reserve.
    --
    -- A justified checkpoint of the call's epoch then has a signer among them.
    --
    -- Otherwise two honest stores collide.
    JustifiedPinned x anchorEpoch margin first last := by
  subst bls
  obtain ⟨sound, -, -⟩ := DirectSafety.run_justified_separated pre genesis
  have positive : 0 < preset.SLOTS_PER_EPOCH.toNat := by have := parameters.slots; omega
  have twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat := by
    have := UInt64.lt_iff_toNat_lt.mp long
    simp only [UInt64.toNat_one] at this
    omega
  intro u n lu tu head pulled total epoch voters callerKnown callerClock callTime headRead pulledOk
    totalOk epochOk target anc fin targetOk ancOk finHeld finAnchor epochStart begin startOk
    beginOk ordered votersOk quorum w k lw tw slot tick receiverKnown receiverClock _ high _
    slotOk justifiedEpoch afterAnchorEpoch
  have slots := Store.slotDuration_pos slotOk
  have heldEarly := heldStatesBeforeUpgrade_of_bounded_direct x anchored anchorSlot slots positive
    forkWindow bounded
  obtain agree | collision := blocksAgree_or_collision_direct x last
  swap
  · exact .inr collision
  left
  obtain ⟨node, nodeOk, rfl⟩ := headRead
  by_cases lag : (getCurrentEpoch pulled).toNat + 2 - (getCurrentEpoch fin).toNat ≤
      config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat
  swap
  · have bound := voterStake_le_deepReserve (anc := anc) preGloas
      (fun {_} hv => (votersOk _ hv).2) lag
    omega
  obtain ⟨anchorRoot, -, -, -, anchorJustified, -⟩ := getForkchoiceStore_anchor anchored
  have anchorEpochEq : getCurrentEpoch anchorState = anchorEpoch := by
    rw [← anchorEpochOk, anchorJustified]
  have later : getCurrentEpoch anchorState < lw.st.state.justifiedCheckpoint.epoch := by
    rw [anchorEpochEq, justifiedEpoch]
    exact afterAnchorEpoch
  have reachedA := (forwardReachableWith_direct x (anchorState := anchorState)
    (anchorBlock := anchorBlock) (fun _ => Store.ForwardReachableWith.anchor anchored) n u lu
      callerKnown).1
  have reachedB := (forwardReachableWith_direct x (anchorState := anchorState)
    (anchorBlock := anchorBlock) (fun _ => Store.ForwardReachableWith.anchor anchored) (k + 1) w
      lw receiverKnown).1
  have nonzeroA := roots u n lu tu callerKnown callerClock callTime
  have targetEpoch : target.epoch = epoch := Store.epoch_eq_of_getCurrentTarget epochOk targetOk
  -- The caller's finalized epoch is at most its store's epoch, which is the receiver's justified.
  have finalizedLe : lu.st.state.finalizedCheckpoint.epoch ≤ epoch :=
    UInt64.le_trans (reachedA.reachable.finalized_le_justified sound)
      (reachedA.forwardReachable.justified_epoch_le_current sound slots
        (UInt64.le_of_eq anchorSlot) epochOk).1
  have justifiedLe : lu.st.state.finalizedCheckpoint.epoch ≤
      lw.st.state.justifiedCheckpoint.epoch := justifiedEpoch ▸ finalizedLe
  have ancLe : anc.finalizedCheckpoint.epoch ≤ lu.st.state.finalizedCheckpoint.epoch :=
    ((reachedA.reachable.ordered_finalized sound).2) ancOk
  obtain ⟨-, -, -, ancReads⟩ :=
    Store.Reachable.finalizedState_of_blockState reachedA.reachable sound anchorSlot parameters
      nonzeroA ancOk
  -- The counted voters are honest right after the receiver's tick, which is within the window.
  have receiverTime := (stamp_of_tick_direct hclock hacts tick receiverClock).1
  have tickTime : x.stamp (k + 1) ≤ last := by
    rw [receiverTime]
    exact_mod_cast high
  have honestAt : ∀ v ∈ voters, v ∉ (x.cfg (k + 1)).adv :=
    fun v member => UpHonest.not_adv (votersOk v member).1 ordered tickTime
  have common := agree u w n (k + 1) lu lw tu tw callerKnown callerClock callTime receiverKnown
    receiverClock high
  have signed := justifiedSigned_at_direct x (epoch := getCurrentEpoch anchorState) anchored
    anchorSlot anchorHeader anchorZero slots parameters delay genesis pre roots absent
    heldEarly bounded enough terminal (UInt64.le_refl _) receiverKnown receiverClock high slotOk
    later (· ∈ voters)
    fun root base state totalC held shape rootRead _ justifiedLe' near inside totalOkC => by
    -- The receiver's chain at the counting root passes the finalized block of the target state.
    have finReadRoot : getCurrentEpoch anchorState < anc.finalizedCheckpoint.epoch →
        lw.st.state.getCheckpointBlock root anc.finalizedCheckpoint.epoch =
          .ok anc.finalizedCheckpoint.root := by
      intro laterAnc
      have justifiedRead := pin_finRead reachedA.reachable reachedB.reachable anchorSlot
        (absent u n lu tu callerKnown callerClock callTime) common
        (finality u u n n lu lu tu tu callerKnown callerClock callTime callerKnown callerClock
          callTime (reachedA.reachable.finalized_le_justified sound))
        (finality u w n (k + 1) lu lw tu tw callerKnown callerClock callTime receiverKnown
          receiverClock high justifiedLe) nodeOk epochOk targetOk ancLe (ancReads laterAnc)
        finalizedLe
      rw [Store.getCheckpointBlock_trans rootRead (UInt64.le_trans ancLe justifiedLe)]
      exact justifiedRead
    have counts : CountedState lw.st.state config state :=
      ⟨root, base, held, shape.imp id fun ⟨slot', childRoot, child, found, parent, le, ok⟩ =>
        ⟨.bls, slot', childRoot, child, found, parent, le, ok⟩⟩
    obtain ⟨pulledEpoch, split, ⟨toFin⟩, ⟨fromFin⟩, ⟨toPulled⟩, ⟨toCounted⟩, finalizedS,
        laterS⟩ :=
      setting_runs_of_call_direct x anchored anchorSlot positive genesis pre forkWindow bounded
        callerKnown callerClock callTime pulledOk targetOk ancOk finHeld finAnchor ancReads
        receiverKnown receiverClock high common held
        (shape.imp id fun ⟨slot', _, _, _, _, _, ok⟩ => ⟨slot', ok⟩) finReadRoot
        (by rw [targetEpoch, ← justifiedEpoch]; exact justifiedLe')
        (UInt64.le_iff_toNat_le.mpr inside)
    have nearPulled : (getCurrentEpoch state).toNat ≤ (getCurrentEpoch pulled).toNat + 1 := by
      rw [pulledEpoch, targetEpoch]
      rw [justifiedEpoch] at near
      exact near
    have guard := guarded u n lu tu node pulled anc fin target callerKnown callerClock callTime
      nodeOk pulledOk targetOk ancOk finHeld finAnchor lag
    have setting : Setting config .bls g split fin pulled anc state voters :=
      ⟨genesis, ⟨toFin⟩, ⟨fromFin⟩, ⟨toPulled⟩, ⟨toCounted⟩, preGloas, electra, bands, caps,
        exitWindow, parameters, maxAligned, twoSlots, lag, ⟨total, totalOk⟩,
        facts, guard, finalizedS, laterS, nearPulled,
        fun v member => ⟨(votersOk v member).2,
          unslashed w (k + 1) lw tw state receiverKnown receiverClock high counts v
            (honestAt v member)⟩⟩
    have pin := PinDrift.le_pinReserve setting totalOkC totalOk
    have splitStake := Finset.sum_filter_add_sum_filter_not (quorumVoters state) (· ∈ voters)
      (fun v => balanceAt state v.toNat)
    unfold Models.stake at pin quorum ⊢
    beta_reduce at pin quorum ⊢
    omega
  obtain ⟨v, voter, i, before, m, sent, data, member, target', slotLt⟩ := signed
  exact ⟨v, voter, i, before, m, sent, data, member, target', slotLt⟩

section Deployed

variable {g : ForkedBeaconState preset} {horizon anchorEpoch : Epoch} {margin first last : ℕ}
  (x : Framework.RealStsMulticastMultisetLog.Exec
    (honestNode config checks sources anchorState anchorBlock assignment genesisTimeMs anchor))
  (hclock : Framework.RealStsMulticastMultisetLog.ClockAtTime x.toObservedRun)
  (hacts : Framework.RealStsMulticastMultisetLog.ActsWithinSkew 0 x.toObservedRun)
  (bls : checks = .bls)
  (anchored : getForkchoiceStore config anchorState anchorBlock = .ok anchor)
  (anchorSlot : anchorBlock.slot = anchorState.slot)
  (anchorEpochOk : anchor.justifiedCheckpoint.epoch = anchorEpoch)
  (anchorHeader : anchorState.latestBlockHeader.slot = anchorBlock.slot ∧
    anchorState.latestBlockHeader.proposerIndex = anchorBlock.proposerIndex ∧
    anchorState.latestBlockHeader.parentRoot = anchorBlock.parentRoot ∧
    SszType.hashTreeRoot anchorBlock.body = .ok anchorState.latestBlockHeader.bodyRoot)
  (anchorZero : anchorState.latestBlockHeader.stateRoot = Vector.replicate 32 0)
  (genesis : Genesis config checks g) (pre : Run config checks g ⟨fork, anchorState⟩)
  (roots : HeldBlockStateRootsNonzero x last) (absent : AnchorParentAbsent x last)
  (bounded : HonestStoreEpochsBounded x horizon last)
  (enough : HeldRunStakeFloor x pre horizon last)
  (terminal : HeldTerminalStakeFloor x horizon last)
  (unslashed : HonestCountedStatesUnslashed x last)
  (finality : ∀ a b i j la lb ta tb, (x.cfg i).nodes a = some la →
    (x.cfg i).clock a = some ta → ta ≤ last → (x.cfg j).nodes b = some lb →
    (x.cfg j).clock b = some tb → tb ≤ last →
    la.st.state.finalizedCheckpoint.epoch ≤ lb.st.state.justifiedCheckpoint.epoch →
    lb.st.state.getCheckpointBlock lb.st.state.justifiedCheckpoint.root
      la.st.state.finalizedCheckpoint.epoch = .ok la.st.state.finalizedCheckpoint.root)
  (guarded : PinGuarded x last)
  (preGloas : fork < .glamsterdam) (electra : .pectra ≤ fork)
  (forkWindow : ∀ next ∈ config.nextFork fork, horizon.toNat < next.2.toNat)

include hclock hacts bls anchored anchorSlot anchorEpochOk anchorHeader anchorZero genesis pre
  roots absent bounded enough terminal unslashed finality guarded preGloas electra forkWindow

/-- On the mainnet preset, the voters of a call pin the justified checkpoints of its epoch.

From Electra until Gloas this assumes cross-store finality and the guard for the selected head.

The receivers are read right after a tick of their own, and one clock is shared by all. -/
theorem justifiedPinned_of_setting_direct.mainnet (mainnet : preset = Preset.mainnet) :
    JustifiedPinned x anchorEpoch margin first last := by
  subst mainnet
  exact justifiedPinned_of_setting_direct x hclock hacts bls anchored anchorSlot anchorEpochOk
    anchorHeader anchorZero ⟨by decide, by decide, by decide⟩
    Preset.inclusionDelayPositive_mainnet genesis pre roots absent bounded enough terminal
    unslashed finality guarded preGloas electra forkWindow Preset.incrementWithinUpwardBand_mainnet
    CapOrder.mainnet Preset.seedLookaheadAtLeastThree_mainnet maxEffectiveBalancesAligned_mainnet
    (by decide) PinPresetFacts.mainnet

/-- On the minimal preset, the voters of a call pin the justified checkpoints of its epoch.

From Electra until Gloas this assumes cross-store finality and the guard for the selected head.

The receivers are read right after a tick of their own, and one clock is shared by all. -/
theorem justifiedPinned_of_setting_direct.minimal (minimal : preset = Preset.minimal) :
    JustifiedPinned x anchorEpoch margin first last := by
  subst minimal
  exact justifiedPinned_of_setting_direct x hclock hacts bls anchored anchorSlot anchorEpochOk
    anchorHeader anchorZero ⟨by decide, by decide, by decide⟩
    Preset.inclusionDelayPositive_minimal genesis pre roots absent bounded enough terminal
    unslashed finality guarded preGloas electra forkWindow Preset.incrementWithinUpwardBand_minimal
    CapOrder.minimal Preset.seedLookaheadAtLeastThree_minimal maxEffectiveBalancesAligned_minimal
    (by decide) PinPresetFacts.minimal

end Deployed

/-- From Electra until Gloas, the setting gives the main theorem's pin and held-state fork bound.

The call is a tick at a slot start, and the receiver is read right after a tick of its own.

The setting is BLS checks, anchor-header conditions, positive inclusion delay and the fork window.

It adds no honest slashing in counted states, cross-store finality, pin guard and preset facts. -/
theorem justified_eq_currentTarget_of_noConflictingCheckpoint_of_setting_direct
    (x : Framework.RealStsMulticastMultisetLog.Exec
      (honestNode config checks sources anchorState anchorBlock assignment genesisTimeMs anchor))
    (unforgeable : UnforgeableOnRun x)
    (noCut : Framework.RealStsMulticastMultisetLog.NoCrashDuring x.toObservedRun)
    (hclock : Framework.RealStsMulticastMultisetLog.ClockAtTime x.toObservedRun)
    (hacts : Framework.RealStsMulticastMultisetLog.ActsWithinSkew 0 x.toObservedRun)
    {Δ ΔW time : ℕ} {horizon : Epoch} {margin : ℕ} {g : ForkedBeaconState preset}
    (anchored : getForkchoiceStore config anchorState anchorBlock = .ok anchor)
    (anchorSlot : anchorBlock.slot = anchorState.slot)
    (anchorBoundary : isStartSlotAtEpoch preset anchorBlock.slot = .ok true)
    (fits : DelayFits fork config genesisTimeMs Δ)
    (windows : AssignmentWindowAgreement x time) (params : DirectSafety.Parameters preset)
    (roots : HeldBlockStateRootsNonzero x time) (absent : AnchorParentAbsent x time)
    (genesis : Genesis config checks g) (pre : Run config checks g ⟨fork, anchorState⟩)
    (storeBound : HonestStoreEpochsBounded x horizon time)
    (enough : HeldRunStakeFloor x pre horizon time)
    (terminal : HeldTerminalStakeFloor x horizon time)
    {u w : ValidatorIndex} {n k : ℕ} {head : ForkChoiceNode} {origin : Root} {target : Checkpoint}
    (callTick : x.lbl n = .tick u) {lu : Framework.RealStsMulticastMultisetLog.Local _ _ _}
    (callerKnown : (x.cfg n).nodes u = some lu) {tu : ℕ}
    (callerClock : (x.cfg n).clock u = some tu)
    (headOk : lu.st.state.getHead config = .ok head)
    (check : lu.st.state.willNoConflictingCheckpointBeJustified config head.root = .ok true)
    (targetOk : lu.st.state.getCurrentTarget config head.root = .ok target)
    {since : ℕ}
    (reserved : ∀ epochStart begin, computeStartSlotAtEpoch preset target.epoch = .ok epochStart →
      computeTimeAtSlotMs config genesisTimeMs epochStart = .ok begin →
      ΔW ≤ since ∧ since ≤ begin.toNat ∧
        ReservedTargetVotes x since (since - ΔW) time margin u n head.root)
    (afterAnchor : anchor.justifiedCheckpoint.epoch < target.epoch)
    {callSlot : Slot} {callBegin : UInt64}
    (callOk : lu.st.state.getCurrentSlot config = .ok callSlot)
    (callBeginOk : computeTimeAtSlotMs config genesisTimeMs callSlot = .ok callBegin)
    (atCall : tu = callBegin.toNat)
    (originEpochOk : lu.st.state.getBlockEpoch origin = .ok target.epoch)
    (descends : lu.st.state.isAncestor ⟨head.root, .pending⟩ ⟨origin, .pending⟩ = .ok true)
    {nextEpoch : Epoch} {first : Slot} {begin : UInt64}
    (nextOk : addChecked target.epoch 1 = .ok nextEpoch)
    (firstOk : computeStartSlotAtEpoch preset nextEpoch = .ok first)
    (beginOk : computeTimeAtSlotMs config genesisTimeMs first = .ok begin)
    (covers : HonestHeadsCover x 0 ΔW origin since tu (begin.toNat + 1))
    (callBound : tu ≤ time)
    (tick : x.lbl k = .tick w) {lw : Framework.RealStsMulticastMultisetLog.Local _ _ _}
    (receiverKnown : (x.cfg (k + 1)).nodes w = some lw) {tw : ℕ}
    (receiverClock : (x.cfg (k + 1)).clock w = some tw) (byTime : tw ≤ time)
    (ready : UpToDate config checks sources tw lw.st.view lw.st.state)
    (sameEpoch : lw.st.state.justifiedCheckpoint.epoch = target.epoch)
    -- Honest stores check signatures with BLS.
    (bls : checks = .bls)
    -- The anchor header matches the anchor block except for its zero state root.
    (header : anchorState.latestBlockHeader.slot = anchorBlock.slot ∧
      anchorState.latestBlockHeader.proposerIndex = anchorBlock.proposerIndex ∧
      anchorState.latestBlockHeader.parentRoot = anchorBlock.parentRoot ∧
      SszType.hashTreeRoot anchorBlock.body = .ok anchorState.latestBlockHeader.bodyRoot)
    (zero : anchorState.latestBlockHeader.stateRoot = Vector.replicate 32 0)
    -- The inclusion delay is positive, and honest validators are unslashed in counted states.
    (delay : preset.InclusionDelayPositive) (unslashed : HonestCountedStatesUnslashed x time)
    -- Each honest justified chain reads each honest finalized checkpoint whose epoch it reaches.
    (finality : ∀ a b i j la lb ta tb, (x.cfg i).nodes a = some la →
      (x.cfg i).clock a = some ta → ta ≤ time → (x.cfg j).nodes b = some lb →
      (x.cfg j).clock b = some tb → tb ≤ time →
      la.st.state.finalizedCheckpoint.epoch ≤ lb.st.state.justifiedCheckpoint.epoch →
      lb.st.state.getCheckpointBlock lb.st.state.justifiedCheckpoint.root
        la.st.state.finalizedCheckpoint.epoch = .ok la.st.state.finalizedCheckpoint.root)
    -- The pin guard holds, the fork is Electra until Gloas, and the horizon precedes the next fork.
    (guarded : PinGuarded x time)
    (preGloas : fork < .glamsterdam) (electra : .pectra ≤ fork)
    (forkWindow : ∀ next ∈ config.nextFork fork, horizon.toNat < next.2.toNat)
    -- The facts of the preset that the pin reads.
    (bands : preset.IncrementWithinUpwardBand) (caps : CapOrder preset)
    (exitWindow : preset.SeedLookaheadAtLeastThree)
    (maxAligned : MaxEffectiveBalancesAligned preset) (long : 1 < preset.SLOTS_PER_EPOCH)
    (facts : PinPresetFacts preset) :
    lw.st.state.justifiedCheckpoint = target ∨ HonestCollision x time ∨
      CrossStoreJustifiedEvidence x pre time := by
  -- The call reads a slot, so the slot duration is positive.
  have slots := Store.slotDuration_pos callOk
  -- The fork window bounds the held states before the next fork.
  have early := heldStatesBeforeUpgrade_of_bounded_direct x anchored anchorSlot slots params.slots
    forkWindow storeBound
  -- The setting pins the justified checkpoints of each epoch past the anchor's justified one.
  have pins := justifiedPinned_of_setting_direct x hclock hacts (margin := margin) (first := 0) bls
    anchored anchorSlot rfl header zero params delay genesis pre roots absent storeBound enough
    terminal unslashed finality guarded preGloas electra forkWindow bands caps exitWindow
    maxAligned long facts
  exact justified_eq_currentTarget_of_noConflictingCheckpoint_direct x unforgeable noCut hclock
    hacts anchored anchorSlot anchorBoundary slots fits windows params roots absent genesis pre
    storeBound enough terminal callTick callerKnown callerClock headOk check targetOk reserved
    afterAnchor callOk callBeginOk atCall originEpochOk descends nextOk firstOk beginOk covers
    callBound tick receiverKnown receiverClock byTime ready sameEpoch early pins

end PinSetting

end EthLib.Consensus.Models.Network.Direct
