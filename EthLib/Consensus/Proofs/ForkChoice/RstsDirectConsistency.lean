module

public import EthLib.Consensus.Proofs.ForkChoice.RstsDirectCalls
public import EthLib.Consensus.Proofs.ForkChoice.RstsDirectWindows
public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.CheckpointConsistency
public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.RootViability
import all EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.CheckpointConsistency
import all EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.RootViability

/-!
# Proofs: the counts, duties and receivers of a call, directly on the runs of the rsts framework

A call's honest count with its pin reserve is a count at one margin.

An honest duty makes its checkpoint comparable with a covered root, below the epoch's boundary.

An early receiver passes the justified test above a root that the caller accepted.

A store's time is the reading of its validator's own clock at the step where it is read.

Each theorem holds on every run, with crashes, crashes during a reaction, restarts and corruptions.
-/

@[expose] public section

namespace EthLib.Consensus.Models.Network.Direct

open Base Uint64 Models Serialization.Ssz

variable {preset : Preset} {fork : Fork}

variable {config : Config} {checks : SignatureChecks} {sources : BlockSources preset fork}
  {anchorState : BeaconState preset fork} {anchorBlock : BeaconBlock preset fork}
  {assignment : Assignment preset} {genesisTimeMs : UInt64} {anchor : Store preset fork}

/-! ## The honest count of a call -/

/-- The reserved count is a count at the margin plus the call's pin reserve.

The reserve reads the call's pulled-up state, its target block's state and that finalized state.

The caller's store is read at the call's step, where it is known. -/
private theorem targetVotes_of_reserved_direct
    {x : Framework.RealStsMulticastMultisetLog.Exec
      (honestNode config checks sources anchorState anchorBlock assignment genesisTimeMs anchor)}
    {u : ValidatorIndex} {n margin since first last : ℕ} {head : Root}
    {l : Framework.RealStsMulticastMultisetLog.Local _ _ _} (known : (x.cfg n).nodes u = some l)
    (reserved : ReservedTargetVotes x since first last margin u n head)
    {pulled anc fin : BeaconState preset fork} {target : Checkpoint}
    (pulledOk : l.st.state.getPulledUpHeadState config head = .ok pulled)
    (targetOk : l.st.state.getCurrentTarget config head = .ok target)
    (ancOk : l.st.state.blockStates[target.root]? = some anc)
    (finRead : getCurrentEpoch anchorState < anc.finalizedCheckpoint.epoch →
      l.st.state.blockStates[anc.finalizedCheckpoint.root]? = some fin)
    (finAnchor : anc.finalizedCheckpoint.epoch ≤ getCurrentEpoch anchorState → fin = anchorState) :
    HonestTargetVotes x since first last (margin + pinReserve config pulled anc fin) u n head := by
  intro l' t known' clock state support target' slot epochStart lastSlot participants stateOk
    supportOk targetOk' slotOk startOk lastOk participantsOk
  rw [known, Option.some.injEq] at known'
  subst known'
  cases Except.ok.inj (stateOk.symm.trans pulledOk)
  cases Except.ok.inj (targetOk'.symm.trans targetOk)
  obtain ⟨voters, members, bound⟩ := reserved l known pulled anc fin target pulledOk targetOk ancOk
    finRead finAnchor l t known clock pulled support target slot epochStart lastSlot participants
    pulledOk supportOk targetOk slotOk startOk lastOk participantsOk
  exact ⟨voters, members, by omega⟩

/-- The call's count with its pin reserve, as one margin `M`.

When the call's pulled-up state and target read succeed, `M` adds the pin reserve to the margin.

Otherwise the count is vacuous.

The caller's store is read at the call's step, where it is known. -/
private theorem pinned_count_direct
    {x : Framework.RealStsMulticastMultisetLog.Exec
      (honestNode config checks sources anchorState anchorBlock assignment genesisTimeMs anchor)}
    {u : ValidatorIndex} {n margin since first last : ℕ} {head : Root}
    {l : Framework.RealStsMulticastMultisetLog.Local _ _ _} (known : (x.cfg n).nodes u = some l)
    (reachable : Store.Reachable config anchorState anchorBlock l.st.state)
    (sound : Invariant anchorState) (anchorSlot : anchorBlock.slot = anchorState.slot)
    (params : DirectSafety.Parameters preset)
    (nonzero : HeldStateRootsNonzero l.st.state)
    (reserved : ReservedTargetVotes x since first last margin u n head) :
    ∃ M, HonestTargetVotes x since first last M u n head ∧
      ∀ {pulled anc fin : BeaconState preset fork} {target : Checkpoint},
        l.st.state.getPulledUpHeadState config head = .ok pulled →
        l.st.state.getCurrentTarget config head = .ok target →
        l.st.state.blockStates[target.root]? = some anc →
        (getCurrentEpoch anchorState < anc.finalizedCheckpoint.epoch →
          l.st.state.blockStates[anc.finalizedCheckpoint.root]? = some fin) →
        (anc.finalizedCheckpoint.epoch ≤ getCurrentEpoch anchorState → fin = anchorState) →
        M = margin + pinReserve config pulled anc fin := by
  cases pulledOk : l.st.state.getPulledUpHeadState config head with
  | error _ =>
    refine ⟨0, fun l' _ known' _ _ _ _ _ _ _ _ stateOk => ?_, fun stateOk => ?_⟩
    · rw [known, Option.some.injEq] at known'
      subst known'
      simp only [pulledOk, reduceCtorEq] at stateOk
    · simp only [reduceCtorEq] at stateOk
  | ok pulled =>
    cases targetOk : l.st.state.getCurrentTarget config head with
    | error _ =>
      refine ⟨0, fun l' _ known' _ _ _ _ _ _ _ _ _ _ targetOk' => ?_, fun _ targetOk' => ?_⟩
      · rw [known, Option.some.injEq] at known'
        subst known'
        simp only [targetOk, reduceCtorEq] at targetOk'
      · simp only [reduceCtorEq] at targetOk'
    | ok target =>
      obtain ⟨anc, ancOk⟩ := exists_blockState_of_currentTarget_direct x known reachable targetOk
      obtain ⟨fin, finRead, finAnchor, -⟩ :=
        Store.Reachable.finalizedState_of_blockState reachable sound anchorSlot params nonzero ancOk
      refine ⟨margin + pinReserve config pulled anc fin,
        targetVotes_of_reserved_direct known reserved pulledOk targetOk ancOk finRead finAnchor, ?_⟩
      intro pulled' anc' fin' target' pulledOk' targetOk' ancOk' finRead' finAnchor'
      simp only [Except.ok.injEq] at pulledOk' targetOk'
      subst pulled' target'
      cases Option.some.inj (ancOk.symm.trans ancOk')
      by_cases later : getCurrentEpoch anchorState < anc.finalizedCheckpoint.epoch
      · cases Option.some.inj ((finRead later).symm.trans (finRead' later))
        rfl
      · have le := UInt64.not_lt.mp later
        rw [finAnchor le, finAnchor' le]

/-! ## The duties of honest signers -/

/-- Two ticks of one validator at one reading are taken at the same real time. -/
private theorem stamp_eq_of_ticks_same_reading
    (x : Framework.RealStsMulticastMultisetLog.Exec
      (honestNode config checks sources anchorState anchorBlock assignment genesisTimeMs anchor))
    (hclock : Framework.RealStsMulticastMultisetLog.ClockAtTime x.toObservedRun)
    (hacts : Framework.RealStsMulticastMultisetLog.ActsWithinSkew 0 x.toObservedRun)
    {m n t : ℕ} {u : ValidatorIndex}
    (tickM : x.lbl m = .tick u) (clockM : (x.cfg (m + 1)).clock u = some t)
    (tickN : x.lbl n = .tick u) (clockN : (x.cfg n).clock u = some t) :
    x.stamp (m + 1) = x.stamp (n + 1) := by
  have clock₀ : (x.cfg m).clock u = some t :=
    ((x.step_at m).clock_eq (by rw [tickM]; intro _; simp) (by rw [tickM]; simp)).symm.trans clockM
  rw [(tick_at_real_time x hclock hacts clock₀ tickM).1,
    (tick_at_real_time x hclock hacts clockN tickN).1]

/-- A caller restarted long before its call tick restarted long before its last tick before it.

That last tick reads the call's reading, so both ticks are taken at the same real time. -/
private theorem formL_of_restartsBefore_at_call
    (x : Framework.RealStsMulticastMultisetLog.Exec
      (honestNode config checks sources anchorState anchorBlock assignment genesisTimeMs anchor))
    (hclock : Framework.RealStsMulticastMultisetLog.ClockAtTime x.toObservedRun)
    (hacts : Framework.RealStsMulticastMultisetLog.ActsWithinSkew 0 x.toObservedRun)
    {GST ΔW n tu : ℕ} {u : ValidatorIndex} {lu : Framework.RealStsMulticastMultisetLog.Local _ _ _}
    (callTick : x.lbl n = .tick u) (_callerKnown : (x.cfg n).nodes u = some lu)
    (callerClock : (x.cfg n).clock u = some tu)
    (callerRestarts : RestartsBefore x GST ΔW n u) :
    ∀ m < n, x.lbl m = .tick u → (∀ j, m < j → j < n → x.lbl j ≠ .tick u) →
      ∀ lm : Framework.RealStsMulticastMultisetLog.Local _ _ _,
        (x.cfg (m + 1)).nodes u = some lm → (x.cfg (m + 1)).clock u = some tu →
        lm.st.state = lu.st.state → lm.st.view ⊆ lu.st.view → RestartsBefore x GST ΔW m u := by
  intro m mn tickM _ lm _ clockM _ _ l keep lm' restart
  rw [stamp_eq_of_ticks_same_reading x hclock hacts tickM clockM callTick callerClock]
  exact callerRestarts l keep (lm'.trans mn) restart

/-- An honest duty for a checkpoint makes the checkpoint comparable with a covered root.

The signer's own clock reads a time in the covered interval, and the store's reads at most `time`.

The comparison holds at a store holding both blocks.

The signer's head descends from the root, and reads the checkpoint as its target. -/
private theorem comparable_of_duty_direct
    (x : Framework.RealStsMulticastMultisetLog.Exec
      (honestNode config checks sources anchorState anchorBlock assignment genesisTimeMs anchor))
    (anchored : getForkchoiceStore config anchorState anchorBlock = .ok anchor)
    (anchorSlot : anchorBlock.slot = anchorState.slot)
    (anchorBoundary : isStartSlotAtEpoch preset anchorBlock.slot = .ok true)
    {ΔW since time first T : ℕ}
    (roots : HeldBlockStateRootsNonzero x time)
    (agree : ∀ a b i j la lb ta tb, (x.cfg i).nodes a = some la → (x.cfg i).clock a = some ta →
      ta ≤ time → (x.cfg j).nodes b = some lb → (x.cfg j).clock b = some tb → tb ≤ time →
      ∀ (r : Root) (left right : BeaconBlock preset fork),
      la.st.state.blocks[r]? = some left → lb.st.state.blocks[r]? = some right → left = right)
    {root : Root} (covers : HonestHeadsCover x 0 ΔW root since first T) (high : T ≤ time)
    {v w : ValidatorIndex} {k k' : ℕ} {lv lw : Framework.RealStsMulticastMultisetLog.Local _ _ _}
    (signerKnown : (x.cfg k').nodes v = some lv) {tv : ℕ}
    (signerClock : (x.cfg k').clock v = some tv) (receiverKnown : (x.cfg k).nodes w = some lw)
    {tw : ℕ} (receiverClock : (x.cfg k).clock w = some tw)
    {data : AttestationData}
    (duty : MaySign config checks sources anchorState anchorBlock assignment genesisTimeMs v
      tv lv.st.view lv.st.state data)
    -- The signer meets the receiver condition before its signings with a reading in the window.
    (signerCondition : ∀ n (l : Framework.RealStsMulticastMultisetLog.Local _ _ _) t data,
      (x.cfg n).nodes v = some l → (x.cfg n).clock v = some t →
      MaySign config checks sources anchorState anchorBlock assignment genesisTimeMs v t
        l.st.view l.st.state data →
      first ≤ t → t < T →
      ∀ m < n, x.lbl m = .tick v → (∀ j, m < j → j < n → x.lbl j ≠ .tick v) →
        ∀ lm : Framework.RealStsMulticastMultisetLog.Local _ _ _,
          (x.cfg (m + 1)).nodes v = some lm → (x.cfg (m + 1)).clock v = some t →
          lm.st.state = l.st.state → lm.st.view ⊆ l.st.view →
          ReceiverCondition x 0 ΔW v since m t)
    (low : first ≤ tv) (lt : tv < T) (kBound : tw ≤ time)
    {rootBlock checkpointBlock : BeaconBlock preset fork}
    (known : lw.st.state.blocks[root]? = some rootBlock)
    (checkpointKnown : lw.st.state.blocks[data.target.root]? = some checkpointBlock) :
    lw.st.state.isAncestor ⟨data.target.root, .pending⟩ ⟨root, .pending⟩ = .ok true ∨
      lw.st.state.isAncestor ⟨root, .pending⟩ ⟨data.target.root, .pending⟩ = .ok true := by
  have k'Bound : tv ≤ time := by omega
  have reachedV := (reachable_direct x (fun _ => Store.Reachable.anchor anchored) k' v lv
    signerKnown).1
  have reachedW := (reachable_direct x (fun _ => Store.Reachable.anchor anchored) k w lw
    receiverKnown).1
  obtain ⟨head, supports, targetRead⟩ := signerHead_of_duty_direct x anchored anchorSlot
    anchorBoundary roots covers signerKnown signerClock receiverKnown duty
    (signerCondition k' lv tv data signerKnown signerClock duty low lt) low lt k'Bound
    checkpointKnown
  exact comparable_of_target_read anchorSlot reachedV reachedW
    (agree v w k' k lv lw tv tw signerKnown signerClock k'Bound receiverKnown receiverClock kBound)
    known checkpointKnown supports targetRead

/-- An honest duty for a checkpoint places its held block at or before the epoch's boundary.

The duty's target read walks to the boundary.

The signer's and the store's own clocks each read at most `time`. -/
private theorem checkpoint_slot_le_of_duty_direct
    (x : Framework.RealStsMulticastMultisetLog.Exec
      (honestNode config checks sources anchorState anchorBlock assignment genesisTimeMs anchor))
    (anchored : getForkchoiceStore config anchorState anchorBlock = .ok anchor)
    (anchorSlot : anchorBlock.slot = anchorState.slot)
    (anchorBoundary : isStartSlotAtEpoch preset anchorBlock.slot = .ok true)
    {time : ℕ}
    (roots : HeldBlockStateRootsNonzero x time)
    (agree : ∀ a b i j la lb ta tb, (x.cfg i).nodes a = some la → (x.cfg i).clock a = some ta →
      ta ≤ time → (x.cfg j).nodes b = some lb → (x.cfg j).clock b = some tb → tb ≤ time →
      ∀ (r : Root) (left right : BeaconBlock preset fork),
      la.st.state.blocks[r]? = some left → lb.st.state.blocks[r]? = some right → left = right)
    {v w : ValidatorIndex} {k k' : ℕ} {lv lw : Framework.RealStsMulticastMultisetLog.Local _ _ _}
    (signerKnown : (x.cfg k').nodes v = some lv) {tv : ℕ}
    (signerClock : (x.cfg k').clock v = some tv) (receiverKnown : (x.cfg k).nodes w = some lw)
    {tw : ℕ} (receiverClock : (x.cfg k).clock w = some tw)
    {data : AttestationData}
    (duty : MaySign config checks sources anchorState anchorBlock assignment genesisTimeMs v
      tv lv.st.view lv.st.state data)
    (k'Bound : tv ≤ time) (kBound : tw ≤ time)
    {checkpointBlock : BeaconBlock preset fork}
    (checkpointKnown : lw.st.state.blocks[data.target.root]? = some checkpointBlock) :
    ∃ boundary, computeStartSlotAtEpoch preset data.target.epoch = .ok boundary ∧
      checkpointBlock.slot ≤ boundary := by
  obtain ⟨_, -, -, -, -, honestData, -⟩ := duty
  have reachedV := (reachable_direct x (fun _ => Store.Reachable.anchor anchored) k' v lv
    signerKnown).1
  have reachedW := (reachable_direct x (fun _ => Store.Reachable.anchor anchored) k w lw
    receiverKnown).1
  obtain ⟨_, -, targetRead⟩ := honestData.target_read reachedV anchorSlot
    anchorBoundary (roots v k' lv tv signerKnown signerClock k'Bound) reachedW checkpointKnown
  obtain ⟨boundary, block, boundaryOk, held, le, -⟩ :=
    Store.isAncestor_of_getCheckpointBlock targetRead
  have same := agree v w k' k lv lw tv tw signerKnown signerClock k'Bound receiverKnown
    receiverClock kBound _ _ _ held checkpointKnown
  subst same
  exact ⟨boundary, boundaryOk, le⟩

/-! ## The slots and the receivers of a call -/

/-- A store read at a slot start reads each later slot start of its validator's own clock.

The validator is known at both steps, and its own clock reads the two slot starts there. -/
private theorem slot_at_later_start_direct (slots : 0 < config.SLOT_DURATION_MS)
    {x : Framework.RealStsMulticastMultisetLog.Exec
      (honestNode config checks sources anchorState anchorBlock assignment genesisTimeMs anchor)}
    {u : ValidatorIndex} {n k : ℕ} {ln lk : Framework.RealStsMulticastMultisetLog.Local _ _ _}
    (referenceKnown : (x.cfg n).nodes u = some ln) (laterKnown : (x.cfg k).nodes u = some lk)
    {tn tk : ℕ} (_referenceClock : (x.cfg n).clock u = some tn)
    (_laterClock : (x.cfg k).clock u = some tk)
    {reference later : Slot} {referenceBegin begin : UInt64}
    (referenceSlot : ln.st.state.getCurrentSlot config = .ok reference)
    (referenceOk : computeTimeAtSlotMs config genesisTimeMs reference = .ok referenceBegin)
    (referenceTime : tn = referenceBegin.toNat)
    (referenceReady : UpToDate config checks sources tn ln.st.view ln.st.state)
    (beginOk : computeTimeAtSlotMs config genesisTimeMs later = .ok begin)
    (atTime : tk = begin.toNat)
    (ready : UpToDate config checks sources tk lk.st.view lk.st.state) :
    lk.st.state.getCurrentSlot config = .ok later := by
  have common : lk.st.state.genesisTimeMs = ln.st.state.genesisTimeMs := by
    rw [(clock_bounds_direct x u k laterKnown).choose_spec.2.1,
      (clock_bounds_direct x u n referenceKnown).choose_spec.2.1]
  have referenceClock : ln.st.state.timeMs = referenceBegin :=
    UInt64.toNat_inj.mp (referenceReady.1.trans referenceTime)
  have offset := genesis_offset_of_slot_start slots referenceOk
    (by simpa only [Store.getCurrentSlot, referenceClock] using mapError_ok_iff.mp referenceSlot)
  have clock : lk.st.state.timeMs = begin :=
    UInt64.toNat_inj.mp (ready.1.trans atTime)
  unfold Store.getCurrentSlot
  rw [common, clock]
  exact mapError_ok_iff.mpr (slot_at_start_of_genesis_offset slots beginOk offset)

/-- A receiver at most one epoch past the root passes the justified test above the root.

Each voting source above the root is at least the root's realized justification.

That justification is at most one epoch older than the root.

The caller's and the receiver's own clocks read at most `T`, which is at most `time`. -/
private theorem early_receiver_source_direct
    (x : Framework.RealStsMulticastMultisetLog.Exec
      (honestNode config checks sources anchorState anchorBlock assignment genesisTimeMs anchor))
    {time T : ℕ}
    (anchorStore : getForkchoiceStore config anchorState anchorBlock = .ok anchor)
    (sound : Invariant anchorState) (anchorSlot : anchorBlock.slot = anchorState.slot)
    (agree : ∀ a b i j la lb ta tb, (x.cfg i).nodes a = some la → (x.cfg i).clock a = some ta →
      ta ≤ time → (x.cfg j).nodes b = some lb → (x.cfg j).clock b = some tb → tb ≤ time →
      ∀ (r : Root) (left right : BeaconBlock preset fork),
      la.st.state.blocks[r]? = some left → lb.st.state.blocks[r]? = some right → left = right)
    {u : ValidatorIndex} {n : ℕ} {lu : Framework.RealStsMulticastMultisetLog.Local _ _ _}
    (callerKnown : (x.cfg n).nodes u = some lu) {tu : ℕ}
    (callerClock : (x.cfg n).clock u = some tu) {root : Root} {chain : List Root}
    (realized : AcceptedRealizedRecent lu.st.state (chain ++ [root]))
    (low : tu ≤ T) (high : T ≤ time) {w : ValidatorIndex} {k : ℕ}
    {lw : Framework.RealStsMulticastMultisetLog.Local _ _ _}
    (receiverKnown : (x.cfg k).nodes w = some lw) {tw : ℕ}
    (receiverClock : (x.cfg k).clock w = some tw)
    (atTime : tw = T) {rootBlock : BeaconBlock preset fork} {current : Slot}
    (rootFound : lw.st.state.blocks[root]? = some rootBlock)
    (currentOk : lw.st.state.getCurrentSlot config = .ok current)
    (isEarly : (computeEpochAtSlot preset current).toNat ≤
      (computeEpochAtSlot preset rootBlock.slot).toNat + 1) :
    JustifiedTestAbove lw.st.state config root := by
  have reached := (reachable_direct x (fun _ => Store.Reachable.anchor anchorStore) k w lw
    receiverKnown).1
  have callerBound : tu ≤ time := low.trans high
  have receiverBound : tw ≤ time := atTime ▸ high
  obtain ⟨callerBlock, callerState, callerFound, callerStored, recent⟩ :=
    realized root (by simp)
  have same := agree u w n k lu lw tu tw callerKnown callerClock callerBound receiverKnown
    receiverClock receiverBound root callerBlock rootBlock callerFound rootFound
  subst same
  obtain ⟨state, stored, -⟩ := reached.blockStatesFromParents rootFound
  have stateEq := blockStates_eq_direct x anchorStore rfl rfl callerKnown receiverKnown
    (agree u w n k lu lw tu tw callerKnown callerClock callerBound receiverKnown receiverClock
      receiverBound) callerStored stored
  subst stateEq
  refine ⟨root, callerBlock, rootFound, Store.isAncestor_self (node := ⟨root, .pending⟩)
    rootFound, ?_⟩
  intro tip source epoch above epochOk sourceOk
  have lower := UInt64.le_iff_toNat_le.mp
    (reached.realized_le_source sound (UInt64.le_of_eq anchorSlot) rootFound stored above
        sourceOk)
  have epochEq : computeEpochAtSlot preset current = epoch := by
    simpa [Store.getCurrentStoreEpoch, currentOk, bind, Except.bind, pure, Except.pure]
      using epochOk
  subst epochEq
  exact .inr (.inr (by omega))

end EthLib.Consensus.Models.Network.Direct
