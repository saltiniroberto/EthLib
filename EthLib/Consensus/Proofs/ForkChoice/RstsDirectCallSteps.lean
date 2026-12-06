module

public import EthLib.Consensus.Proofs.ForkChoice.RstsDirectPins
public import EthLib.Consensus.Proofs.ForkChoice.RstsDirectCallRuns
public import EthLib.Consensus.Proofs.ForkChoice.RstsDirectConfirmed
public import EthLib.Consensus.Proofs.ForkChoice.RstsDirectBlockDelivery
public import EthLib.Consensus.Proofs.ForkChoice.RstsDirectSigners
public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.ConfirmedCallStep
public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.RootHeld
import all EthLib.Consensus.Proofs.ForkChoice.RstsDirectCallRuns
import all EthLib.Consensus.Proofs.ForkChoice.RstsDirectConfirmed
import all EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.ConfirmedCalls
import all EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.ConfirmedCallStep

/-!
# Proofs: the facts and the walk of one call of a run of calls, directly on rsts runs

A call is an act of the caller: its store, clock and head are read at the step the call acts on.

A receiver that holds a confirmed root is read right after a tick of its own.

A counted honest validator is up and honest throughout a window that ends at the horizon.
-/

@[expose] public section

namespace EthLib.Consensus.Models.Network.Direct

open Base Uint64 Models Serialization.Ssz

variable {preset : Preset} {fork : Fork}

variable {config : Config} {checks : SignatureChecks} {sources : BlockSources preset fork}
  {anchorState : BeaconState preset fork} {anchorBlock : BeaconBlock preset fork}
  {assignment : Assignment preset} {genesisTimeMs : UInt64} {anchor : Store preset fork}

variable {x : Framework.RealStsMulticastMultisetLog.Exec
    (honestNode config checks sources anchorState anchorBlock assignment genesisTimeMs anchor)}
  {u : ValidatorIndex} {events : List ℕ} {firstSlot : Slot} {limit : ℕ}
  {optimistic : ℕ → OptimisticStore preset fork} {g : ForkedBeaconState preset}
  {pre : Run config checks g ⟨fork, anchorState⟩} {Δ ΔW ΔR : ℕ} {horizon anchorEpoch : Epoch}

/-! ## The facts of a call -/

/-- At a step of the list, the anchor's finalized root keeps the call invariant.

It also covers every up-to-date honest head from the call to the limit.

The caller is known at the step, and its time is its own clock's reading there. -/
private theorem anchor_facts_direct
    (ctx : StepCtx x pre Δ ΔW ΔR limit horizon anchorEpoch u events firstSlot) :
    ∀ n ∈ events, ∀ ln tn, (x.cfg n).nodes u = some ln → (x.cfg n).clock u = some tn →
      tn ≤ limit →
      CallInvariant x 0 limit anchor.finalizedCheckpoint.root u n
        anchor.finalizedCheckpoint.root ∧
      HonestHeadsCover x anchor.finalizedCheckpoint.root tn (limit + 1) := by
  intro n member ln tn known clock _
  have from_ (t : ℕ) : HonestHeadsCover x anchor.finalizedCheckpoint.root t (limit + 1) :=
    honestHeadsCover_mono_direct
      (anchor_cover_direct ctx.anchored ctx.anchorSlot ctx.anchorBoundary ctx.absent)
      (Nat.zero_le t) le_rfl
  refine ⟨fun l known' => ?_, from_ _⟩
  obtain rfl : ln = l := Option.some.inj (known.symm.trans known')
  refine ⟨fun _ _ following _ _ _ => from_ following.toNat, ?_, ?_⟩
  · intro epoch rootEpoch epochOk rootOk recent
    obtain ⟨index, found⟩ := List.mem_iff_getElem?.mp member
    obtain ⟨slot, begin, slotOk, -, beginOk, -⟩ := ctx.atSlots index n ln found known
    have boundary := computeStartSlotAtEpoch_computeEpochAtSlot (preset := preset) slot
    have le :=
      (computeStartSlotAtEpoch_le_lt (UInt64.lt_iff_toNat_lt.mpr ctx.positive) boundary).1
    obtain ⟨time, timeOk, -⟩ :=
      exists_timeAtSlotMs_of_le (UInt64.le_iff_toNat_le.mpr le) beginOk
    obtain rfl := Store.getCurrentStoreEpoch_eq slotOk epochOk
    exact ⟨_, rootEpoch, _, time, isAncestor_self_of_blockEpoch rootOk, rootOk,
      recent, boundary, timeOk, from_ _⟩
  · intro epoch _ rootOk ln' known''
    obtain rfl : ln = ln' := Option.some.inj (known.symm.trans known'')
    exact ⟨n, le_rfl, anchor.finalizedCheckpoint.root, tn, clock, rootOk, rootOk,
      isAncestor_self_of_blockEpoch rootOk, Or.inl rfl, from_ _⟩

/-- A finalized checkpoint of the caller other than the anchor's has an epoch block before it.

That epoch is at least two epochs before the current epoch.

The caller is known at the step, where its own clock reads at most the limit. -/
private theorem finalized_old_direct
    (ctx : StepCtx x pre Δ ΔW ΔR limit horizon anchorEpoch u events firstSlot)
    {n : ℕ} {ln : Framework.RealStsMulticastMultisetLog.Local _ _ _}
    (known : (x.cfg n).nodes u = some ln) {tn : ℕ} (clock : (x.cfg n).clock u = some tn)
    (nBound : tn ≤ limit)
    (other : ln.st.state.finalizedCheckpoint ≠ anchor.finalizedCheckpoint) :
    ∀ epoch, ln.st.state.getCurrentStoreEpoch config = .ok epoch →
      ∃ rootEpoch, ln.st.state.getBlockEpoch ln.st.state.finalizedCheckpoint.root =
          .ok rootEpoch ∧
        rootEpoch.toNat ≤ ln.st.state.finalizedCheckpoint.epoch.toNat ∧
        ln.st.state.finalizedCheckpoint.epoch.toNat + 2 ≤ epoch.toNat := by
  intro epoch epochOk
  exact (ctx.forward_direct n known).finalized_epoch_add_two_le ctx.anchored ctx.sound
    (UInt64.le_of_eq ctx.anchorSlot) ctx.slots ctx.positive ctx.window
    (anchorState_hash_nonzero_direct ctx.anchored ctx.roots known clock nBound) other epochOk

/-- A balance source no later than a held parent's epoch has its registry within the limit.

From Gloas the anchor's room bounds it.

The caller's store is read at a step where its own clock reads at most the limit. -/
private theorem source_within_direct
    (ctx : StepCtx x pre Δ ΔW ΔR limit horizon anchorEpoch u events firstSlot)
    {n : ℕ} {ln : Framework.RealStsMulticastMultisetLog.Local _ _ _}
    (known : (x.cfg n).nodes u = some ln) {tn : ℕ} (clock : (x.cfg n).clock u = some tn)
    (nBound : tn ≤ limit) {checkpoint : Checkpoint} {source : BeaconState preset fork}
    (sourceOk : ln.st.state.checkpointState checkpoint = .ok source)
    {parent : Root} {parentBlock : BeaconBlock preset fork}
    (parentOk : ln.st.state.block parent = .ok parentBlock)
    (notAfter : checkpoint.epoch.toNat ≤ (computeEpochAtSlot preset parentBlock.slot).toNat) :
    source.RegistryWithinLimit := by
  by_cases gloas : .glamsterdam ≤ fork
  swap
  · exact BeaconState.registryWithinLimit_of_lt (Nat.lt_of_not_le gloas) source
  have forward := ctx.forward_direct n known
  have anchorLe : anchorBlock.slot ≤ anchorState.slot := UInt64.le_of_eq ctx.anchorSlot
  obtain ⟨now, nowOk, blocksLe, -⟩ := forward.slots_le_current ctx.slots anchorLe
  have epochOk : ln.st.state.getCurrentStoreEpoch config =
      .ok (computeEpochAtSlot preset now) := by
    simp [Store.getCurrentStoreEpoch, nowOk, bind, Except.bind, pure, Except.pure]
  have nowLe := ctx.bounded u n ln tn known clock nBound _ epochOk
  have blockLe := forward.blockState_epoch_le_current ctx.slots anchorLe epochOk
  have found := Store.checkpointState_ok_iff.mp sourceOk
  have size := (forward.reachable.validators_size_le_of_gloas gloas).2 _ source found
  -- The source is within the horizon: at a held block's epoch, or at its checkpoint's.
  have sourceLe : getCurrentEpoch source ≤ horizon := by
    obtain ⟨base, startSlot, baseHeld, startOk, kept⟩ :=
      forward.reachable.checkpointStatesFromBlocks found
    rcases kept with ⟨-, rfl⟩ | ⟨-, _, -, processed⟩
    · exact UInt64.le_trans (blockLe _ _ baseHeld) nowLe
    have sourceEpoch : getCurrentEpoch source = checkpoint.epoch := by
      rw [getCurrentEpoch, (processSlots_slot processed).2]
      exact computeEpochAtSlot_computeStartSlotAtEpoch
        (UInt64.lt_iff_toNat_lt.mpr ctx.positive) startOk
    have parentLe :=
      UInt64.le_iff_toNat_le.mp (blocksLe _ _ (Store.block_ok_iff.mp parentOk))
    have parentEpochLe : (computeEpochAtSlot preset parentBlock.slot).toNat ≤
        (computeEpochAtSlot preset now).toNat := by
      simp only [computeEpochAtSlot, UInt64.toNat_div]
      exact Nat.div_le_div_right parentLe
    rw [sourceEpoch, UInt64.le_iff_toNat_le]
    exact Nat.le_trans notAfter (Nat.le_trans parentEpochLe (UInt64.le_iff_toNat_le.mp nowLe))
  exact registryWithinLimit_of_anchorRoom size sourceLe (ctx.room gloas)

/-- A call's root keeps the call invariant and covers honest heads from the call to the limit.

A later call reads the root of the call before it, whose invariant carries over.

The caller is known at the call, and its own clock there reads at most the limit. -/
private theorem carried_facts_direct
    (ctx : StepCtx x pre Δ ΔW ΔR limit horizon anchorEpoch u events firstSlot)
    {i n : ℕ} {fcr after : FastConfirmationStore}
    (calls : CallAt x u optimistic events (getFastConfirmationStore anchor) i n fcr after)
    {ln : Framework.RealStsMulticastMultisetLog.Local _ _ _}
    (known : (x.cfg n).nodes u = some ln) {tn : ℕ} (clock : (x.cfg n).clock u = some tn)
    (nBound : tn ≤ limit)
    (earlier : ∀ i' < i, ∀ n' fcr' after',
      CallAt x u optimistic events (getFastConfirmationStore anchor) i' n' fcr' after' →
      CallInvariant x 0 limit anchor.finalizedCheckpoint.root u n' after'.confirmedRoot) :
    CallInvariant x 0 limit anchor.finalizedCheckpoint.root u n fcr.confirmedRoot ∧
      HonestHeadsCover x fcr.confirmedRoot tn (limit + 1) := by
  cases i with
  | zero =>
    obtain ⟨rfl, -⟩ := call_zero_direct ctx.long calls
    exact anchor_facts_direct ctx n (List.mem_of_getElem? calls.2.1) ln tn known clock nBound
  | succ j =>
    obtain ⟨m, before, previous⟩ := callAt_previous_direct calls
    obtain ⟨lm, knownM, calledM⟩ := known_of_callAt previous
    obtain ⟨slot, begin, slotOk, index, beginOk, atSlot⟩ := ctx.atSlots (j + 1) n ln calls.2.1 known
    obtain ⟨oldSlot, -, oldSlotOk, oldIndex, -, -⟩ := ctx.atSlots j m lm previous.2.1 knownM
    obtain ⟨eventLt, tm, tn', clockM, clockN, -⟩ := call_order_direct ctx.toCallsCtx previous.2.1
      calls.2.1 (Nat.lt_succ_self j) knownM known
    rw [clock, Option.some.injEq] at atSlot clockN
    subst atSlot clockN
    have nextOk : addChecked oldSlot 1 = .ok slot := addChecked_ok_iff.mpr ⟨by
      have := slot.toNat_lt
      simp only [UInt64.toNat_one]
      omega, by simp only [UInt64.toNat_one]; omega⟩
    have inv := earlier j (Nat.lt_succ_self j) m before fcr previous lm knownM
    have cover : HonestHeadsCover x fcr.confirmedRoot begin.toNat (limit + 1) :=
      inv.1 oldSlot slot begin oldSlotOk nextOk beginOk
    have mBound : tm ≤ limit :=
      (own_clock_mono x clockM clock eventLt.le).trans nBound
    obtain ⟨rootEpoch, oldRootOk⟩ :=
      ConfirmedCalls.root_known (ctx.forward_direct m knownM).reachable ctx.sound
      ctx.anchorSlot ctx.positive ctx.window
      (anchorState_hash_nonzero_direct ctx.anchored ctx.roots knownM clockM mBound) calledM
    have first : ∀ readSlot next following,
        ln.st.state.getCurrentSlot config = .ok readSlot →
        addChecked readSlot 1 = .ok next →
        computeTimeAtSlotMs config genesisTimeMs next = .ok following →
        HonestHeadsCover x fcr.confirmedRoot following.toNat (limit + 1) := by
      intro readSlot next following readSlotOk readNextOk followingOk
      obtain rfl : readSlot = slot := Except.ok.inj (readSlotOk.symm.trans slotOk)
      obtain ⟨due, dueOk⟩ := ctx.fits.1
      have late := ctx.fits.2 readSlot next begin due following readNextOk beginOk dueOk
        followingOk
      exact honestHeadsCover_mono_direct cover (by omega) le_rfl
    have nowRootOk := getBlockEpoch_of_le_direct x eventLt.le knownM known oldRootOk
    have readBefore {epoch : Epoch}
        (read : ln.st.state.getBlockEpoch fcr.confirmedRoot = .ok epoch) :
        lm.st.state.getBlockEpoch fcr.confirmedRoot = .ok epoch := by
      obtain rfl : rootEpoch = epoch := Except.ok.inj (nowRootOk.symm.trans read)
      exact oldRootOk
    refine ⟨fun l known' => ?_, cover⟩
    obtain rfl : ln = l := Option.some.inj (known.symm.trans known')
    refine ⟨first, ?_⟩
    by_cases boundary : isStartSlotAtEpoch preset slot = .ok true
    · -- At an epoch start, the kept root is its own historical root, of an earlier epoch.
      have boundaryOk := computeStartSlotAtEpoch_of_isStartSlotAtEpoch ctx.positive boundary
      have old : rootEpoch ≠ computeEpochAtSlot preset slot := by
        intro same
        obtain ⟨block, found, blockEpoch⟩ := ConfirmedCalls.found_of_blockEpoch oldRootOk
        have le := (ctx.forward_direct m knownM).block_epoch_le_current ctx.slots
          (UInt64.le_of_eq ctx.anchorSlot) oldSlotOk found
        have zero : computeSlotsSinceEpochStart preset slot = .ok 0 := by
          unfold isStartSlotAtEpoch at boundary
          cases offset : computeSlotsSinceEpochStart preset slot with
          | error fault => simp [offset, Except.mapError, bind, Except.bind] at boundary
          | ok offset' =>
            simp [offset, Except.mapError, bind, Except.bind, pure, Except.pure] at boundary
            rw [boundary]
        have lt := UInt64.lt_iff_toNat_lt.mp
          (epoch_lt_of_offset_zero (old := oldSlot) (UInt64.lt_iff_toNat_lt.mpr (by omega)) zero)
        rw [blockEpoch, same] at le
        omega
      constructor
      · intro epoch rootEpoch' epochOk rootOk recent
        obtain rfl := Store.getCurrentStoreEpoch_eq slotOk epochOk
        exact ⟨fcr.confirmedRoot, rootEpoch', slot, begin,
          isAncestor_self_of_blockEpoch rootOk, rootOk, recent, boundaryOk,
          beginOk, cover⟩
      · intro epoch epochOk rootOk
        obtain rfl := Store.getCurrentStoreEpoch_eq slotOk epochOk
        exact absurd (Except.ok.inj (nowRootOk.symm.trans rootOk)) old
    · -- Inside an epoch, the previous call's historical root and target origin carry over.
      have notMod : ¬ slot % preset.SLOTS_PER_EPOCH = 0 := by
        intro modZero
        apply boundary
        rw [isStartSlotAtEpoch_eq, Except.ok.injEq, decide_eq_true_eq]
        simpa [UInt64.toNat_mod] using congrArg UInt64.toNat modZero
      have sameEpoch : computeEpochAtSlot preset slot = computeEpochAtSlot preset oldSlot := by
        apply UInt64.toNat_inj.mp
        simp only [computeEpochAtSlot, UInt64.toNat_div]
        exact nextSlot_epoch_of_inside (by omega) notMod
      have epochBefore {epoch : Epoch}
          (epochOk : ln.st.state.getCurrentStoreEpoch config = .ok epoch) :
          lm.st.state.getCurrentStoreEpoch config = .ok epoch := by
        have epochEq := Store.getCurrentStoreEpoch_eq slotOk epochOk
        simp [Store.getCurrentStoreEpoch, oldSlotOk, epochEq, sameEpoch, bind, Except.bind,
          pure, Except.pure]
      constructor
      · intro epoch rootEpoch' epochOk rootOk recent
        obtain ⟨historical, historicalEpoch, epochStart, time, below, historicalOk,
          age, startOk, timeOk, historicalCover⟩ :=
          inv.2.1 epoch rootEpoch' (epochBefore epochOk) (readBefore rootOk) recent
        exact ⟨historical, historicalEpoch, epochStart, time,
          isAncestor_of_le_direct x eventLt.le knownM known below,
          getBlockEpoch_of_le_direct x eventLt.le knownM known historicalOk,
          age, startOk, timeOk, historicalCover⟩
      · intro epoch epochOk rootOk ln' known''
        obtain rfl : ln = ln' := Option.some.inj (known.symm.trans known'')
        obtain ⟨k, kLe, origin, tk, clockK, -, originOk, below, checked, originCover⟩ :=
          inv.2.2 epoch (epochBefore epochOk) (readBefore rootOk) lm knownM
        exact ⟨k, kLe.trans eventLt.le, origin, tk, clockK, rootOk,
          getBlockEpoch_of_le_direct x eventLt.le knownM known originOk,
          isAncestor_of_le_direct x eventLt.le knownM known below, checked, originCover⟩

/-- A call whose finalized root is its start has the anchor's finalized checkpoint.

Any other finalized root is at least two epochs old.

The caller is known at the call, and its own clock there reads at most the limit. -/
private theorem finalized_start_anchor_direct
    (ctx : StepCtx x pre Δ ΔW ΔR limit horizon anchorEpoch u events firstSlot)
    {n : ℕ} {ln : Framework.RealStsMulticastMultisetLog.Local _ _ _}
    (known : (x.cfg n).nodes u = some ln) {tn : ℕ} (clock : (x.cfg n).clock u = some tn)
    (nBound : tn ≤ limit) {fcr' : FastConfirmationStore} {head root : Root}
    (checked : ln.st.state.FastConfirmationChecked config fcr' head
      ln.st.state.finalizedCheckpoint.root root) :
    ln.st.state.finalizedCheckpoint = anchor.finalizedCheckpoint := by
  by_contra other
  obtain ⟨epoch, -, -, startEpoch, epochOk, -, -, startOk, recent, -⟩ := checked
  obtain ⟨blockEpoch, blockOk, low, lagged⟩ :=
    finalized_old_direct ctx known clock nBound other epoch epochOk
  rw [startOk, Except.ok.injEq] at blockOk
  subst blockOk
  omega

/-! ## The walk of a call -/

/-- The start of an epoch is read by the clock no later than a call at a slot of that epoch.

The call's clock reads the start of its slot, and the slot's epoch starts at or before it. -/
private theorem epochStart_le_call {slot : Slot} {begin : UInt64}
    (positive : 0 < preset.SLOTS_PER_EPOCH.toNat)
    (beginOk : computeTimeAtSlotMs config genesisTimeMs slot = .ok begin)
    {epochStart : Slot} {start : UInt64}
    (epochStartOk :
      computeStartSlotAtEpoch preset (computeEpochAtSlot preset slot) = .ok epochStart)
    (startOk : computeTimeAtSlotMs config genesisTimeMs epochStart = .ok start) :
    start.toNat ≤ begin.toNat := by
  have le := (computeStartSlotAtEpoch_le_lt (UInt64.lt_iff_toNat_lt.mpr positive) epochStartOk).1
  obtain ⟨time, timeOk, -, timeLe⟩ :=
    exists_timeAtSlotMs_of_le (UInt64.le_iff_toNat_le.mpr le) beginOk
  rw [startOk, Except.ok.injEq] at timeOk
  subst timeOk
  exact UInt64.le_iff_toNat_le.mp timeLe

/-- A call that walks to its confirmed root supplies that root's checkpoint inputs.

The counts are of validators up and honest from the first slot of the call's epoch to the limit.

The call is a tick of the caller, read at the state it acts on, and one clock is shared by all.

No crash cuts a reaction, and signatures of honest validators are not forged on the run. -/
theorem walk_inputs_direct
    (ctx : StepCtx x pre Δ ΔW ΔR limit horizon anchorEpoch u events firstSlot)
    (unforgeable : UnforgeableOnRun x)
    (noCut : Framework.RealStsMulticastMultisetLog.NoCrashDuring x.toObservedRun)
    {i n : ℕ} {fcr after : FastConfirmationStore}
    (calls : CallAt x u optimistic events (getFastConfirmationStore anchor) i n fcr after)
    (callTick : x.lbl n = .tick u) {ln : Framework.RealStsMulticastMultisetLog.Local _ _ _}
    (known : (x.cfg n).nodes u = some ln) {tn : ℕ} (clock : (x.cfg n).clock u = some tn)
    (nBound : tn ≤ limit)
    {head : ForkChoiceNode} {slot : Slot} {start : Root} {source : BeaconState preset fork}
    {chain later : List Root}
    (headOk : ln.st.state.getHead config = .ok head)
    (slotOk : ln.st.state.getCurrentSlot config = .ok slot)
    (selects : ln.st.state.SelectsStart config (optimistic n) after fcr.confirmedRoot
      head.root slot start)
    (checked : ln.st.state.FastConfirmationChecked config after head.root start
      after.confirmedRoot)
    (sourceOk : ln.st.state.checkpointState after.currentEpochObservedJustifiedCheckpoint =
      .ok source)
    (walked : ln.st.state.getAncestorRoots head.root start =
      .ok (chain ++ after.confirmedRoot :: later))
    (confirmedAll : ∀ member ∈ chain ++ [after.confirmedRoot],
      ln.st.state.isOneConfirmed config (optimistic n) head.root source
        (ln.st.state.tallyVotes source) member = .ok true)
    (obligations : CallObligations x 0 limit u optimistic n fcr after)
    (startInv : CallInvariant x 0 limit anchor.finalizedCheckpoint.root u n start) :
    CallCheckpointInputs x 0 anchor.finalizedCheckpoint.root u n after head start
      after.confirmedRoot limit := by
  intro l t known' clock'
  obtain rfl : ln = l := Option.some.inj (known.symm.trans known')
  obtain rfl : tn = t := Option.some.inj (clock.symm.trans clock')
  obtain ⟨rootBlock, -, rootFound, -, -⟩ :=
    Store.slot_lt_of_mem_getAncestorRoots (member := after.confirmedRoot) walked (by simp)
      (by simp)
  have headAbove := (Store.parentRoot_of_getAncestorRoots walked rootFound).2.1
  have forward := ctx.forward_direct n known
  obtain ⟨callSlot, begin, callSlotOk, index, beginOk, atClock⟩ :=
    ctx.atSlots i n ln calls.2.1 known
  obtain rfl : slot = callSlot := Except.ok.inj (slotOk.symm.trans callSlotOk)
  rw [clock, Option.some.injEq] at atClock
  subst atClock
  refine ⟨checked, headAbove, ?_, ?_, ?_, ?_⟩
  · -- The call's count bounds give its reserved count off the epoch's first slot.
    --
    -- The count bounds give the honest count, over the window of the call's epoch.
    intro slot' epochStart startTime slotOk' inside epochStartOk startTimeOk ln' known''
      pulled anc fin target pulledOk targetOk ancOk finOk finAnchor
    obtain rfl : ln = ln' := Option.some.inj (known.symm.trans known'')
    obtain rfl : slot = slot' := Except.ok.inj (slotOk.symm.trans slotOk')
    have bounds := (obligations ln known head slot start source chain later headOk slotOk
      selects sourceOk walked).1 slot pulled anc fin target epochStart startTime slotOk inside
      epochStartOk startTimeOk pulledOk targetOk ancOk finOk finAnchor
    have maxLookahead : 1 ≤ preset.MAX_SEED_LOOKAHEAD.toNat := by
      have : 3 ≤ preset.MAX_SEED_LOOKAHEAD.toNat := ctx.exitWindow
      omega
    have startLe := epochStart_le_call ctx.positive beginOk epochStartOk startTimeOk
    exact honestTargetVotes_of_byzantineStakeAtMost_direct x unforgeable noCut ctx.hclock
      ctx.hacts ctx.anchored (UInt64.le_of_eq ctx.anchorSlot) ctx.sound ctx.maxAligned ctx.slots
      ctx.minLookahead maxLookahead (by have := ctx.ring; omega) ctx.stale ctx.increment callTick
      known clock nBound (startLe.trans nBound) nBound ⟨head, headOk, rfl⟩ bounds
  · -- The start's checked target is covered up to `limit + 1`, so up to the next instant.
    intro epoch currentOk startOk ln' known''
    obtain ⟨k, before, origin, tk, clockK, rootOk, originOk, below, checkedOrigin, cover⟩ :=
      (startInv ln known).2.2 epoch currentOk startOk ln' known''
    exact ⟨k, before, origin, tk, clockK, rootOk, originOk, below, checkedOrigin,
      honestHeadsCover_mono_direct cover le_rfl (by omega)⟩
  · -- At an epoch start no walked root of the current epoch is one-confirmed.
    intro slot' epoch rootEpoch slotOk' boundary currentOk rootOk same
    obtain rfl : slot = slot' := Except.ok.inj (slotOk.symm.trans slotOk')
    obtain rfl := Store.getCurrentStoreEpoch_eq slotOk currentOk
    subst rootEpoch
    have inside := ConfirmedCalls.not_start_of_confirmed forward ctx.slots
      (UInt64.le_of_eq ctx.anchorSlot) slotOk rootOk (confirmedAll _ (by simp))
    rw [boundary] at inside
    cases inside
  · -- Each call is at or after the first slot, so in epoch 2 or later and after the anchor's.
    intro epoch currentOk
    obtain rfl := Store.getCurrentStoreEpoch_eq slotOk currentOk
    have mono : (computeEpochAtSlot preset firstSlot).toNat ≤
        (computeEpochAtSlot preset slot).toNat := by
      simp only [computeEpochAtSlot, UInt64.toNat_div]
      exact Nat.div_le_div_right (by omega)
    have two := UInt64.le_iff_toNat_le.mp ctx.confirmationEpoch
    have before := UInt64.lt_iff_toNat_lt.mp ctx.anchorEpochBefore
    refine ⟨UInt64.lt_iff_toNat_lt.mpr ?_, UInt64.lt_iff_toNat_lt.mpr (by omega)⟩
    simp only [GENESIS_EPOCH, UInt64.toNat_add, UInt64.toNat_zero, UInt64.toNat_one] at two ⊢
    simp only [UInt64.toNat_ofNat] at two
    omega

/-- A call that confirms a walked root keeps the call invariant for that root.

The caller is known at the call, and its time is its own clock's reading there. -/
theorem walk_invariant_direct
    (ctx : StepCtx x pre Δ ΔW ΔR limit horizon anchorEpoch u events firstSlot)
    {i n : ℕ} {fcr after : FastConfirmationStore}
    (calls : CallAt x u optimistic events (getFastConfirmationStore anchor) i n fcr after)
    {ln : Framework.RealStsMulticastMultisetLog.Local _ _ _}
    (known : (x.cfg n).nodes u = some ln) {tn : ℕ} (clock : (x.cfg n).clock u = some tn)
    {head : ForkChoiceNode} {slot : Slot} {start : Root} {source : BeaconState preset fork}
    {chain later : List Root}
    (headOk : ln.st.state.getHead config = .ok head)
    (slotOk : ln.st.state.getCurrentSlot config = .ok slot)
    (checked : ln.st.state.FastConfirmationChecked config after head.root start
      after.confirmedRoot)
    (walked : ln.st.state.getAncestorRoots head.root start =
      .ok (chain ++ after.confirmedRoot :: later))
    (confirmedAll : ∀ member ∈ chain ++ [after.confirmedRoot],
      ln.st.state.isOneConfirmed config (optimistic n) head.root source
        (ln.st.state.tallyVotes source) member = .ok true)
    (startInv : CallInvariant x 0 limit anchor.finalizedCheckpoint.root u n start)
    (inputs : CallCheckpointInputs x 0 anchor.finalizedCheckpoint.root u n after head
      start after.confirmedRoot limit)
    (rootCovers : HonestHeadsCover x after.confirmedRoot tn (limit + 1)) :
    CallInvariant x 0 limit anchor.finalizedCheckpoint.root u n after.confirmedRoot := by
  intro l known'
  obtain rfl : ln = l := Option.some.inj (known.symm.trans known')
  have startInv := startInv ln known
  have inputs := inputs ln tn known clock
  obtain ⟨epoch, slot', rootEpoch, startEpoch, epochOk, slotOk', rootEpochOk, startEpochOk,
    recent, cases⟩ := checked
  obtain rfl : slot = slot' := Except.ok.inj (slotOk.symm.trans slotOk')
  obtain rfl := Store.getCurrentStoreEpoch_eq slotOk epochOk
  have rootAbove := Store.isAncestor_terminal_of_getAncestorRoots walked
    (by simp : after.confirmedRoot ∈ chain ++ after.confirmedRoot :: later)
  obtain ⟨startBlock, startHeld, -⟩ := ConfirmedCalls.found_of_blockEpoch startEpochOk
  have member : n ∈ events := List.mem_of_getElem? calls.2.1
  obtain ⟨callSlot, begin, callSlotOk, -, beginOk, atClock⟩ := ctx.atSlots i n ln calls.2.1 known
  obtain rfl : slot = callSlot := Except.ok.inj (slotOk.symm.trans callSlotOk)
  rw [clock, Option.some.injEq] at atClock
  subst atClock
  refine ⟨?_, ?_, ?_⟩
  · -- The root covers honest heads from the call on, so from the next slot's start.
    intro readSlot next following readOk nextOk followingOk
    obtain rfl : slot = readSlot := Except.ok.inj (slotOk.symm.trans readOk)
    have nextNat := (addChecked_ok_iff.mp nextOk).2
    obtain ⟨time, timeOk, -, timeLe⟩ := exists_timeAtSlotMs_of_le (slot := slot)
      (last := next)
      (UInt64.le_iff_toNat_le.mpr (by simp only [UInt64.toNat_one] at nextNat; omega))
      followingOk
    obtain rfl : time = begin := Except.ok.inj (timeOk.symm.trans beginOk)
    exact honestHeadsCover_mono_direct rootCovers (UInt64.le_iff_toNat_le.mp timeLe) le_rfl
  · -- The start's recent historical root is below the root too, since the start is below it.
    intro epoch readRootEpoch currentOk readRootOk _
    obtain rfl := Store.getCurrentStoreEpoch_eq slotOk currentOk
    obtain ⟨historical, historicalEpoch, epochStart, epochStartTime, above, historicalOk,
      historicalRecent, epochStartOk, epochStartTimeOk, cover⟩ :=
      startInv.2.1 _ startEpoch currentOk startEpochOk recent
    obtain ⟨_, found, -⟩ := ConfirmedCalls.found_of_blockEpoch historicalOk
    exact ⟨historical, historicalEpoch, epochStart, epochStartTime,
      Store.isAncestor_trans startHeld found rootAbove above,
      historicalOk, historicalRecent, epochStartOk, epochStartTimeOk, cover⟩
  · intro epoch currentOk readRootOk ln' known''
    obtain rfl : ln = ln' := Option.some.inj (known.symm.trans known'')
    obtain rfl := Store.getCurrentStoreEpoch_eq slotOk currentOk
    have rootSame : rootEpoch = computeEpochAtSlot preset slot :=
      Except.ok.inj (rootEpochOk.symm.trans readRootOk)
    -- The root here is of the current epoch.
    --
    -- The start's checked origin serves if the start is of that epoch.
    by_cases startSame : startEpoch = computeEpochAtSlot preset slot
    · -- The start's checked origin is below the root.
      obtain ⟨k, before, origin, tk, clockK, -, originOk, below, checkedOrigin, cover⟩ :=
        startInv.2.2 _ currentOk (startSame ▸ startEpochOk) ln known
      obtain ⟨_, found, -⟩ := ConfirmedCalls.found_of_blockEpoch originOk
      exact ⟨k, before, origin, tk, clockK, readRootOk, originOk,
        Store.isAncestor_trans startHeld found rootAbove below, checkedOrigin, cover⟩
    · -- Otherwise the root is its own origin, checked by this call.
      have target : ln.st.state.willCurrentTargetBeJustified config head.root = .ok true := by
        rcases cases with old | current
        · exact False.elim (old.2.1 rootSame)
        · exact current.2.1 rootSame startSame
      have inside := ConfirmedCalls.not_start_of_confirmed (ctx.forward_direct n known) ctx.slots
        (UInt64.le_of_eq ctx.anchorSlot) slotOk readRootOk (confirmedAll _ (by simp))
      obtain ⟨_, found, -⟩ := ConfirmedCalls.found_of_blockEpoch readRootOk
      exact ⟨n, le_rfl, after.confirmedRoot, begin.toNat, clock, readRootOk, readRootOk,
        Store.isAncestor_self found,
        Or.inr ⟨head, ln, known, ctx.upToDate n member ln _ known clock, currentOk, headOk,
          target, inputs.2.1,
          fun epochStart startTime epochStartOk startTimeOk =>
            inputs.2.2.1 slot epochStart startTime slotOk inside epochStartOk startTimeOk,
          slot, begin, slotOk, beginOk, rfl⟩, rootCovers⟩

end EthLib.Consensus.Models.Network.Direct
