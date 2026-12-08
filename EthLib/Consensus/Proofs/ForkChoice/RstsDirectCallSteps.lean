module

public import EthLib.Consensus.Proofs.ForkChoice.RstsDirectPins
public import EthLib.Consensus.Proofs.ForkChoice.RstsDirectCallRuns
public import EthLib.Consensus.Proofs.ForkChoice.RstsDirectConfirmed
public import EthLib.Consensus.Proofs.ForkChoice.RstsDirectBlockDelivery
public import EthLib.Consensus.Proofs.ForkChoice.RstsDirectSigners
public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.ConfirmedCallStep
public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.RootHeld
public import EthLib.Consensus.Proofs.ForkChoice.RstsDirectClock
public import EthLib.Consensus.Proofs.ForkChoice.RstsDirectObserved
import all EthLib.Consensus.Proofs.ForkChoice.RstsDirectCallRuns
import all EthLib.Consensus.Proofs.ForkChoice.RstsDirectObserved
import all EthLib.Consensus.Proofs.ForkChoice.RstsDirectConfirmed
import all EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.ConfirmedCalls
import all EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.ConfirmedCallStep

/-!
# Proofs: the facts and the walk of one call of a run of calls, directly on rsts runs

A call is an act of the caller: its store, clock and head are read at the step the call acts on.

A receiver that holds a confirmed root is read right after a tick of its own.

It is up at a step where its clock reads the call's slot start.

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
    {since : ℕ} (ctx : StepCtx x pre Δ ΔW ΔR limit since horizon anchorEpoch u events firstSlot) :
    ∀ n ∈ events, ∀ ln tn, (x.cfg n).nodes u = some ln → (x.cfg n).clock u = some tn →
      tn ≤ limit →
      CallInvariant x 0 ΔW since 0 limit anchor.finalizedCheckpoint.root u n
        anchor.finalizedCheckpoint.root ∧
      HonestHeadsCover x 0 ΔW anchor.finalizedCheckpoint.root since tn (limit + 1) := by
  intro n member ln tn known clock _
  have from_ (t : ℕ) : HonestHeadsCover x 0 ΔW anchor.finalizedCheckpoint.root since t (limit + 1)
  :=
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
    {since : ℕ} (ctx : StepCtx x pre Δ ΔW ΔR limit since horizon anchorEpoch u events firstSlot)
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

/-- The caller's finalized root keeps the call invariant at a call of the list.

The anchor's finalized root keeps it by the anchor's facts, and any other finalized root is old.

Honest stores agree on blocks and read honest finality across stores, to the limit.

The call is a tick of the caller, and its time is its own clock's reading there. -/
private theorem finalized_invariant_direct
    {since : ℕ} (ctx : StepCtx x pre Δ ΔW ΔR limit since horizon anchorEpoch u events firstSlot)
    (blocks : ∀ a b i j la lb ta tb, (x.cfg i).nodes a = some la →
      (x.cfg i).clock a = some ta → ta ≤ limit → (x.cfg j).nodes b = some lb →
      (x.cfg j).clock b = some tb → tb ≤ limit →
      ∀ (r : Root) (left right : BeaconBlock preset fork),
      la.st.state.blocks[r]? = some left → lb.st.state.blocks[r]? = some right → left = right)
    (finality : ∀ a b i j la lb ta tb, (x.cfg i).nodes a = some la →
      (x.cfg i).clock a = some ta → ta ≤ limit → (x.cfg j).nodes b = some lb →
      (x.cfg j).clock b = some tb → tb ≤ limit →
      ∀ second : Checkpoint, (second = lb.st.state.justifiedCheckpoint ∨
        second = lb.st.state.unrealizedJustifiedCheckpoint) →
      la.st.state.finalizedCheckpoint.epoch ≤ second.epoch →
      lb.st.state.getCheckpointBlock second.root la.st.state.finalizedCheckpoint.epoch =
        .ok la.st.state.finalizedCheckpoint.root)
    (anchorFacts : ∀ n ∈ events, ∀ ln tn, (x.cfg n).nodes u = some ln →
      (x.cfg n).clock u = some tn → tn ≤ limit →
      CallInvariant x 0 ΔW since 0 limit anchor.finalizedCheckpoint.root u n
        anchor.finalizedCheckpoint.root ∧
      HonestHeadsCover x 0 ΔW anchor.finalizedCheckpoint.root since tn (limit + 1))
    {n : ℕ} (member : n ∈ events) (callTick : x.lbl n = .tick u)
    {ln : Framework.RealStsMulticastMultisetLog.Local _ _ _}
    (callerKnown : (x.cfg n).nodes u = some ln) {tn : ℕ}
    (callerClock : (x.cfg n).clock u = some tn) (callBound : tn ≤ limit) :
    CallInvariant x 0 ΔW since 0 limit anchor.finalizedCheckpoint.root u n
      ln.st.state.finalizedCheckpoint.root := by
  by_cases same : ln.st.state.finalizedCheckpoint = anchor.finalizedCheckpoint
  · rw [same]
    exact (anchorFacts n member ln tn callerKnown callerClock callBound).1
  have old := finalized_old_direct ctx callerKnown callerClock callBound same
  intro l known'
  obtain rfl : ln = l := Option.some.inj (callerKnown.symm.trans known')
  refine ⟨?_, ?_, ?_⟩
  · intro slot next following slotOk nextOk followingOk earlier afterNext beforeEnd a i lw t hd
      receiverKnown receiverClock timeEq restarts upToDate headOk
    -- The call is at its slot start, a delay before the next slot's start.
    obtain ⟨index, indexOk⟩ := List.mem_iff_getElem?.mp member
    obtain ⟨slot', begin, slotOk', -, beginOk, atSlot⟩ :=
      ctx.atSlots index n ln indexOk callerKnown
    obtain rfl : slot' = slot := Except.ok.inj (slotOk'.symm.trans slotOk)
    obtain rfl : tn = begin.toNat := Option.some.inj (callerClock.symm.trans atSlot)
    obtain ⟨due, dueOk⟩ := ctx.fits.1
    have fit := ctx.fits.2 slot' next begin due following nextOk beginOk dueOk followingOk
    -- The receiver's last tick left its store, and was long enough after its restarts.
    have afterStart := anchor_time_lt_call_direct ctx.toCallsCtx indexOk callerKnown callerClock
    obtain ⟨m, mi, tick, lastTick, lm, knownM, clockM, sameState, sub, ready⟩ :=
      upToDate_at_last_tick_direct x receiverKnown receiverClock
        (show anchor.timeMs.toNat < t by omega) upToDate
    have restartsM := restarts m mi tick lastTick lm knownM clockM sameState sub
    -- The finalized fallback covers the receiver's head, read at that tick.
    have below := finalized_ancestor_of_heads_direct ctx.pos ctx.delivery ctx.hclock ctx.hacts
      ctx.relays ctx.slots ctx.positive ctx.window ctx.admitted ctx.fits ctx.anchored ctx.sound
      ctx.anchorSlot ctx.roots blocks
      (fun a b i j la lb ta tb ka ca ta' kb cb tb' =>
        finality a b i j la lb ta tb ka ca ta' kb cb tb' _ (.inl rfl))
      beginOk callTick callerKnown callerClock nextOk followingOk tick restartsM.1 knownM clockM
      (by omega) (by omega) ready (by rw [sameState]; exact headOk)
    rwa [sameState] at below
  · intro epoch rootEpoch epochOk rootOk recent
    obtain ⟨other, otherOk, low, lagged⟩ := old epoch epochOk
    rw [rootOk, Except.ok.injEq] at otherOk
    subst otherOk
    omega
  · intro epoch epochOk rootOk
    obtain ⟨other, otherOk, low, lagged⟩ := old epoch epochOk
    rw [rootOk, Except.ok.injEq] at otherOk
    subst otherOk
    omega

/-- A balance source no later than a held parent's epoch has its registry within the limit.

From Gloas the anchor's room bounds it.

The caller's store is read at a step where its own clock reads at most the limit. -/
private theorem source_within_direct
    {since : ℕ} (ctx : StepCtx x pre Δ ΔW ΔR limit since horizon anchorEpoch u events firstSlot)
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
    {since : ℕ} (ctx : StepCtx x pre Δ ΔW ΔR limit since horizon anchorEpoch u events firstSlot)
    {i n : ℕ} {fcr after : FastConfirmationStore}
    (calls : CallAt x u optimistic events (getFastConfirmationStore anchor) i n fcr after)
    {ln : Framework.RealStsMulticastMultisetLog.Local _ _ _}
    (known : (x.cfg n).nodes u = some ln) {tn : ℕ} (clock : (x.cfg n).clock u = some tn)
    (nBound : tn ≤ limit)
    (earlier : ∀ i' < i, ∀ n' fcr' after',
      CallAt x u optimistic events (getFastConfirmationStore anchor) i' n' fcr' after' →
      CallInvariant x 0 ΔW since 0 limit anchor.finalizedCheckpoint.root u n' after'.confirmedRoot)
      :
    CallInvariant x 0 ΔW since 0 limit anchor.finalizedCheckpoint.root u n fcr.confirmedRoot ∧
      HonestHeadsCover x 0 ΔW fcr.confirmedRoot since tn (limit + 1) := by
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
    have cover : HonestHeadsCover x 0 ΔW fcr.confirmedRoot since begin.toNat (limit + 1) :=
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
        HonestHeadsCover x 0 ΔW fcr.confirmedRoot since following.toNat (limit + 1) := by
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
    {since : ℕ} (ctx : StepCtx x pre Δ ΔW ΔR limit since horizon anchorEpoch u events firstSlot)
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
    {since : ℕ} (ctx : StepCtx x pre Δ ΔW ΔR limit since horizon anchorEpoch u events firstSlot)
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
    (obligations : CallObligations x ΔW since 0 limit u optimistic n fcr after)
    (startInv : CallInvariant x 0 ΔW since 0 limit anchor.finalizedCheckpoint.root u n start)
    -- The counts start at `since`, at most the anchor block's slot start.
    {anchorTime : UInt64}
    (anchorTimeOk : computeTimeAtSlotMs config genesisTimeMs anchorBlock.slot = .ok anchorTime)
    (sinceAnchor : since ≤ anchorTime.toNat) :
    CallCheckpointInputs x 0 ΔW since 0 anchor.finalizedCheckpoint.root u n after head start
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
    intro slot' epochStart startTime slotOk' inside epochStartOk startTimeOk
    obtain rfl : slot = slot' := Except.ok.inj (slotOk.symm.trans slotOk')
    -- The window's start is after the anchor block's slot start, so after `since`.
    have sinceStart : since ≤ startTime.toNat := by
      have epochLt :
          (getCurrentEpoch anchorState).toNat < (computeEpochAtSlot preset slot).toNat := by
        have mono : (computeEpochAtSlot preset firstSlot).toNat ≤
            (computeEpochAtSlot preset slot).toNat := by
          simp only [computeEpochAtSlot, UInt64.toNat_div]
          exact Nat.div_le_div_right (by omega)
        have := UInt64.lt_iff_toNat_lt.mp ctx.anchorEpochBefore
        omega
      have anchorLe : anchorBlock.slot ≤ epochStart := UInt64.le_iff_toNat_le.mpr (by
        have startNat := (computeStartSlotAtEpoch_ok_iff.mp epochStartOk).2
        rw [getCurrentEpoch_toNat, ← ctx.anchorSlot] at epochLt
        have := Nat.lt_mul_of_div_lt epochLt ctx.positive
        omega)
      obtain ⟨anchorTime', anchorTimeOk', -, anchorLeStart⟩ :=
        exists_timeAtSlotMs_of_le anchorLe startTimeOk
      rw [anchorTimeOk, Except.ok.injEq] at anchorTimeOk'
      subst anchorTime'
      have := UInt64.le_iff_toNat_le.mp anchorLeStart
      omega
    -- The counts start `ΔW` after time 0, by the signers' window.
    obtain ⟨-, signLo, -, -, signLoSince, signRoom, -⟩ := ctx.signedAll
    refine ⟨by omega, sinceStart, ?_⟩
    intro ln' known'' pulled anc fin target pulledOk targetOk ancOk finOk finAnchor
    obtain rfl : ln = ln' := Option.some.inj (known.symm.trans known'')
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
      known clock nBound (by omega) nBound ⟨head, headOk, rfl⟩
      bounds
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
    {since : ℕ} (ctx : StepCtx x pre Δ ΔW ΔR limit since horizon anchorEpoch u events firstSlot)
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
    (startInv : CallInvariant x 0 ΔW since 0 limit anchor.finalizedCheckpoint.root u n start)
    (inputs : CallCheckpointInputs x 0 ΔW since 0 anchor.finalizedCheckpoint.root u n after head
      start after.confirmedRoot limit)
    (rootCovers : HonestHeadsCover x 0 ΔW after.confirmedRoot since tn (limit + 1)) :
    CallInvariant x 0 ΔW since 0 limit anchor.finalizedCheckpoint.root u n after.confirmedRoot := by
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

/-! ## The root held by later receivers, up at the call's slot start -/

/-- A statement of a validator honest at a step, on the wire there, was signed at a tick of its own.

No crash cuts a reaction, and signatures of honest validators are not forged on the run. -/
private theorem exists_maySign_tick_of_signed_direct
    (x : Framework.RealStsMulticastMultisetLog.Exec
      (honestNode config checks sources anchorState anchorBlock assignment genesisTimeMs anchor))
    (unforgeable : UnforgeableOnRun x)
    (noCut : Framework.RealStsMulticastMultisetLog.NoCrashDuring x.toObservedRun)
    {n : ℕ} {m : Message preset fork}
    (sent : m ∈ sentOf (x.cfg n)) {v : ValidatorIndex} {data : AttestationData}
    (signed : (v, data) ∈ statements config checks anchorState anchorBlock m)
    (honest : v ∉ (x.cfg n).adv) :
    ∃ k < n, x.lbl k = .tick v ∧ ∃ l t, (x.cfg k).nodes v = some l ∧
      (x.cfg k).clock v = some t ∧
      MaySign config checks sources anchorState anchorBlock assignment genesisTimeMs v t
        l.st.view l.st.state data := by
  obtain ⟨k, before, e, fresh, -, carries, label, first⟩ :=
    exists_first_send_direct x unforgeable n m sent (v, data) signed honest
  have tick : x.lbl k = .tick v := by
    rcases label with tick | ⟨j, cut⟩
    · exact tick
    · exact absurd cut (noCut k v .tick j)
  obtain ⟨l, t, known, clock, allowed⟩ := honestSends_of_tick x label fresh
  rcases allowed (v, data) carries rfl with ⟨earlier, seen, carried⟩ | duty
  · exact (first earlier (view_subset_sentOf x known seen) carried).elim
  · exact ⟨k, before, tick, l, t, known, clock, duty⟩

/-- A root above an honest vote cast before a call's slot is held from the call's slot start on.

The receivers are read right after ticks of their own, and up at the call's slot start.

Otherwise two honest stores collide, or a held state's justification conflicts with a finality. -/
theorem rootHeld_of_honest_vote_direct (pre : Run config checks g ⟨fork, anchorState⟩)
    (pos : 0 < Δ) (delivery : Delivery x 0 Δ ΔW)
    (hclock : Framework.RealStsMulticastMultisetLog.ClockAtTime x.toObservedRun)
    (hacts : Framework.RealStsMulticastMultisetLog.ActsWithinSkew 0 x.toObservedRun)
    (relays : RelaysWithin IsBlockOrEnvelope ΔR x) (unforgeable : UnforgeableOnRun x)
    (noCut : Framework.RealStsMulticastMultisetLog.NoCrashDuring x.toObservedRun)
    (slots : 0 < config.SLOT_DURATION_MS)
    (fits : DelayFits fork config genesisTimeMs (ΔR + Δ)) {time : ℕ}
    (admitted : BlocksAdmitted x 0 (ΔR + Δ) time) (prompt : Prompt x time)
    (anchorStore : getForkchoiceStore config anchorState anchorBlock = .ok anchor)
    (sound : Invariant anchorState) (anchorSlot : anchorBlock.slot = anchorState.slot)
    (anchorBoundary : isStartSlotAtEpoch preset anchorBlock.slot = .ok true)
    (inHorizon : HonestStoreEpochsBounded x horizon time)
    (roots : HeldBlockStateRootsNonzero x time)
    (anchorParent : AnchorParentAbsent x time) (params : DirectSafety.Parameters preset)
    (genesis : Genesis config checks g) (upgrade : HeldStatesBeforeUpgrade x time)
    (enough : HeldRunStakeFloor x pre horizon time)
    (floor : HeldTerminalStakeFloor x horizon time)
    {n : ℕ} {ln : Framework.RealStsMulticastMultisetLog.Local _ _ _}
    (callerKnown : (x.cfg n).nodes u = some ln) {slot : Slot} {begin : UInt64}
    (beginOk : computeTimeAtSlotMs config genesisTimeMs slot = .ok begin)
    (callerClock : (x.cfg n).clock u = some begin.toNat) (within : begin.toNat ≤ time)
    -- The receivers meet the condition since a time before the call's slot start.
    {since : ℕ} (sinceBefore : since < begin.toNat)
    {root : Root} {block : BeaconBlock preset fork} {rootState : BeaconState preset fork}
    (known : ln.st.state.blocks[root]? = some block)
    (stored : ln.st.state.blockStates[root]? = some rootState)
    (recent : (computeEpochAtSlot preset slot).toNat ≤
      rootState.currentJustifiedCheckpoint.epoch.toNat + 2)
    -- A validator not corrupted at a step whose wire carries its vote voted before the slot.
    --
    -- The vote is for a descendant of the root, and the step is no later than the call.
    (vote : ∃ v i, v ∉ (x.cfg i).adv ∧ x.stamp i ≤ x.stamp n ∧ ∃ m ∈ sentOf (x.cfg i), ∃ data,
      (v, data) ∈ statements config checks anchorState anchorBlock m ∧ data.slot < slot ∧
      ln.st.state.isAncestor ⟨data.beaconBlockRoot, .pending⟩ ⟨root, .pending⟩ = .ok true) :
    HonestHoldsFrom x 0 ΔW root since begin.toNat time ∨ HonestCollision x time ∨
      HeldStateFinalityEvidence x pre time := by
  have positive : 0 < preset.SLOTS_PER_EPOCH.toNat := params.slots
  have window : 2 * preset.SLOTS_PER_EPOCH.toNat ≤ preset.SLOTS_PER_HISTORICAL_ROOT.toNat := by
    have := params.roots
    omega
  -- Every held state reads every honest finality at or below its justification.
  rcases heldFinality_or_evidence_direct x pre anchorStore sound anchorSlot anchorBoundary slots
      inHorizon roots anchorParent params genesis upgrade enough floor with reads | evidence
  swap
  · exact .inr (.inr evidence)
  -- Honest stores up to the time agree on every shared root, or two of them collide.
  rcases blocksAgree_or_collision_direct x time with agree | collide
  swap
  · exact .inr (.inl collide)
  left
  have reached (w : ValidatorIndex) (k : ℕ) (l : Framework.RealStsMulticastMultisetLog.Local _ _ _)
      (isKnown : (x.cfg k).nodes w = some l) :=
    (reachable_direct x (fun _ => Store.Reachable.anchor anchorStore) k w l isKnown).1
  have anchorLe : anchorBlock.slot ≤ anchorState.slot := UInt64.le_of_eq anchorSlot
  obtain ⟨v, i, honest, -, m, sent, data, signed, early, descends⟩ := vote
  -- The signer held its head, the voted block, at the deadline of the vote, at a tick of its own.
  obtain ⟨k, -, signerTick, lk, tk, signerKnown, signerClock, maySign⟩ :=
    exists_maySign_tick_of_signed_direct x unforgeable noCut sent signed honest
  obtain ⟨_, _, deadline, signerGenesis, _, honestData, _⟩ := maySign
  obtain ⟨head, headBlock, _, _, _, headHeld, _, _, made⟩ := honestData
  have dataRoot := (getAttestationData_eq_ok_iff.mp made).2.2.2.1
  -- The deadline of the vote, plus the delay, is before the call, on the clocks.
  have late : tk + (ΔR + Δ) ≤ begin.toNat :=
    fits.deadline_add_le deadline (computeSlotAtTimeMs_computeTimeAtSlotMs slots beginOk) early
  have kTime : tk ≤ time := by omega
  have same := agree u v n k ln lk begin.toNat tk callerKnown callerClock within signerKnown
    signerClock kTime
  -- So the signer held the root then.
  have signerDescends := Store.isAncestor_of_same_blocks (reached v k lk signerKnown) same known
    ((reached u n ln callerKnown).anchorSlot_le anchorLe known) ⟨headBlock, dataRoot ▸ headHeld⟩
    descends
  obtain ⟨signerBlock, signerHeld⟩ := Store.held_of_isAncestor signerDescends
  -- The signer's tick is at the real time of its reading.
  have signerReal := (tick_at_real_time x hclock hacts signerClock signerTick).1
  -- Every honest store runs on the model's genesis, as the signer's does.
  have genesisOf := genesisTimeMs_eq_of_honest_direct x signerKnown signerGenesis
  -- A receiver up to date right after a tick at the start of the call's slot holds the root.
  have receipt (w : ValidatorIndex) (r : ℕ) (acts : x.lbl r = .tick w)
      (restarts : RestartsBefore x 0 ΔW r w)
      (lw : Framework.RealStsMulticastMultisetLog.Local _ _ _)
      (receiverKnown : (x.cfg (r + 1)).nodes w = some lw)
      (receiverClock : (x.cfg (r + 1)).clock w = some begin.toNat)
      (current : UpToDate config checks sources begin.toNat lw.st.view lw.st.state) :
      ∃ b : BeaconBlock preset fork, lw.st.state.blocks[root]? = some b := by
    have reachedW := reached w (r + 1) lw receiverKnown
    have slotOk : lw.st.state.getCurrentSlot config = .ok slot :=
      getCurrentSlot_of_slot_start_direct x slots receiverKnown receiverClock
        (genesisOf w (r + 1) lw receiverKnown) beginOk rfl current
    have epochOk : lw.st.state.getCurrentStoreEpoch config =
        .ok (computeEpochAtSlot preset slot) := by
      simp [Store.getCurrentStoreEpoch, slotOk, bind, Except.bind, pure, Except.pure]
    -- The receiver's finality is held, as the anchor state's root is not zero.
    obtain ⟨anchorKey, -, anchorFound⟩ := reachedW.anchor_known
    have nonzero := roots w (r + 1) lw begin.toNat receiverKnown receiverClock within anchorKey
      anchorBlock anchorFound
    have finalizedKnown := reachedW.finalized_known sound anchorLe positive window nonzero
    -- The caller reads the receiver's finality on the root's chain.
    have callerRead : ln.st.state.getCheckpointBlock root
        lw.st.state.finalizedCheckpoint.epoch = .ok lw.st.state.finalizedCheckpoint.root := by
      -- The finality is the anchor's, or at most the root's realized justification.
      have finalLe : lw.st.state.finalizedCheckpoint.epoch ≤ getCurrentEpoch anchorState ∨
          lw.st.state.finalizedCheckpoint.epoch ≤ rootState.currentJustifiedCheckpoint.epoch := by
        rcases (forwardReachable_direct x (fun _ => Store.ForwardReachable.anchor anchorStore)
            (r + 1) w lw receiverKnown).1.finalized_add_two_le_or_anchor sound slots epochOk with
          lag | low
        · exact .inr (UInt64.le_iff_toNat_le.mpr (by omega))
        · exact .inl low
      by_cases jAnchor : rootState.currentJustifiedCheckpoint.epoch ≤ getCurrentEpoch anchorState
      · -- The finality is the anchor checkpoint, read from any held root.
        have atAnchor := finalLe.elim id (fun le => UInt64.le_trans le jAnchor)
        obtain ⟨epochEq, rootHash⟩ := reachedW.finalized_eq_anchor_of_epoch_le atAnchor
        rw [epochEq]
        exact (reached u n ln callerKnown).getCheckpointBlock_anchor anchorSlot anchorBoundary
          (anchorParent u n ln begin.toNat callerKnown callerClock within) known rootHash
      have later : getCurrentEpoch anchorState < rootState.currentJustifiedCheckpoint.epoch :=
        UInt64.not_le.mp jAnchor
      have belowJustified : lw.st.state.finalizedCheckpoint.epoch ≤
          rootState.currentJustifiedCheckpoint.epoch :=
        finalLe.elim (fun le => UInt64.le_of_lt (UInt64.lt_of_le_of_lt le later)) id
      have justifiedRead := reads w u (r + 1) n lw ln begin.toNat begin.toNat receiverKnown
        receiverClock within callerKnown callerClock within root rootState stored later
        belowJustified
      have rootRead : ln.st.state.getCheckpointBlock root
          rootState.currentJustifiedCheckpoint.epoch =
            .ok rootState.currentJustifiedCheckpoint.root := by
        obtain ⟨callerKey, -, callerAnchor⟩ := (reached u n ln callerKnown).anchor_known
        rcases (reached u n ln callerKnown).getCheckpointBlock_of_blockState sound anchorLe
            positive window stored (.inl (by simp)) later with ⟨ok, -⟩ | zero
        · exact ok
        · rw [(reached u n ln callerKnown).anchorState_root, Except.ok.injEq] at zero
          exact absurd zero (roots u n ln begin.toNat callerKnown callerClock within callerKey
            anchorBlock callerAnchor)
      rw [Store.getCheckpointBlock_trans rootRead belowJustified]
      exact justifiedRead
    -- So the signer reads it too.
    have signerFinal : lk.st.state.getCheckpointBlock root
        lw.st.state.finalizedCheckpoint.epoch = .ok lw.st.state.finalizedCheckpoint.root := by
      obtain ⟨boundary, ancestor, boundaryOk, walk, -⟩ :=
        Store.getCheckpointBlock_walk_root callerRead
      obtain ⟨reachedBlock, reachedFound, reachedLe⟩ := Store.getAncestor_le walk
      exact Store.getCheckpointBlock_of_same_blocks (reached v k lk signerKnown) same boundaryOk
        (UInt64.le_trans ((reached u n ln callerKnown).anchorSlot_le anchorLe reachedFound)
          reachedLe) ⟨signerBlock, signerHeld⟩ callerRead
    -- The block is delivered from the signer's tick to the receiver's, a delay apart.
    have receiverClock₀ : (x.cfg r).clock w = some begin.toNat :=
      ((x.step_at r).clock_eq (by rw [acts]; intro _; simp) (by rw [acts]; simp)).symm.trans
        receiverClock
    have receiverReal := (tick_at_real_time x hclock hacts receiverClock₀ acts).1
    have delay : max (x.stamp (k + 1)) ((0 : ℕ) : ℝ) + (ΔR + Δ : ℕ) ≤ x.stamp (r + 1) := by
      rw [signerReal, receiverReal]
      have cast : ((tk + (ΔR + Δ) : ℕ) : ℝ) ≤ (begin.toNat : ℝ) := by exact_mod_cast late
      push_cast at cast ⊢
      rw [max_eq_left (by positivity)]
      linarith
    obtain ⟨found, -⟩ := (blocks_of_partiallySynchronous_of_anchorSlot_direct x pos delivery
      hclock hacts relays (fun _ => anchorLe) admitted anchorStore signerKnown acts restarts
      (known_before_tick_direct x acts).choose_spec receiverKnown receiverClock
      (by exact_mod_cast delay) within
      (store_upToDate_with_record_before_of_after_direct x
        (known_before_tick_direct x acts).choose_spec receiverKnown current) finalizedKnown
      signerHeld signerFinal).resolve_right (not_honestCollision_of_agree_direct agree)
    exact ⟨signerBlock, found⟩
  intro w j lj t acts receiverKnown receiverClock condition atLeast atMost current
  have restarts := condition.1
  by_cases sameTime : t = begin.toNat
  · subst sameTime
    exact receipt w j acts restarts lj receiverKnown receiverClock current
  -- Otherwise the receiver was up to date right after a tick at the start of the call's slot.
  obtain ⟨i₀, upClock, upKnown, upAlive⟩ := condition.2.2.2 slot begin beginOk sinceBefore atLeast
  obtain ⟨o, oLe, t₀, online⟩ := exists_comesOnlineAt_of_nodes x i₀ w upKnown
  have startedLe := le_clock_of_comesOnlineAt online oLe.le upClock
  obtain ⟨r, lr, tickR, knownR, clockR, upToDateR⟩ :=
    prompt w slot begin beginOk o t₀ online startedLe within ⟨i₀, upClock, upKnown, upAlive⟩
  have restartsR := condition.2.1 slot begin beginOk sinceBefore atLeast r tickR clockR
  obtain ⟨b, found⟩ := receipt w r tickR restartsR lr knownR clockR upToDateR
  have order : r + 1 ≤ j + 1 := by
    by_contra! after
    have back := own_clock_mono x receiverClock clockR after.le
    omega
  exact ⟨b, blocks_of_le_direct x order knownR receiverKnown found⟩

open Classical in
/-- A call that walks to its confirmed root has the root held from the call's slot start on.

The receivers are read right after ticks of their own, and up at the call's slot start.

The call is a tick of the caller, read at the state it acts on, and one clock is shared by all.

Otherwise one of the call step's evidence alternatives holds. -/
theorem walk_holds_direct
    {since : ℕ} (ctx : StepCtx x pre Δ ΔW ΔR limit since horizon anchorEpoch u events firstSlot)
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
    (obligations : CallObligations x ΔW since 0 limit u optimistic n fcr after)
    -- The receivers meet the condition since a time before the call.
    (sinceBefore : since < tn) :
    HonestHoldsFrom x 0 ΔW after.confirmedRoot since tn limit ∨ Bad x pre limit := by
  have rootMem : after.confirmedRoot ∈ chain ++ [after.confirmedRoot] := by simp
  have rootWalked : after.confirmedRoot ∈ chain ++ after.confirmedRoot :: later := by simp
  -- The root's realized post-state, from the call's realized guard.
  obtain ⟨-, realized, -, members⟩ :=
    obligations ln known head slot start source chain later headOk slotOk selects sourceOk walked
  obtain ⟨block, rootState, blockFound, stateFound, recent⟩ := realized _ rootMem
  have blockOk := Store.block_ok_iff.mpr blockFound
  -- The call's time is the start of its slot.
  obtain ⟨callSlot, begin, callSlotOk, -, beginOk, atClock⟩ := ctx.atSlots i n ln calls.2.1 known
  obtain rfl : slot = callSlot := Except.ok.inj (slotOk.symm.trans callSlotOk)
  rw [clock, Option.some.injEq] at atClock
  subst atClock
  -- The caller's store is reachable, with a forward clock.
  have forwardWith := (forwardReachableWith_direct x
    (fun _ => Store.ForwardReachableWith.anchor ctx.anchored) n u ln known).1
  have reached := forwardWith.reachable
  have anchorLe : anchorBlock.slot ≤ anchorState.slot := UInt64.le_of_eq ctx.anchorSlot
  -- The balance source is on the chain of each walked member's parent.
  have onChainAll := sourceOnParentChain_of_walk_direct ctx.anchored ctx.sound ctx.anchorSlot
    ctx.anchorBoundary ctx.slots ctx.positive ctx.long ctx.window ctx.roots ctx.absent
    ctx.anchorEpochBefore ctx.atSlots calls known clock nBound headOk slotOk selects checked walked
  -- The root is above the start, and the call is at most one epoch after the start.
  obtain ⟨rootBlock, startBlock, rootBlockOk, startBlockOk, aboveStart⟩ :=
    Store.slot_lt_of_mem_getAncestorRoots walked (by simp) rootWalked
  rw [blockOk, Except.ok.injEq] at rootBlockOk
  subst rootBlock
  obtain ⟨epoch, checkedSlot, rootEpoch, startEpoch, epochOk, checkedSlotOk, -, startEpochOk,
    epochLe, -⟩ := checked
  have epochEq : computeEpochAtSlot preset slot = epoch :=
    (Store.getCurrentStoreEpoch_eq slotOk epochOk).symm
  have startEpochEq : computeEpochAtSlot preset startBlock.slot = startEpoch := by
    simpa [Store.getBlockEpoch, startBlockOk, bind, Except.bind, pure, Except.pure] using
      startEpochOk
  subst epochEq startEpochEq
  have startRoot := epoch_le_of_slot_le (preset := preset) startBlock.slot block.slot
    (UInt64.lt_iff_toNat_lt.mp aboveStart).le
  have callNear : (computeEpochAtSlot preset slot).toNat ≤
      (computeEpochAtSlot preset block.slot).toNat + 1 := by
    omega
  have recency : (computeEpochAtSlot preset slot).toNat ≤
      rootState.currentJustifiedCheckpoint.epoch.toNat + 2 := by
    omega
  -- The terms of the root's one-confirmation.
  have confirmed := confirmedAll _ rootMem
  obtain ⟨support, threshold, supportOk, thresholdOk, -⟩ :=
    Store.exists_threshold_lt_of_isOneConfirmed confirmed
  obtain ⟨readSlot, readBlock, parent, boost, first, last, maximum, discount, adversary,
    readSlotOk, readBlockOk, parentOk, boostOk, firstOk, lastOk, maximumOk, discountOk,
    adversaryOk⟩ := Store.computeSafetyThreshold_eq_ok thresholdOk
  obtain rfl : slot = readSlot := Except.ok.inj (slotOk.symm.trans readSlotOk)
  rw [blockOk, Except.ok.injEq] at readBlockOk
  subst readBlock
  obtain ⟨beforeBlock, parentParticipants, -, beforeOk, parentParticipantsOk, -, -⟩ :=
    Store.exists_stake_parentVotersOf_of_computeEmptySlotSupportDiscount blockOk parentOk
      firstOk discountOk
  -- The window after the parent starts no later than the call's slot.
  have lower := reached.parentsBelow anchorLe (ctx.absent u n ln begin.toNat known clock nBound)
    after.confirmedRoot block parent blockFound (Store.block_ok_iff.mp parentOk)
  obtain ⟨nowSlot, nowSlotOk, blocksLe, -⟩ :=
    forwardWith.forwardReachable.slots_le_current ctx.slots anchorLe
  obtain rfl : slot = nowSlot := Except.ok.inj (slotOk.symm.trans nowSlotOk)
  have firstLeSlot : first ≤ slot := by
    have firstNat := (addChecked_ok_iff.mp firstOk).2
    have blockLe := UInt64.le_iff_toNat_le.mp (blocksLe _ _ blockFound)
    have parentLt := UInt64.lt_iff_toNat_lt.mp lower
    simp only [UInt64.toNat_one] at firstNat
    exact UInt64.le_iff_toNat_le.mpr (by omega)
  obtain ⟨firstTime, firstTimeOk, -, firstTimeLe⟩ := exists_timeAtSlotMs_of_le firstLeSlot beginOk
  have firstTimeNat := UInt64.le_iff_toNat_le.mp firstTimeLe
  -- The source window's reserve, at the reference store.
  obtain ⟨shift, -, -, -, reserveAll, -, -⟩ := members _ rootMem ln begin.toNat known clock block
    parent first last beforeBlock boost maximum support discount adversary parentParticipants
    blockOk parentOk boostOk firstOk lastOk beforeOk maximumOk parentParticipantsOk supportOk
    discountOk adversaryOk
  obtain ⟨w, m, lw, tw, referenceSlot, finish, knownW, clockW, limitLe, current', referenceOk,
    finishOk⟩ := ctx.reference
  have epochStartOk := computeStartSlotAtEpoch_computeEpochAtSlot (preset := preset) slot
  have epochStartLe := (computeStartSlotAtEpoch_le_lt (UInt64.lt_iff_toNat_lt.mpr ctx.positive)
    epochStartOk).1
  obtain ⟨epochStartTime, epochStartTimeOk, -, -⟩ :=
    exists_timeAtSlotMs_of_le (UInt64.le_iff_toNat_le.mpr epochStartLe) beginOk
  have reserve := reserveAll w m lw tw referenceSlot finish knownW clockW limitLe current'
    referenceOk finishOk firstTime _ epochStartTime firstTimeOk epochStartOk epochStartTimeOk
  -- The reference store's last slot is no earlier than the call's.
  have lastLe : last ≤ finish := previousSlot_le_of_time_le_direct x known knownW clock clockW
    (by omega) current' slotOk referenceOk lastOk finishOk
  -- The range of the adversary and its committees.
  obtain ⟨startSlot, firstLe, startLe, startEpochLe, rangeOk⟩ :=
    Store.adversaryRange_start slotOk blockOk parentOk firstOk lastOk lower adversaryOk
  obtain ⟨weight, equivocation, -, equivocationOk⟩ :=
    Store.computeAdversarialWeight_eq_ok rangeOk
  obtain ⟨participants, participantsOk, -⟩ :=
    Store.exists_stake_equivocatorsOf_of_getEquivocationScore equivocationOk
  -- The honest validators are those up and honest from the reserves' window to the limit.
  --
  -- They are up at each slot start after `since`, up to the limit.
  set H : Set ValidatorIndex := {v | v ∈ UpHonest x
    (min (min firstTime.toNat epochStartTime.toNat) since - ΔW) limit ∧
    UpAtSlotStarts x v since limit} with hH
  have byzantine : ByzantineStakeAtMost (fun v => balanceAt source v.toNat)
      (Store.activeMembers source participants) H
      config.CONFIRMATION_BYZANTINE_THRESHOLD.toNat 100 := by
    by_cases ordered : startSlot ≤ last
    · refine ⟨by norm_num, ?_⟩
      have bound := reserve startSlot last participants firstLe ordered lastLe participantsOk
      simp only [hH] at bound ⊢
      omega
    · have empty : last < startSlot := by
        rw [UInt64.lt_iff_toNat_lt]
        rw [UInt64.le_iff_toNat_le] at ordered
        omega
      rw [Store.getCommitteesBetweenSlots_of_gt empty, Except.ok.injEq] at participantsOk
      subst participants
      have none : Store.activeMembers source ∅ = ∅ := by
        simp [Store.activeMembers]
      refine ⟨by norm_num, ?_⟩
      rw [none]
      simp [stake_empty]
  -- The call is a tick of the caller, at the real time of its reading, within the window.
  have callTime : x.stamp n ≤ limit :=
    (tick_at_real_time x ctx.hclock ctx.hacts clock callTick).2.trans (by exact_mod_cast nBound)
  have honestAtCall : ∀ v ∈ H, v ∉ (x.cfg n).adv := fun v member =>
    UpHonest.not_adv member.1 (by omega) callTime
  -- Lemmas 4 and 3: the honest supporters of the root carry positive stake.
  have descends : ln.st.state.isAncestor ⟨head.root, .pending⟩
      ⟨after.confirmedRoot, .pending⟩ = .ok true :=
    (Store.parentRoot_of_getAncestorRoots walked blockOk).2.1
  have inside := forwardWith.supportersOf_mem_committees_of_near (balanceSource := source) anchorLe
    ctx.minLookahead (by have : 3 ≤ preset.MAX_SEED_LOOKAHEAD.toNat := ctx.exitWindow; omega)
    (by have := ctx.ring; omega) slotOk blockOk startLe lastOk descends (by omega)
    participantsOk
  have positive := Store.lt_two_mul_honest_supportersOf_of_isOneConfirmed (J := H)
    (source_within_direct ctx known clock nBound sourceOk parentOk
      (onChainAll _ rootMem block parent blockOk parentOk).1) slotOk blockOk
    parentOk boostOk firstOk lastOk maximumOk discountOk adversaryOk rangeOk participantsOk
    confirmed inside (reached.checkpointState_aligned ctx.sound ctx.maxAligned sourceOk)
    ctx.increment
    (fun v listed member => honestAtCall v member
      (equivocatingIndices_honest_direct x unforgeable noCut ctx.slots
        (fun v member => by
          rw [Store.getForkchoiceStore_equivocatingIndices ctx.anchored] at member
          simp at member) n known v listed))
    byzantine
  have discountLe := UInt64.le_iff_toNat_le.mp
    (Store.computeEmptySlotSupportDiscount_le blockOk parentOk firstOk lastOk maximumOk
      discountOk (blocksLe _ _ blockFound))
  obtain ⟨v, supporter, honest⟩ : ∃ v ∈ ln.st.state.supportersOf source
      ⟨after.confirmedRoot, .pending⟩, v ∈ H := by
    by_contra absent
    have empty : {v ∈ ln.st.state.supportersOf source
        ⟨after.confirmedRoot, .pending⟩ | v ∈ H} = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro v member
      exact absent ⟨v, (Finset.mem_filter.mp member).1, (Finset.mem_filter.mp member).2⟩
    rw [empty, stake_empty] at positive
    omega
  -- The supporter's vote is on the wire at the call, before the call slot, for a descendant.
  have vote : ∃ v i, v ∉ (x.cfg i).adv ∧ x.stamp i ≤ x.stamp n ∧ ∃ m ∈ sentOf (x.cfg i),
      ∃ data, (v, data) ∈ statements config checks anchorState anchorBlock m ∧
        data.slot < slot ∧
        ln.st.state.isAncestor ⟨data.beaconBlockRoot, .pending⟩
          ⟨after.confirmedRoot, .pending⟩ = .ok true := by
    obtain ⟨message, supported, latest, -, supportedOk, voteDescends⟩ :=
      ln.st.state.exists_of_voteCountsFor (Store.voteCountsFor_of_mem_supportersOf supporter)
    obtain ⟨attestation, sentMessage, inView, messageEq, signed, origin⟩ :=
      exists_signed_origin_of_latestMessages_direct x ctx.anchored known latest
    subst messageEq
    rw [Store.isAncestor_getSupportedNode supportedOk] at voteDescends
    obtain ⟨readSlot, readSlotOk, past⟩ := origin.past
    obtain rfl : slot = readSlot := Except.ok.inj (slotOk.symm.trans readSlotOk)
    exact ⟨v, n, honestAtCall v honest, le_rfl, sentMessage, view_subset_sentOf x known inView,
      attestation.data, signed, past, voteDescends⟩
  rcases rootHeld_of_honest_vote_direct pre ctx.pos ctx.delivery ctx.hclock ctx.hacts ctx.relays
      unforgeable noCut ctx.slots ctx.fits ctx.admitted ctx.prompt ctx.anchored ctx.sound
      ctx.anchorSlot ctx.anchorBoundary ctx.bounded ctx.roots ctx.absent ctx.parameters
      ctx.genesis ctx.heldEarly ctx.enough ctx.terminal known beginOk clock nBound sinceBefore
      blockFound
      stateFound recency vote with
    holds | collision | evidence
  · exact .inl holds
  · exact .inr (.inl collision)
  · exact .inr (.inr (.inr (.inr (.inr evidence))))

end EthLib.Consensus.Models.Network.Direct
