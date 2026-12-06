module

public import EthLib.Consensus.Proofs.ForkChoice.RstsDirectCallRuns
public import EthLib.Consensus.Proofs.ForkChoice.RstsDirectHistoricalReads
public import EthLib.Consensus.Proofs.ForkChoice.RstsDirectHistorical
public import EthLib.Consensus.Proofs.ForkChoice.RstsDirectViews
public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.ConfirmedRoot
import all EthLib.Consensus.Proofs.ForkChoice.RstsDirectHistoricalReads

/-!
# Proofs: a call's observed and finalized checkpoints at later honest receivers, on rsts runs

An honest caller's finalized root is on the heads of later up-to-date honest receivers.

A call's observed epoch is at most the justified epoch of each later up-to-date honest receiver.

Each call of the caller is a tick of its own, read at the step it acts on.

Each receiver is read right after a tick of its own, after its restarts by the catch-up bound.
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
  {optimistic : ℕ → OptimisticStore preset fork}

/-! ## The finalized root of a caller on later honest heads -/

open Framework.RealStsMulticastMultisetLog in
/-- With block agreement and finality reads, an honest caller's finalized root is on later heads.

The call is a tick at a slot start, and the receiver is read right after a tick of its own.

The receiver's clock reads from the next slot start through `last`. -/
theorem finalized_ancestor_of_heads_direct {Δ ΔW ΔR last : ℕ} (pos : 0 < Δ)
    (delivery : Delivery x 0 Δ ΔW) (hclock : ClockAtTime x.toObservedRun)
    (hacts : ActsWithinSkew 0 x.toObservedRun) (relays : RelaysWithin IsBlockOrEnvelope ΔR x)
    (slots : 0 < config.SLOT_DURATION_MS)
    (positive : 0 < preset.SLOTS_PER_EPOCH.toNat)
    (window : 2 * preset.SLOTS_PER_EPOCH.toNat ≤ preset.SLOTS_PER_HISTORICAL_ROOT.toNat)
    (admitted : BlocksAdmitted x 0 (ΔR + Δ) last)
    (fits : DelayFits fork config genesisTimeMs (ΔR + Δ))
    (anchored : getForkchoiceStore config anchorState anchorBlock = .ok anchor)
    (sound : Invariant anchorState) (anchorSlot : anchorBlock.slot = anchorState.slot)
    (roots : HeldBlockStateRootsNonzero x last)
    -- Through `last`, honest stores agree on the block at each common root.
    (agree : ∀ a b i j la lb ta tb, (x.cfg i).nodes a = some la → (x.cfg i).clock a = some ta →
      ta ≤ last → (x.cfg j).nodes b = some lb → (x.cfg j).clock b = some tb → tb ≤ last →
      ∀ (r : Root) (left right : BeaconBlock preset fork),
      la.st.state.blocks[r]? = some left → lb.st.state.blocks[r]? = some right → left = right)
    -- Through `last`, a justified root reads each honest finalized checkpoint of no later epoch.
    (crossFinal : ∀ a b i j la lb ta tb, (x.cfg i).nodes a = some la →
      (x.cfg i).clock a = some ta → ta ≤ last → (x.cfg j).nodes b = some lb →
      (x.cfg j).clock b = some tb → tb ≤ last →
      la.st.state.finalizedCheckpoint.epoch ≤ lb.st.state.justifiedCheckpoint.epoch →
      lb.st.state.getCheckpointBlock lb.st.state.justifiedCheckpoint.root
        la.st.state.finalizedCheckpoint.epoch = .ok la.st.state.finalizedCheckpoint.root)
    {w : ValidatorIndex} {n k : ℕ} {s next : Slot} {begin following : UInt64}
    -- The call is a tick of the caller, whose clock reads the computed start of slot `s`.
    (beginOk : computeTimeAtSlotMs config genesisTimeMs s = .ok begin)
    (callTick : x.lbl n = .tick u) {lu : Local _ _ _} (callerKnown : (x.cfg n).nodes u = some lu)
    (atStart : (x.cfg n).clock u = some begin.toNat) (nextOk : addChecked s 1 = .ok next)
    -- The receiver is read right after a tick, after its restarts by the catch-up bound.
    (followingOk : computeTimeAtSlotMs config genesisTimeMs next = .ok following)
    (acts : x.lbl k = .tick w) (restarts : RestartsBefore x 0 ΔW k w) {lw : Local _ _ _}
    (receiverKnown : (x.cfg (k + 1)).nodes w = some lw) {tk : ℕ}
    (receiverClock : (x.cfg (k + 1)).clock w = some tk)
    (afterNext : following.toNat ≤ tk) (byLast : tk ≤ last)
    (ready : UpToDate config checks sources tk lw.st.view lw.st.state)
    {head : ForkChoiceNode} (headOk : lw.st.state.getHead config = .ok head) :
    lw.st.state.isAncestor head ⟨lu.st.state.finalizedCheckpoint.root, .pending⟩ = .ok true := by
  -- The caller is at its slot start, a delay before the next slot's start.
  obtain ⟨due, dueOk⟩ := fits.1
  have fit := fits.2 s next begin due following nextOk beginOk dueOk followingOk
  -- The bound on the two clocks gives it in real time, from the call's tick.
  have receiverClock₀ : (x.cfg k).clock w = some tk :=
    ((x.step_at k).clock_eq (by rw [acts]; intro _; simp) (by rw [acts]; simp)).symm.trans
      receiverClock
  have late : max (x.stamp (n + 1)) 0 + (ΔR + Δ) ≤ x.stamp (k + 1) := by
    have converted := deadline_le_of_clocks x hclock hacts (GST := 0) (Δ := ΔR + Δ) atStart
      callTick receiverClock₀ (by simp only [Nat.max_zero]; omega)
    push_cast at converted
    exact converted
  have nBound : begin.toNat ≤ last := by omega
  -- The receiver has justified the caller's finalized epoch.
  have le := finalized_epoch_le_justified_of_late_direct x pos delivery hclock hacts relays slots
    positive window admitted anchored sound anchorSlot roots agree crossFinal callerKnown late
    acts restarts receiverKnown receiverClock byLast ready
  -- The receiver reads that finality below its justified root, which its head descends from.
  have read := crossFinal u w n (k + 1) lu lw begin.toNat tk callerKnown atStart nBound
    receiverKnown receiverClock byLast le
  obtain ⟨-, finalBlock, -, finalFound, -, below⟩ := Store.isAncestor_of_getCheckpointBlock read
  have headDescends := Store.isAncestor_getHead headOk
  obtain ⟨justifiedBlock, justifiedFound⟩ := Store.held_of_isAncestor headDescends
  exact Store.isAncestor_trans justifiedFound finalFound headDescends below

open Framework.RealStsMulticastMultisetLog in
/-- From the next slot, up-to-date honest heads descend from an honest caller's finalized root.

Otherwise two honest stores collide, or cross-store direct-safety evidence holds.

That evidence counts drift from the anchor, so enough churn since then makes it hold.

The call is a tick at a slot start, and the receiver is read right after a tick of its own. -/
theorem finalized_ancestor_of_heads_or_evidence_direct
    {Δ ΔW ΔR last : ℕ} {horizon : Epoch} {g : ForkedBeaconState preset}
    -- The anchor state is reached by a run from genesis.
    (pre : Run config checks g ⟨fork, anchorState⟩) (genesis : Genesis config checks g)
    (parameters : DirectSafety.Parameters preset) (pos : 0 < Δ)
    (delivery : Delivery x 0 Δ ΔW) (hclock : ClockAtTime x.toObservedRun)
    (hacts : ActsWithinSkew 0 x.toObservedRun) (relays : RelaysWithin IsBlockOrEnvelope ΔR x)
    (admitted : BlocksAdmitted x 0 (ΔR + Δ) last)
    (fits : DelayFits fork config genesisTimeMs (ΔR + Δ))
    -- The anchor's block and state share a slot that starts an epoch.
    (anchored : getForkchoiceStore config anchorState anchorBlock = .ok anchor)
    (anchorSlot : anchorBlock.slot = anchorState.slot)
    (boundary : isStartSlotAtEpoch preset anchorBlock.slot = .ok true)
    (slots : 0 < config.SLOT_DURATION_MS)
    -- Through `last`, honest stores read epochs within the horizon and hold nonzero state roots.
    --
    -- They lack the anchor's parent, hold states before the next fork and meet both stake floors.
    (bounded : HonestStoreEpochsBounded x horizon last)
    (roots : HeldBlockStateRootsNonzero x last) (absent : AnchorParentAbsent x last)
    (early : HeldStatesBeforeUpgrade x last)
    (enough : HeldRunStakeFloor x pre horizon last)
    (terminal : HeldTerminalStakeFloor x horizon last)
    {w : ValidatorIndex} {n k : ℕ} {s next : Slot} {begin following : UInt64}
    -- The call is a tick of the caller, whose clock reads the computed start of slot `s`.
    (beginOk : computeTimeAtSlotMs config genesisTimeMs s = .ok begin)
    (callTick : x.lbl n = .tick u) {lu : Local _ _ _} (callerKnown : (x.cfg n).nodes u = some lu)
    (atStart : (x.cfg n).clock u = some begin.toNat) (nextOk : addChecked s 1 = .ok next)
    -- The receiver is read right after a tick, after its restarts by the catch-up bound.
    (followingOk : computeTimeAtSlotMs config genesisTimeMs next = .ok following)
    (acts : x.lbl k = .tick w) (restarts : RestartsBefore x 0 ΔW k w) {lw : Local _ _ _}
    (receiverKnown : (x.cfg (k + 1)).nodes w = some lw) {tk : ℕ}
    (receiverClock : (x.cfg (k + 1)).clock w = some tk)
    (afterNext : following.toNat ≤ tk) (byLast : tk ≤ last)
    (ready : UpToDate config checks sources tk lw.st.view lw.st.state)
    {head : ForkChoiceNode} (headOk : lw.st.state.getHead config = .ok head) :
    lw.st.state.isAncestor head ⟨lu.st.state.finalizedCheckpoint.root, .pending⟩ = .ok true ∨
      HonestCollision x last ∨ CrossStoreDirectSafetyEvidence x pre last := by
  have sound := (DirectSafety.run_justified_separated pre genesis).1
  have positive : 0 < preset.SLOTS_PER_EPOCH.toNat := by have := parameters.slots; omega
  have window : 2 * preset.SLOTS_PER_EPOCH.toNat ≤ preset.SLOTS_PER_HISTORICAL_ROOT.toNat := by
    have := parameters.roots
    omega
  -- Honest stores agree on blocks and read finality across stores, unless evidence holds.
  rcases blocksAgree_or_collision_direct x last with agree | collision
  swap
  · exact .inr (.inl collision)
  rcases crossStoreFinality_or_evidence_direct x anchored anchorSlot boundary slots bounded roots
      absent parameters genesis pre early enough terminal with crossFinal | direct
  swap
  · exact .inr (.inr direct)
  exact .inl (finalized_ancestor_of_heads_direct pos delivery hclock hacts relays slots positive
    window admitted fits anchored sound anchorSlot roots agree
    (fun a b i j la lb ta tb ka ca ta' kb cb tb' =>
      crossFinal a b i j la lb ta tb ka ca ta' kb cb tb' _ (.inl rfl))
    beginOk callTick callerKnown atStart nextOk followingOk acts restarts receiverKnown
    receiverClock afterNext byLast ready headOk)

/-! ## The observed epoch of a call at later honest receivers -/

open Framework.RealStsMulticastMultisetLog in
/-- An up-to-date honest receiver's justified epoch is at least a call's observed epoch.

Each call is a tick of the caller, and the receiver's clock reads from the call to the limit.

In the caller's store at the call, the observed root reads the receiver's older finalized one. -/
theorem observed_epoch_le_justified_direct
    (ctx : CallsCtx x u events firstSlot limit) {Δ ΔW ΔR : ℕ} (pos : 0 < Δ)
    (delivery : Delivery x 0 Δ ΔW) (hclock : ClockAtTime x.toObservedRun)
    (hacts : ActsWithinSkew 0 x.toObservedRun) (relays : RelaysWithin IsBlockOrEnvelope ΔR x)
    (admitted : BlocksAdmitted x 0 (ΔR + Δ) limit)
    (fits : DelayFits fork config genesisTimeMs (ΔR + Δ))
    -- Honest stores agree on their blocks by the limit.
    (agree : ∀ a b i j la lb ta tb, (x.cfg i).nodes a = some la → (x.cfg i).clock a = some ta →
      ta ≤ limit → (x.cfg j).nodes b = some lb → (x.cfg j).clock b = some tb → tb ≤ limit →
      ∀ (r : Root) (left right : BeaconBlock preset fork),
      la.st.state.blocks[r]? = some left → lb.st.state.blocks[r]? = some right → left = right)
    -- Each call of the list is a tick of the caller.
    (callTicks : ∀ (j : ℕ) m, events[j]? = some m → x.lbl m = .tick u)
    {i n : ℕ} {fcr after : FastConfirmationStore}
    (calls : CallAt x u optimistic events (getFastConfirmationStore anchor) i n fcr after)
    {lu : Local _ _ _} (callerKnown : (x.cfg n).nodes u = some lu) {tu : ℕ}
    (callerClock : (x.cfg n).clock u = some tu)
    -- The receiver is read right after a tick, after its restarts by the catch-up bound.
    {w : ValidatorIndex} {k : ℕ} (acts : x.lbl k = .tick w)
    (restarts : RestartsBefore x 0 ΔW k w) {lw : Local _ _ _}
    (receiverKnown : (x.cfg (k + 1)).nodes w = some lw) {tk : ℕ}
    (receiverClock : (x.cfg (k + 1)).clock w = some tk)
    (afterCall : tu ≤ tk) (bounded : tk ≤ limit)
    (upToDate : UpToDate config checks sources tk lw.st.view lw.st.state)
    -- In the caller's store, the observed root reads the receiver's older finalized checkpoint.
    --
    -- At an epoch's first call, the observed root is the caller's justified root.
    (reads : lw.st.state.finalizedCheckpoint.epoch <
        after.currentEpochObservedJustifiedCheckpoint.epoch →
      lu.st.state.getCheckpointBlock after.currentEpochObservedJustifiedCheckpoint.root
        lw.st.state.finalizedCheckpoint.epoch = .ok lw.st.state.finalizedCheckpoint.root) :
    after.currentEpochObservedJustifiedCheckpoint.epoch ≤
      lw.st.state.justifiedCheckpoint.epoch := by
  have forwardW := (forwardReachable_direct x
    (fun _ => Store.ForwardReachable.anchor ctx.anchored) (k + 1) w lw receiverKnown).1
  have reachedW := forwardW.reachable
  rcases call_observed_origin_direct ctx calls with anchorCase | ⟨j, m, fcr', after', earlier,
      current, lm, ln, call', -, knownM, knownN, earlierOk, currentOk, slotLt, epochLt, same⟩
  · -- The anchor's finalized checkpoint is at the anchor epoch, which every store has reached.
    obtain ⟨anchorRoot, -, -, -, -, finalizedEq, -, -⟩ := getForkchoiceStore_anchor ctx.anchored
    rw [anchorCase, finalizedEq]
    exact UInt64.le_trans reachedW.anchor_le_finalized (reachedW.finalized_le_justified ctx.sound)
  obtain rfl : ln = lu := Option.some.inj (knownN.symm.trans callerKnown)
  -- The earlier call's start is more than a delay before this call's start.
  obtain ⟨slotM, beginM, slotMOk, -, beginMOk, clockM⟩ := ctx.atSlots j m lm call'.2.1 knownM
  obtain ⟨slotN, beginN, slotNOk, -, beginNOk, clockN⟩ := ctx.atSlots i n ln calls.2.1 knownN
  obtain rfl : slotM = earlier := Except.ok.inj (slotMOk.symm.trans earlierOk)
  obtain rfl : slotN = current := Except.ok.inj (slotNOk.symm.trans currentOk)
  obtain rfl : beginN.toNat = tu := Option.some.inj (clockN.symm.trans callerClock)
  have gap := fits.start_add_lt_of_lt ctx.slots slotLt beginMOk beginNOk
  have mBound : beginM.toNat ≤ limit := by omega
  -- The earlier call is a tick, so the bound on the two clocks gives it in real time.
  have receiverClock₀ : (x.cfg k).clock w = some tk :=
    ((x.step_at k).clock_eq (by rw [acts]; intro _; simp) (by rw [acts]; simp)).symm.trans
      receiverClock
  have late : max (x.stamp (m + 1)) 0 + (ΔR + Δ) ≤ x.stamp (k + 1) := by
    have converted := deadline_le_of_clocks x hclock hacts (GST := 0) (Δ := ΔR + Δ) clockM
      (callTicks j m call'.2.1) receiverClock₀ (by simp only [Nat.max_zero]; omega)
    push_cast at converted
    exact converted
  -- The receiver's epoch is at least the call's, so after the earlier call's.
  obtain ⟨currentW, currentWOk⟩ := forwardW.exists_getCurrentSlot ctx.slots
  have slotLe := currentSlot_le_of_time_le_direct x knownN receiverKnown clockN receiverClock
    afterCall upToDate currentOk currentWOk
  have epochLe : computeEpochAtSlot preset slotN ≤ computeEpochAtSlot preset currentW :=
    UInt64.le_iff_toNat_le.mpr (epoch_le_of_slot_le _ _ (UInt64.le_iff_toNat_le.mp slotLe))
  rw [same] at reads ⊢
  refine unrealized_epoch_le_justified_of_late_direct x pos delivery hclock hacts relays ctx.slots
    ctx.positive ctx.window admitted ctx.anchored ctx.sound ctx.anchorSlot ctx.roots agree knownM
    late acts restarts receiverKnown receiverClock bounded upToDate earlierOk currentWOk
    (UInt64.lt_of_lt_of_le epochLt epochLe) ?_
  -- The earlier call's store holds the pending root, so it reads the same as the call's store.
  intro older
  have read := reads older
  have reachedM := (ctx.forward_direct m knownM).reachable
  have nBound : beginN.toNat ≤ limit := afterCall.trans bounded
  have notZero := anchorState_hash_nonzero_direct ctx.anchored ctx.roots knownM clockM mBound
  obtain ⟨boundary, finalBlock, boundaryOk, finalFound, finalLe, -⟩ :=
    Store.isAncestor_of_getCheckpointBlock read
  have aboveAnchor : anchorBlock.slot ≤ boundary :=
    UInt64.le_trans ((ctx.forward_direct n knownN).reachable.anchorSlot_le
      (UInt64.le_of_eq ctx.anchorSlot) finalFound) finalLe
  have known : ∃ block, lm.st.state.blocks[lm.st.state.unrealizedJustifiedCheckpoint.root]? =
      some block := by
    rcases reachedM.checkpoints_known ctx.sound (UInt64.le_of_eq ctx.anchorSlot) ctx.positive
        ctx.window (checkpoint := lm.st.state.unrealizedJustifiedCheckpoint) (by simp) with
      ⟨-, -, held⟩ | ⟨-, held⟩ | zero
    · exact Option.isSome_iff_exists.mp (by rwa [← Std.TreeMap.contains_eq_isSome_getElem?])
    · exact Option.isSome_iff_exists.mp (by rwa [← Std.TreeMap.contains_eq_isSome_getElem?])
    · exact absurd zero notZero
  exact Store.getCheckpointBlock_of_same_blocks reachedM
    (fun r left right one two => agree u u n m ln lm _ _ knownN clockN nBound knownM clockM
      mBound r left right one two) boundaryOk aboveAnchor known read

open Framework.RealStsMulticastMultisetLog in
/-- An up-to-date honest receiver's justified epoch is at least a call's observed epoch.

It assumes that honest justified and unrealized justified roots read honest finality.

That finality is of their epoch or an earlier one.

Each call is a tick of the caller, and the receiver's clock reads from the call to the limit. -/
theorem observed_epoch_le_justified_of_finality_direct
    (ctx : CallsCtx x u events firstSlot limit) {Δ ΔW ΔR : ℕ} (pos : 0 < Δ)
    (delivery : Delivery x 0 Δ ΔW) (hclock : ClockAtTime x.toObservedRun)
    (hacts : ActsWithinSkew 0 x.toObservedRun) (relays : RelaysWithin IsBlockOrEnvelope ΔR x)
    (admitted : BlocksAdmitted x 0 (ΔR + Δ) limit)
    (fits : DelayFits fork config genesisTimeMs (ΔR + Δ))
    (agree : ∀ a b i j la lb ta tb, (x.cfg i).nodes a = some la → (x.cfg i).clock a = some ta →
      ta ≤ limit → (x.cfg j).nodes b = some lb → (x.cfg j).clock b = some tb → tb ≤ limit →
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
    -- Each call of the list is a tick of the caller.
    (callTicks : ∀ (j : ℕ) m, events[j]? = some m → x.lbl m = .tick u)
    {i n : ℕ} {fcr after : FastConfirmationStore}
    (calls : CallAt x u optimistic events (getFastConfirmationStore anchor) i n fcr after)
    {lu : Local _ _ _} (callerKnown : (x.cfg n).nodes u = some lu) {tu : ℕ}
    (callerClock : (x.cfg n).clock u = some tu)
    -- The receiver is read right after a tick, after its restarts by the catch-up bound.
    {w : ValidatorIndex} {k : ℕ} (acts : x.lbl k = .tick w)
    (restarts : RestartsBefore x 0 ΔW k w) {lw : Local _ _ _}
    (receiverKnown : (x.cfg (k + 1)).nodes w = some lw) {tk : ℕ}
    (receiverClock : (x.cfg (k + 1)).clock w = some tk)
    (afterCall : tu ≤ tk) (bounded : tk ≤ limit)
    (upToDate : UpToDate config checks sources tk lw.st.view lw.st.state) :
    after.currentEpochObservedJustifiedCheckpoint.epoch ≤
      lw.st.state.justifiedCheckpoint.epoch := by
  refine observed_epoch_le_justified_direct ctx pos delivery hclock hacts relays admitted fits
    agree callTicks calls callerKnown callerClock acts restarts receiverKnown receiverClock
    afterCall bounded upToDate fun older => ?_
  have reachedW := (forwardReachable_direct x
    (fun _ => Store.ForwardReachable.anchor ctx.anchored) (k + 1) w lw receiverKnown).1.reachable
  rcases call_observed_origin_direct ctx calls with anchorCase | ⟨j, m, fcr', after', -, -, lm, ln,
      call', lt, knownM, knownN, -, -, -, -, same⟩
  · -- The anchor's finalized epoch is at most every honest finalized epoch.
    obtain ⟨anchorRoot, -, -, -, -, finalizedEq, -, -⟩ := getForkchoiceStore_anchor ctx.anchored
    rw [anchorCase, finalizedEq] at older
    exact absurd reachedW.anchor_le_finalized (UInt64.not_le.mpr older)
  obtain rfl : ln = lu := Option.some.inj (knownN.symm.trans callerKnown)
  -- Otherwise the earlier call's unrealized justified root reads the finalized checkpoint.
  have nBound : tu ≤ limit := afterCall.trans bounded
  obtain ⟨before, tm, tn, clockM, clockN, timeLt⟩ :=
    call_order_direct ctx call'.2.1 calls.2.1 lt knownM knownN
  obtain rfl : tn = tu := Option.some.inj (clockN.symm.trans callerClock)
  have mBound : tm ≤ limit := Nat.le_of_lt (timeLt.trans_le nBound)
  rw [same] at older ⊢
  have read := finality w u (k + 1) m lw lm tk tm receiverKnown receiverClock bounded knownM
    clockM mBound _ (.inr rfl) (UInt64.le_of_lt older)
  -- The call's store holds the earlier store's blocks, so it reads the same.
  have notZero := anchorState_hash_nonzero_direct ctx.anchored ctx.roots knownM clockM mBound
  obtain ⟨boundary, finalBlock, boundaryOk, finalFound, finalLe, -⟩ :=
    Store.isAncestor_of_getCheckpointBlock read
  have aboveAnchor : anchorBlock.slot ≤ boundary :=
    UInt64.le_trans ((ctx.forward_direct m knownM).reachable.anchorSlot_le
      (UInt64.le_of_eq ctx.anchorSlot) finalFound) finalLe
  obtain ⟨block, held⟩ : ∃ block, lm.st.state.blocks[
      lm.st.state.unrealizedJustifiedCheckpoint.root]? = some block := by
    rcases (ctx.forward_direct m knownM).reachable.checkpoints_known ctx.sound
        (UInt64.le_of_eq ctx.anchorSlot) ctx.positive ctx.window
        (checkpoint := lm.st.state.unrealizedJustifiedCheckpoint) (by simp) with
      ⟨-, -, held⟩ | ⟨-, held⟩ | zero
    · exact Option.isSome_iff_exists.mp (by rwa [← Std.TreeMap.contains_eq_isSome_getElem?])
    · exact Option.isSome_iff_exists.mp (by rwa [← Std.TreeMap.contains_eq_isSome_getElem?])
    · exact absurd zero notZero
  exact Store.getCheckpointBlock_of_same_blocks (ctx.forward_direct n knownN).reachable
    (fun r left right one two => agree u u m n lm ln tm _ knownM clockM mBound knownN clockN
      nBound r left right one two) boundaryOk aboveAnchor
    ⟨block, blocks_of_le_direct x before.le knownM knownN held⟩ read

/-! ## The observed start of a call -/

open Framework.RealStsMulticastMultisetLog in
/-- At an epoch's first slot, a call after the first one starts from the earlier call's view.

The earlier call's clock reads a delay before this call's, and each call is a tick of the caller.

Each receiver is read right after a tick of its own, from the call's reading to the limit. -/
private theorem observedStart_direct {Δ ΔW ΔR : ℕ} {horizon : Epoch}
    {g : ForkedBeaconState preset} (pre : Run config checks g ⟨fork, anchorState⟩)
    (ctx : CallsCtx x u events firstSlot limit) (pos : 0 < Δ) (delivery : Delivery x 0 Δ ΔW)
    (hclock : ClockAtTime x.toObservedRun) (hacts : ActsWithinSkew 0 x.toObservedRun)
    (relays : RelaysWithin IsBlockOrEnvelope ΔR x)
    (admitted : BlocksAdmitted x 0 (ΔR + Δ) limit)
    (fits : DelayFits fork config genesisTimeMs (ΔR + Δ))
    (bounded : HonestStoreEpochsBounded x horizon limit)
    (agreement : SelectedCheckpointsAgree x horizon limit ∨
      CrossStoreJustifiedEvidence x pre limit)
    (finality : (∀ a b i j la lb ta tb, (x.cfg i).nodes a = some la →
      (x.cfg i).clock a = some ta → ta ≤ limit → (x.cfg j).nodes b = some lb →
      (x.cfg j).clock b = some tb → tb ≤ limit →
      ∀ second : Checkpoint, (second = lb.st.state.justifiedCheckpoint ∨
        second = lb.st.state.unrealizedJustifiedCheckpoint) →
      la.st.state.finalizedCheckpoint.epoch ≤ second.epoch →
      lb.st.state.getCheckpointBlock second.root la.st.state.finalizedCheckpoint.epoch =
        .ok la.st.state.finalizedCheckpoint.root) ∨
      CrossStoreDirectSafetyEvidence x pre limit)
    -- Each call of the list is a tick of the caller.
    (callTicks : ∀ (j : ℕ) m, events[j]? = some m → x.lbl m = .tick u)
    {j n : ℕ} {fcr after : FastConfirmationStore}
    (calls : CallAt x u optimistic events (getFastConfirmationStore anchor) (j + 1) n fcr after)
    {ln : Local _ _ _} (callerKnown : (x.cfg n).nodes u = some ln) {tn : ℕ}
    (callerClock : (x.cfg n).clock u = some tn) (callBound : tn ≤ limit)
    {head base : Root} {slot : Slot}
    (slotOk : ln.st.state.getCurrentSlot config = .ok slot)
    -- The call replaces its base by the observed checkpoint, so its slot starts an epoch.
    (replaces : ln.st.state.ReplacesBase config after head base slot) :
    ∃ m lm tm, m ∈ events ∧ (x.cfg m).nodes u = some lm ∧ (x.cfg m).clock u = some tm ∧
      tm + (ΔR + Δ) < tn ∧
      -- The observed checkpoint is the caller's unrealized justified checkpoint at the call before.
      after.currentEpochObservedJustifiedCheckpoint = lm.st.state.unrealizedJustifiedCheckpoint ∧
      -- That checkpoint is of the epoch before the call's, and within the horizon.
      lm.st.state.unrealizedJustifiedCheckpoint.epoch.toNat + 1 =
        (computeEpochAtSlot preset slot).toNat ∧
      lm.st.state.unrealizedJustifiedCheckpoint.epoch ≤ horizon ∧
      -- Unless two honest stores collide or cross-store evidence holds, the call has justified it.
      ((ln.st.state.justifiedCheckpoint = lm.st.state.unrealizedJustifiedCheckpoint ∧
        -- Each later up-to-date honest receiver to the limit has then justified its epoch.
        ∀ w k lw tk, x.lbl k = .tick w → RestartsBefore x 0 ΔW k w →
          (x.cfg (k + 1)).nodes w = some lw → (x.cfg (k + 1)).clock w = some tk → tn ≤ tk →
          tk ≤ limit → UpToDate config checks sources tk lw.st.view lw.st.state →
          lm.st.state.unrealizedJustifiedCheckpoint.epoch ≤
            lw.st.state.justifiedCheckpoint.epoch) ∨
        HonestCollision x limit ∨ CrossStoreJustifiedEvidence x pre limit ∨
        CrossStoreDirectSafetyEvidence x pre limit) := by
  have aligned : anchorBlock.slot ≤ anchorState.slot := UInt64.le_of_eq ctx.anchorSlot
  obtain ⟨m, fcrM, previous, before, lm, ln', -, -, slotN', knownM, knownN, -, -, -, slotNOk', -,
    observed⟩ := call_succ_direct ctx calls
  obtain rfl : ln = ln' := Option.some.inj (callerKnown.symm.trans knownN)
  have order : m ≤ n := Nat.le_of_lt before
  have mMem : m ∈ events := List.mem_of_getElem? previous.2.1
  obtain ⟨slotM, beginM, slotMOk, indexM, beginMOk, atM⟩ := ctx.atSlots j m lm previous.2.1 knownM
  obtain ⟨slotN, beginN, slotNOk, indexN, beginNOk, atN⟩ :=
    ctx.atSlots (j + 1) n ln calls.2.1 knownN
  obtain rfl : beginN.toNat = tn := Option.some.inj (atN.symm.trans callerClock)
  have slotEq : slotN = slot := Except.ok.inj (slotNOk.symm.trans slotOk)
  subst slotEq
  have slotEq' : slotN = slotN' := Except.ok.inj (slotNOk.symm.trans slotNOk')
  subst slotEq'
  -- Consecutive calls are a delay apart, on the caller's clock.
  have sumN : slotN.toNat = slotM.toNat + 1 := by omega
  have nextOk : addChecked slotM 1 = .ok slotN := addChecked_ok_iff.mpr
    ⟨by have := slotN.toNat_lt; simpa only [UInt64.toNat_one, ← sumN] using this,
      by simpa using sumN⟩
  obtain ⟨due, dueOk⟩ := fits.1
  have fitsStep := fits.2 slotM slotN beginM due beginN nextOk beginMOk dueOk beginNOk
  have late : beginM.toNat + (ΔR + Δ) < beginN.toNat := by omega
  have mBound : beginM.toNat ≤ limit := by omega
  -- The call's slot starts its epoch, so the previous call is in the epoch before.
  have modN : slotN.toNat % preset.SLOTS_PER_EPOCH.toNat = 0 := by
    have boundary := replaces.1
    rw [isStartSlotAtEpoch_eq, Except.ok.injEq, decide_eq_true_eq] at boundary
    exact boundary
  have epochStep : (computeEpochAtSlot preset slotM).toNat + 1 =
      (computeEpochAtSlot preset slotN).toNat := by
    simp only [computeEpochAtSlot, UInt64.toNat_div]
    rw [sumN]
    exact (Nat.succ_div_of_dvd (by rw [← sumN]; exact Nat.dvd_of_mod_eq_zero modN)).symm
  have epochMOk : lm.st.state.getCurrentStoreEpoch config =
      .ok (computeEpochAtSlot preset slotM) := by
    simp [Store.getCurrentStoreEpoch, slotMOk, bind, Except.bind, pure, Except.pure]
  have epochNOk : ln.st.state.getCurrentStoreEpoch config =
      .ok (computeEpochAtSlot preset slotN) := by
    simp [Store.getCurrentStoreEpoch, slotNOk, bind, Except.bind, pure, Except.pure]
  -- This call observes the previous call's unrealized justified checkpoint.
  have observedEq : after.currentEpochObservedJustifiedCheckpoint =
      lm.st.state.unrealizedJustifiedCheckpoint := by
    rcases observed with ⟨-, eq⟩ | ⟨notStart, -⟩
    · exact eq
    · rw [replaces.1] at notStart
      cases notStart
  have forwardM := ctx.forward_direct m knownM
  have forwardN := ctx.forward_direct n knownN
  have reachedM := forwardM.reachable
  have reachedN := forwardN.reachable
  have notZero := anchorState_hash_nonzero_direct ctx.anchored ctx.roots knownM atM mBound
  -- The observed checkpoint is of the epoch before the call's.
  obtain ⟨observedBlock, epochN, foundN, epochNOk', ageOk⟩ := replaces.2.1
  cases Except.ok.inj (epochNOk'.symm.trans epochNOk)
  rw [observedEq] at foundN
  have age := (addChecked_ok_iff.mp ageOk).2
  simp only [UInt64.toNat_one] at age
  have observedLe : (computeEpochAtSlot preset observedBlock.slot).toNat ≤
      lm.st.state.unrealizedJustifiedCheckpoint.epoch.toNat := by
    rcases reachedM.checkpoints_known ctx.sound aligned ctx.positive ctx.window
        (checkpoint := lm.st.state.unrealizedJustifiedCheckpoint) (by simp) with
      ⟨epochEq, hashed, -⟩ | ⟨later, -⟩ | zero
    · obtain ⟨anchorRoot, anchorHashed, held⟩ := reachedN.anchor_known
      have rootEq := Except.ok.inj (hashed.symm.trans anchorHashed)
      have blockEq : observedBlock = anchorBlock := by
        have found := Store.block_ok_iff.mp foundN
        rw [rootEq, held, Option.some.injEq] at found
        exact found.symm
      rw [blockEq, epochEq, ctx.anchorSlot]
      exact Nat.le_refl _
    · have fromRead {root : Root}
          (read : lm.st.state.getCheckpointBlock root
            lm.st.state.unrealizedJustifiedCheckpoint.epoch =
              .ok lm.st.state.unrealizedJustifiedCheckpoint.root) :
          (computeEpochAtSlot preset observedBlock.slot).toNat ≤
            lm.st.state.unrealizedJustifiedCheckpoint.epoch.toNat := by
        obtain ⟨block, held, le, -⟩ := Store.getCheckpointBlock_self ctx.positive read
        obtain rfl : block = observedBlock := Option.some.inj
          ((blocks_of_le_direct x order knownM knownN held).symm.trans
            (Store.block_ok_iff.mp foundN))
        exact le
      rcases reachedM.justified_origins _ (.inr rfl) with
        ⟨_, _, same⟩ | ⟨root, state, stored, same⟩ | ⟨root, state, pulled, stored, run, same⟩
      · rw [same] at later
        exact (UInt64.lt_irrefl _ later).elim
      · exact fromRead ((reachedM.getCheckpointBlock_of_blockState ctx.sound aligned
          ctx.positive ctx.window stored (.inl (by simp [same])) later).resolve_right notZero).1
      · exact fromRead ((reachedM.getCheckpointBlock_of_blockState ctx.sound aligned
          ctx.positive ctx.window stored (.inr ⟨pulled, run, by simp [same]⟩) later).resolve_right
            notZero).1
    · exact (notZero zero).elim
  have upper := UInt64.le_iff_toNat_le.mp
    (forwardM.justified_epoch_le_current ctx.sound ctx.slots aligned epochMOk).2
  have epochEq : lm.st.state.unrealizedJustifiedCheckpoint.epoch.toNat + 1 =
      (computeEpochAtSlot preset slotN).toNat := by omega
  have uHorizon : lm.st.state.unrealizedJustifiedCheckpoint.epoch ≤ horizon :=
    UInt64.le_trans (UInt64.le_iff_toNat_le.mpr upper)
      (bounded u m lm _ knownM atM mBound _ epochMOk)
  refine ⟨m, lm, beginM.toNat, mMem, knownM, atM, late, observedEq, epochEq, uHorizon, ?_⟩
  -- The caller's justified checkpoint and the receivers, unless some evidence holds.
  rcases agreement with selected | evidence
  swap
  · exact .inr (.inr (.inl evidence))
  rcases finality with crossFinal | evidence
  swap
  · exact .inr (.inr (.inr evidence))
  rcases blocksAgree_or_collision_direct x limit with agree | collision
  swap
  · exact .inr (.inl collision)
  left
  -- The call's justified checkpoint is of the observed epoch, so it is the observed checkpoint.
  have firstLe : (computeEpochAtSlot preset firstSlot).toNat ≤
      (computeEpochAtSlot preset slotN).toNat :=
    epoch_le_of_slot_le _ _ (by omega)
  have anchorLt := UInt64.lt_iff_toNat_lt.mp ctx.anchorEpochBefore
  have justifiedUpper : ln.st.state.justifiedCheckpoint.epoch.toNat + 1 ≤
      (computeEpochAtSlot preset slotN).toNat := by
    rcases forwardN.justified_before_current ctx.sound ctx.positive ctx.slots ctx.anchorSlot
        slotNOk (by omega) with eq | lt
    · rw [eq]
      omega
    · exact UInt64.lt_iff_toNat_lt.mp lt
  have heldAtN {root : Root} {state : BeaconState preset fork}
      (stored : lm.st.state.blockStates[root]? = some state) :
      ∃ block, lm.st.state.blocks[root]? = some block ∧
        ln.st.state.blocks[root]? = some block ∧
        ln.st.state.blockStates[root]? = some state := by
    obtain ⟨block, known⟩ := reachedM.known_of_blockState stored
    have heldN := blocks_of_le_direct x order knownM knownN known
    obtain ⟨post, storedN, -, -⟩ := reachedN.blockStatesFromParents heldN
    have same := blockStates_eq_direct x ctx.anchored rfl rfl knownM knownN
      (agree u u m n lm ln _ _ knownM atM mBound knownN callerClock callBound) stored storedN
    subst post
    exact ⟨block, known, heldN, storedN⟩
  have justifiedLower : lm.st.state.unrealizedJustifiedCheckpoint.epoch ≤
      ln.st.state.justifiedCheckpoint.epoch := by
    rcases reachedM.justified_origins _ (.inr rfl) with
      ⟨_, _, same⟩ | ⟨root, state, stored, same⟩ | ⟨root, state, pulled, stored, run, same⟩
    · rw [same]
      exact UInt64.le_trans reachedN.anchor_le_finalized (reachedN.finalized_le_justified ctx.sound)
    · obtain ⟨-, -, -, storedN⟩ := heldAtN stored
      rw [same]
      exact reachedN.justified_le_of_blockState ctx.sound storedN
    · obtain ⟨block, known, heldN, storedN⟩ := heldAtN stored
      have blockLe := forwardM.block_epoch_le_current ctx.slots aligned slotMOk known
      rw [same]
      exact forwardN.justified_le_of_pulledUp ctx.sound ctx.positive ctx.slots slotNOk heldN
        storedN run (UInt64.lt_iff_toNat_lt.mpr (by omega))
  have epochsEq : ln.st.state.justifiedCheckpoint.epoch =
      lm.st.state.unrealizedJustifiedCheckpoint.epoch := by
    apply UInt64.toNat_inj.mp
    have := UInt64.le_iff_toNat_le.mp justifiedLower
    omega
  have realized := selected u u n m ln lm _ _ knownN callerClock callBound knownM atM mBound _ _
    (.inl rfl) (.inr rfl) epochsEq (epochsEq ▸ uHorizon)
  refine ⟨realized, ?_⟩
  -- Each receiver from the call on has justified the observed epoch.
  intro w k lw tk acts restarts receiverKnown receiverClock afterCall kBound current
  rw [← observedEq]
  refine observed_epoch_le_justified_direct ctx pos delivery hclock hacts relays admitted fits
    agree callTicks calls knownN callerClock acts restarts receiverKnown receiverClock afterCall
    kBound current ?_
  -- The call's justified checkpoint is the observed one, which reads each receiver's finality.
  intro below
  have crossRead := crossFinal w u (k + 1) n lw ln tk _ receiverKnown receiverClock kBound
    knownN callerClock callBound _ (.inl rfl)
    (by rw [realized, ← observedEq]; exact UInt64.le_of_lt below)
  rwa [realized, ← observedEq] at crossRead

end EthLib.Consensus.Models.Network.Direct
