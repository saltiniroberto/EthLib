module

public import EthLib.Consensus.Proofs.ForkChoice.RstsDirectCallRuns
public import EthLib.Consensus.Proofs.ForkChoice.RstsDirectHistoricalReads
public import EthLib.Consensus.Proofs.ForkChoice.RstsDirectHistorical
public import EthLib.Consensus.Proofs.ForkChoice.RstsDirectViews
public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.ConfirmedRoot
public import EthLib.Consensus.Proofs.ForkChoice.RstsDirectClock
public import EthLib.Consensus.Proofs.ForkChoice.RstsDirectPins
public import EthLib.Consensus.Proofs.ForkChoice.RstsDirectWindows
import all EthLib.Consensus.Proofs.ForkChoice.RstsDirectHistoricalReads
import all EthLib.Consensus.Proofs.ForkChoice.RstsDirectConfirmed
import all EthLib.Consensus.Proofs.ForkChoice.RstsDirectMiddle
import all EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.ConfirmedCallStep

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

/-! ## The observed root on later honest heads -/

open Framework.RealStsMulticastMultisetLog in
/-- The anchor's time is before the caller's clock at each call of the list.

The caller's store keeps the anchor's genesis time, and its current slot is after the anchor's. -/
private theorem anchor_time_lt_call_direct (ctx : CallsCtx x u events firstSlot limit) {i n : ℕ}
    (found : events[i]? = some n) {l : Local _ _ _} (known : (x.cfg n).nodes u = some l) {t : ℕ}
    (clock : (x.cfg n).clock u = some t) : anchor.timeMs.toNat < t := by
  obtain ⟨slot, -, slotOk, index, -, -⟩ := ctx.atSlots i n l found known
  obtain ⟨t', clock', genesisEq, -, timeLe⟩ := clock_bounds_direct x u n known
  obtain rfl : t' = t := Option.some.inj (clock'.symm.trans clock)
  have genesisEq' : l.st.state.genesisTimeMs = anchor.genesisTimeMs := genesisEq
  have timeLe' : l.st.state.timeMs.toNat ≤ max anchor.timeMs.toNat t' := timeLe
  -- The anchor's slot is in an epoch before the first call's, so before the call's slot.
  have before : anchorState.slot < slot := by
    have epochLt := UInt64.lt_iff_toNat_lt.mp ctx.anchorEpochBefore
    simp only [getCurrentEpoch, computeEpochAtSlot, UInt64.toNat_div] at epochLt
    have slotLt := Nat.lt_of_div_lt_div epochLt
    exact UInt64.lt_iff_toNat_lt.mpr (by omega)
  -- The next slot after the anchor's starts by the store's time, a slot after the anchor's time.
  obtain ⟨nextOk, following, followingOk, followingLe⟩ :=
    Store.nextSlotStart_le_clock genesisEq' slotOk before
  have nextNat := (addChecked_ok_iff.mp nextOk).2
  simp only [UInt64.toNat_one] at nextNat
  obtain ⟨-, anchorTimeOk⟩ := getForkchoiceStore_timeMs ctx.anchored
  obtain ⟨start, startOk, startNat, -⟩ := exists_timeAtSlotMs_of_le (UInt64.le_refl _) anchorTimeOk
  obtain rfl : start = anchor.timeMs := Except.ok.inj (startOk.symm.trans anchorTimeOk)
  obtain ⟨next, nextTimeOk, nextTimeNat, -⟩ :=
    exists_timeAtSlotMs_of_le (UInt64.le_refl _) followingOk
  obtain rfl : next = following := Except.ok.inj (nextTimeOk.symm.trans followingOk)
  have duration := UInt64.lt_iff_toNat_lt.mp ctx.slots
  simp only [UInt64.toNat_zero] at duration
  rw [nextNat, Nat.succ_mul] at nextTimeNat
  rcases le_max_iff.mp (followingLe.trans timeLe') with early | late
  · omega
  · omega

open Framework.RealStsMulticastMultisetLog in
/-- At a call that replaces its base, the observed root covers honest heads, barring evidence.

The checkpoint agreement and the finality reads are given, or their evidence holds.

The justified checkpoints after the anchor's have signers up and honest from `ΔW` before its time.

Each call is a tick of the caller, and no envelope forges an honest vote. -/
private theorem observedRestart_core_direct {Δ ΔW ΔR : ℕ} {horizon : Epoch}
    {g : ForkedBeaconState preset} (pre : Run config checks g ⟨fork, anchorState⟩)
    (ctx : CallsCtx x u events firstSlot limit) (pos : 0 < Δ) (delivery : Delivery x 0 Δ ΔW)
    (hclock : ClockAtTime x.toObservedRun) (hacts : ActsWithinSkew 0 x.toObservedRun)
    (relays : RelaysWithin IsBlockOrEnvelope ΔR x) (unforgeable : UnforgeableOnRun x)
    (admitted : BlocksAdmitted x 0 (ΔR + Δ) limit)
    (fits : DelayFits fork config genesisTimeMs (ΔR + Δ))
    (bounded : HonestStoreEpochsBounded x horizon limit) {anchorTime : UInt64}
    (anchorTimeOk : computeTimeAtSlotMs config genesisTimeMs anchorBlock.slot = .ok anchorTime)
    {since signLo : ℕ} (signLoAnchor : signLo ≤ anchorTime.toNat) (signLoSince : signLo ≤ since)
    (signRoom : ΔW ≤ signLo)
    (signedAll : JustifiedHonestlySigned x anchor.justifiedCheckpoint.epoch
      (signLo - ΔW) since 0 limit)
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
    {i n : ℕ} {fcr after : FastConfirmationStore}
    (calls : CallAt x u optimistic events (getFastConfirmationStore anchor) i n fcr after)
    {ln : Local _ _ _} (callerKnown : (x.cfg n).nodes u = some ln) {tn : ℕ}
    (callerClock : (x.cfg n).clock u = some tn) (callBound : tn ≤ limit)
    {head base : Root} {slot : Slot}
    (slotOk : ln.st.state.getCurrentSlot config = .ok slot)
    (replaces : ln.st.state.ReplacesBase config after head base slot) :
    HonestHeadsCover x 0 ΔW after.currentEpochObservedJustifiedCheckpoint.root since tn
      (limit + 1) ∨
    HonestCollision x limit ∨ CrossStoreDirectSafetyEvidence x pre limit ∨
    CrossStoreJustifiedEvidence x pre limit := by
  classical
  cases i with
  | zero =>
    -- The first call observes the anchor's finalized checkpoint.
    left
    rw [(call_zero_direct ctx.long calls).2]
    exact honestHeadsCover_mono_direct
      (anchor_cover_direct ctx.anchored ctx.anchorSlot ctx.anchorBoundary ctx.absent)
      (Nat.zero_le _) le_rfl
  | succ j =>
    rcases agreement with agree | justified
    swap
    · exact .inr (.inr (.inr justified))
    rcases finality with crossFinal | direct
    swap
    · exact .inr (.inr (.inl direct))
    -- A later call observes an earlier call's unrealized justified checkpoint, of the epoch before.
    obtain ⟨m, lm, tm, -, knownM, clockM, mLate, observed, epochSucc, horizonLe, rest⟩ :=
      observedStart_direct pre ctx pos delivery hclock hacts relays admitted fits bounded
        (.inl agree) (.inl crossFinal) callTicks calls callerKnown callerClock callBound slotOk
        replaces
    rcases rest with ⟨-, later⟩ | collision | justified | direct
    rotate_left
    · exact .inr (.inl collision)
    · exact .inr (.inr (.inr justified))
    · exact .inr (.inr (.inl direct))
    by_cases collision : HonestCollision x limit
    · exact .inr (.inl collision)
    left
    rw [← observed] at epochSucc horizonLe later
    have mBound : tm ≤ limit := by omega
    obtain ⟨slot', begin, slotOk', slotEq, beginOk, atBegin⟩ :=
      ctx.atSlots (j + 1) n ln calls.2.1 callerKnown
    rw [slotOk, Except.ok.injEq] at slotOk'
    subst slot'
    obtain rfl : tn = begin.toNat := Option.some.inj (callerClock.symm.trans atBegin)
    obtain ⟨observedBlock, callerHeld, observedNat, blockLe⟩ := replaces_facts slotOk replaces
    have callSlotOk := computeStartSlotAtEpoch_of_isStartSlotAtEpoch ctx.positive replaces.1
    -- The anchor's justified epoch is before the call's.
    obtain ⟨anchorRoot, -, -, -, anchorJustified, -⟩ := getForkchoiceStore_anchor ctx.anchored
    have anchorNat : anchor.justifiedCheckpoint.epoch.toNat <
        (computeEpochAtSlot preset slot).toNat := by
      have before := UInt64.lt_iff_toNat_lt.mp ctx.anchorEpochBefore
      rw [anchorJustified]
      simp only [computeEpochAtSlot, UInt64.toNat_div] at before ⊢
      have : firstSlot.toNat / preset.SLOTS_PER_EPOCH.toNat ≤
          slot.toNat / preset.SLOTS_PER_EPOCH.toNat := Nat.div_le_div_right (by omega)
      omega
    -- The anchor's time is before the call, and the anchor's block starts by the call's slot.
    have afterStart := anchor_time_lt_call_direct ctx calls.2.1 callerKnown callerClock
    have anchorLe : anchorTime.toNat ≤ begin.toNat := by
      have callerReached := (reachable_direct x (fun _ => Store.Reachable.anchor ctx.anchored) n
        u ln callerKnown).1
      have anchorSlotLe := callerReached.anchorSlot_le (UInt64.le_of_eq ctx.anchorSlot) callerHeld
      obtain ⟨anchorTime', anchorTimeOk', -, anchorLeStart⟩ :=
        exists_timeAtSlotMs_of_le (UInt64.le_trans anchorSlotLe blockLe) beginOk
      rw [anchorTimeOk, Except.ok.injEq] at anchorTimeOk'
      subst anchorTime'
      exact UInt64.le_iff_toNat_le.mp anchorLeStart
    -- Coverage, by induction on the time.
    have cover : ∀ T, T ≤ limit + 1 → HonestHeadsCover x 0 ΔW
        after.currentEpochObservedJustifiedCheckpoint.root since begin.toNat T := by
      intro T
      induction T with
      | zero => intro _ earlier _ high; omega
      | succ T ih =>
        intro bound earlier low high w k lw tw hd receiverKnown receiverClock atTime restarts
          upToDate headOk
        by_cases before : earlier < T
        · exact ih (by omega) earlier low before w k lw tw hd receiverKnown receiverClock atTime
            restarts upToDate headOk
        have same : earlier = T := by omega
        subst same
        have covers := ih (by omega)
        have kLow : begin.toNat ≤ tw := by omega
        have kHigh : tw ≤ limit := by omega
        have headAbove := Store.isAncestor_getHead headOk
        -- The receiver's last tick left its store, and was long enough after its restarts.
        obtain ⟨k₀, k₀Lt, tick, lastTick, lk, knownK, clockK, sameState, sub, upToDateK⟩ :=
          upToDate_at_last_tick_direct x receiverKnown receiverClock
            (show anchor.timeMs.toNat < tw by omega) upToDate
        have restartsK := restarts k₀ k₀Lt tick lastTick lk knownK clockK sameState sub
        have lower := later w k₀ lk tw tick restartsK.1 knownK clockK kLow kHigh upToDateK
        rw [sameState] at lower
        by_cases sameEpoch : after.currentEpochObservedJustifiedCheckpoint.epoch =
            lw.st.state.justifiedCheckpoint.epoch
        · -- The same epoch: a receiver's justified checkpoint of that epoch is the observed one.
          have eq := agree u w m k lm lw tm tw knownM clockM mBound receiverKnown receiverClock
            kHigh _ _ (.inr observed) (.inl rfl) sameEpoch horizonLe
          rw [eq]
          exact headAbove
        -- A later epoch: the justified block descends from the observed one, by its signer.
        --
        -- A later justified checkpoint has an honest signer, putting it above the observed block.
        have laterEpoch : (computeEpochAtSlot preset slot).toNat ≤
            lw.st.state.justifiedCheckpoint.epoch.toNat := by
          have le := UInt64.le_iff_toNat_le.mp lower
          have ne : after.currentEpochObservedJustifiedCheckpoint.epoch.toNat ≠
              lw.st.state.justifiedCheckpoint.epoch.toNat :=
            fun h => sameEpoch (UInt64.toNat_inj.mp h)
          omega
        have early : slot.toNat ≤
            lw.st.state.justifiedCheckpoint.epoch.toNat * preset.SLOTS_PER_EPOCH.toNat := by
          have := Nat.mul_le_mul_right preset.SLOTS_PER_EPOCH.toNat laterEpoch
          have := (computeStartSlotAtEpoch_ok_iff.mp callSlotOk).2
          omega
        obtain ⟨current, currentOk, -, -⟩ := (forwardReachable_direct x
          (fun _ => Store.ForwardReachable.anchor ctx.anchored) k w lw
            receiverKnown).1.slots_le_current ctx.slots (UInt64.le_of_eq ctx.anchorSlot)
        -- The signer is read at the receiver's last tick, which left the same store.
        obtain ⟨v, member, memberUp, i', honest, -, msg, sent, data, signed, target, before⟩ :=
          signedAll w k₀ lk tw current tick knownK clockK (Nat.zero_le _) kHigh upToDateK
            (by rw [sameState]; exact currentOk)
            (by rw [sameState]; exact UInt64.lt_iff_toNat_lt.mpr (by omega))
        rw [sameState] at target
        obtain ⟨k', -, lv, tv, signerKnown, signerClock, duty⟩ :=
          exists_maySign_of_signed_direct x unforgeable sent signed honest
        -- The signer's duty is in the justified epoch, so at or after the call's slot.
        have dutyCopy := duty
        obtain ⟨_, -, -, -, -, made, -⟩ := dutyCopy
        obtain ⟨_, _, _, _, -, -, -, -, dataOk⟩ := made
        have slotLe : slot ≤ data.slot := by
          rw [← target, target_epoch_eq_of_getAttestationData dataOk] at early
          simp only [computeEpochAtSlot, UInt64.toNat_div] at early
          have := Nat.div_mul_le_self data.slot.toNat preset.SLOTS_PER_EPOCH.toNat
          exact UInt64.le_iff_toNat_le.mpr (by omega)
        obtain ⟨low', high'⟩ := duty_window_of_slot_le_direct x fits beginOk receiverKnown
          receiverClock upToDate currentOk signerKnown signerClock duty slotLe before
        obtain ⟨justifiedBlock, justifiedKnown⟩ := Store.held_of_isAncestor headAbove
        -- The signer is in the moved honest set, so it meets the condition at its signings.
        have signerCondition := signerCondition_of_upHonest x hclock hacts signRoom signLoSince
          member memberUp
        have descends := (justified_descends_of_duty_direct x ctx.anchored ctx.anchorSlot
          ctx.anchorBoundary ctx.roots callerKnown callerClock callerHeld callBound covers
          (by omega) receiverKnown receiverClock atTime ⟨justifiedBlock, justifiedKnown⟩
          ((UInt64.le_iff_toNat_le.mp blockLe).trans early) signerKnown signerClock duty
          (fun n' l' t' data' known' clock' may low lt =>
            signerCondition n' l' t' data' known' clock' may
              (signLoAnchor.trans (anchorLe.trans low)) (by omega))
          target low' high').resolve_right collision
        obtain ⟨rootBlock, rootKnown⟩ := Store.held_of_isAncestor descends
        exact Store.isAncestor_trans justifiedKnown rootKnown headAbove descends
    exact cover (limit + 1) le_rfl

open Framework.RealStsMulticastMultisetLog in
/-- From the restart through the limit, up-to-date honest heads descend from the observed root.

The justified checkpoints after the anchor's have signers up and honest from `ΔW` before its time.

Each call is a tick of the caller, and no envelope forges an honest vote.

Otherwise two honest stores collide, or cross-store direct-safety or justified evidence holds. -/
theorem observedRestart_covers_or_evidence_direct {Δ ΔW ΔR : ℕ} {horizon : Epoch}
    {g : ForkedBeaconState preset}
    -- The anchor state is reached by a run from genesis.
    (pre : Run config checks g ⟨fork, anchorState⟩) (genesis : Genesis config checks g)
    (parameters : DirectSafety.Parameters preset) (pos : 0 < Δ) (delivery : Delivery x 0 Δ ΔW)
    (hclock : ClockAtTime x.toObservedRun) (hacts : ActsWithinSkew 0 x.toObservedRun)
    (relays : RelaysWithin IsBlockOrEnvelope ΔR x) (unforgeable : UnforgeableOnRun x)
    (admitted : BlocksAdmitted x 0 (ΔR + Δ) limit)
    (fits : DelayFits fork config genesisTimeMs (ΔR + Δ))
    (anchored : getForkchoiceStore config anchorState anchorBlock = .ok anchor)
    (anchorSlot : anchorBlock.slot = anchorState.slot)
    (anchorBoundary : isStartSlotAtEpoch preset anchorBlock.slot = .ok true)
    (slots : 0 < config.SLOT_DURATION_MS) (long : 1 < preset.SLOTS_PER_EPOCH)
    (roots : HeldBlockStateRootsNonzero x limit) (absent : AnchorParentAbsent x limit)
    (bounded : HonestStoreEpochsBounded x horizon limit)
    (heldEarly : HeldStatesBeforeUpgrade x limit)
    (enough : HeldRunStakeFloor x pre horizon limit)
    (terminal : HeldTerminalStakeFloor x horizon limit) {anchorTime : UInt64}
    (anchorTimeOk : computeTimeAtSlotMs config genesisTimeMs anchorBlock.slot = .ok anchorTime)
    {since signLo : ℕ} (signLoAnchor : signLo ≤ anchorTime.toNat) (signLoSince : signLo ≤ since)
    (signRoom : ΔW ≤ signLo)
    (signedAll : JustifiedHonestlySigned x anchor.justifiedCheckpoint.epoch
      (signLo - ΔW) since 0 limit)
    (anchorBefore : getCurrentEpoch anchorState < computeEpochAtSlot preset firstSlot)
    (atSlots : ∀ i n l, events[i]? = some n → (x.cfg n).nodes u = some l → ∃ slot begin,
      l.st.state.getCurrentSlot config = .ok slot ∧ slot.toNat = firstSlot.toNat + i ∧
      computeTimeAtSlotMs config genesisTimeMs slot = .ok begin ∧
      (x.cfg n).clock u = some begin.toNat)
    -- Each call of the list is a tick of the caller.
    (callTicks : ∀ (j : ℕ) m, events[j]? = some m → x.lbl m = .tick u)
    {i n : ℕ} {fcr after : FastConfirmationStore}
    (calls : CallAt x u optimistic events (getFastConfirmationStore anchor) i n fcr after)
    {ln : Local _ _ _} (callerKnown : (x.cfg n).nodes u = some ln) {tn : ℕ}
    (callerClock : (x.cfg n).clock u = some tn) (callBound : tn ≤ limit)
    {head base : Root} {slot : Slot}
    (slotOk : ln.st.state.getCurrentSlot config = .ok slot)
    (replaces : ln.st.state.ReplacesBase config after head base slot) :
    HonestHeadsCover x 0 ΔW after.currentEpochObservedJustifiedCheckpoint.root since tn
      (limit + 1) ∨
    HonestCollision x limit ∨ CrossStoreDirectSafetyEvidence x pre limit ∨
    CrossStoreJustifiedEvidence x pre limit := by
  have positive : 0 < preset.SLOTS_PER_EPOCH.toNat := by have := parameters.slots; omega
  have window : 2 * preset.SLOTS_PER_EPOCH.toNat ≤ preset.SLOTS_PER_HISTORICAL_ROOT.toNat := by
    have := parameters.roots
    omega
  have ctx : CallsCtx x u events firstSlot limit :=
    ⟨anchored, (DirectSafety.run_justified_separated pre genesis).1, anchorSlot, anchorBoundary,
      slots, positive, long, window, roots, absent, anchorBefore, atSlots⟩
  -- Justified checkpoints agree, and finality reads across stores, unless evidence holds.
  exact observedRestart_core_direct pre ctx pos delivery hclock hacts relays unforgeable admitted
    fits bounded anchorTimeOk signLoAnchor signLoSince signRoom signedAll
    (selectedCheckpointsAgree_or_evidence_direct x anchored anchorSlot roots absent parameters
      genesis pre heldEarly enough terminal)
    (crossStoreFinality_or_evidence_direct x anchored anchorSlot anchorBoundary slots bounded roots
      absent parameters genesis pre heldEarly enough terminal)
    callTicks calls callerKnown callerClock callBound slotOk replaces

open Framework.RealStsMulticastMultisetLog in
/-- At a call that replaces its base, the observed justified checkpoint covers honest heads.

It keeps the call invariant, or one of the evidence alternatives holds.

Honest checkpoints agree, and honest finality reads across stores, to the limit.

Each call is a tick of the caller, and no envelope forges an honest vote. -/
private theorem observed_facts_direct {Δ ΔW ΔR : ℕ} {horizon anchorEpoch : Epoch}
    {g : ForkedBeaconState preset} {pre : Run config checks g ⟨fork, anchorState⟩}
    {since : ℕ} (ctx : StepCtx x pre Δ ΔW ΔR limit since horizon anchorEpoch u events firstSlot)
    (unforgeable : UnforgeableOnRun x) (selected : SelectedCheckpointsAgree x horizon limit)
    (finality : ∀ a b i j la lb ta tb, (x.cfg i).nodes a = some la →
      (x.cfg i).clock a = some ta → ta ≤ limit → (x.cfg j).nodes b = some lb →
      (x.cfg j).clock b = some tb → tb ≤ limit →
      ∀ second : Checkpoint, (second = lb.st.state.justifiedCheckpoint ∨
        second = lb.st.state.unrealizedJustifiedCheckpoint) →
      la.st.state.finalizedCheckpoint.epoch ≤ second.epoch →
      lb.st.state.getCheckpointBlock second.root la.st.state.finalizedCheckpoint.epoch =
        .ok la.st.state.finalizedCheckpoint.root)
    -- The first call observes the anchor's finalized checkpoint, whose invariant is given.
    (anchorInvariant : ∀ n ∈ events, ∀ ln tn, (x.cfg n).nodes u = some ln →
      (x.cfg n).clock u = some tn → tn ≤ limit →
      CallInvariant x 0 ΔW since 0 limit anchor.finalizedCheckpoint.root u n
        anchor.finalizedCheckpoint.root)
    -- Each call of the list is a tick of the caller.
    (callTicks : ∀ (j : ℕ) m, events[j]? = some m → x.lbl m = .tick u)
    {i n : ℕ} {fcr after : FastConfirmationStore}
    (calls : CallAt x u optimistic events (getFastConfirmationStore anchor) i n fcr after)
    {ln : Local _ _ _} (callerKnown : (x.cfg n).nodes u = some ln) {tn : ℕ}
    (callerClock : (x.cfg n).clock u = some tn) (callBound : tn ≤ limit)
    {head base : Root} {slot : Slot}
    (slotOk : ln.st.state.getCurrentSlot config = .ok slot)
    (replaces : ln.st.state.ReplacesBase config after head base slot) :
    (CallInvariant x 0 ΔW since 0 limit anchor.finalizedCheckpoint.root u n
        after.currentEpochObservedJustifiedCheckpoint.root ∧
      -- Its block is on every up-to-date honest head from the call to the limit.
      HonestHeadsCover x 0 ΔW after.currentEpochObservedJustifiedCheckpoint.root since tn
        (limit + 1)) ∨
    Bad x pre limit := by
  obtain ⟨anchorTime, signLo, anchorTimeOk, signLoAnchor, signLoSince, signRoom, signedAll⟩ :=
    ctx.signedAll
  rcases observedRestart_core_direct pre ctx.toCallsCtx ctx.pos ctx.delivery ctx.hclock ctx.hacts
      ctx.relays unforgeable ctx.admitted ctx.fits ctx.bounded anchorTimeOk signLoAnchor
      signLoSince signRoom
      (ctx.anchorEpochOk ▸ signedAll) (.inl selected) (.inl finality) callTicks calls callerKnown
      callerClock callBound slotOk replaces with coverAll | collision | direct | justified
  rotate_left
  · exact .inr (.inl collision)
  · exact .inr (.inr (.inr (.inl direct)))
  · exact .inr (.inr (.inr (.inr (.inl justified))))
  refine .inl ⟨?_, coverAll⟩
  cases i with
  | zero =>
    -- The first call observes the anchor's finalized checkpoint.
    rw [(call_zero_direct ctx.long calls).2]
    exact anchorInvariant n (List.mem_of_getElem? calls.2.1) ln tn callerKnown callerClock
      callBound
  | succ j =>
    obtain ⟨slot', begin, slotOk', -, beginOk, timeEq⟩ :=
      ctx.atSlots (j + 1) n ln calls.2.1 callerKnown
    rw [slotOk, Except.ok.injEq] at slotOk'
    subst slot'
    obtain rfl : tn = begin.toNat := Option.some.inj (callerClock.symm.trans timeEq)
    obtain ⟨observedBlock, callerHeld, observedNat, -⟩ := replaces_facts slotOk replaces
    have callSlotOk := computeStartSlotAtEpoch_of_isStartSlotAtEpoch ctx.positive replaces.1
    intro l known'
    obtain rfl : ln = l := Option.some.inj (callerKnown.symm.trans known')
    refine ⟨?_, ?_, ?_⟩
    · -- From the next slot.
      intro slot2 next following slotOk2 nextOk followingOk
      rw [slotOk, Except.ok.injEq] at slotOk2
      subst slot2
      have nextNat := (addChecked_ok_iff.mp nextOk).2
      simp only [UInt64.toNat_one] at nextNat
      obtain ⟨start', startOk', -, startLe⟩ := exists_timeAtSlotMs_of_le
        (UInt64.le_iff_toNat_le.mpr (by omega) : slot ≤ next) followingOk
      rw [beginOk, Except.ok.injEq] at startOk'
      subst start'
      exact honestHeadsCover_mono_direct coverAll (UInt64.le_iff_toNat_le.mp startLe) le_rfl
    · -- The observed block is its own recent historical root, covered from the epoch start.
      intro epoch rootEpoch epochOk2 rootEpochOk near
      obtain rfl := Store.getCurrentStoreEpoch_eq slotOk epochOk2
      exact ⟨_, rootEpoch, slot, begin,
        Store.isAncestor_self (node := ⟨after.currentEpochObservedJustifiedCheckpoint.root,
          .pending⟩) callerHeld, rootEpochOk, near, callSlotOk, beginOk, coverAll⟩
    · -- The observed block is not of the current epoch.
      intro epoch epochOk2 rootEpochOk
      exfalso
      obtain rfl := Store.getCurrentStoreEpoch_eq slotOk epochOk2
      obtain ⟨found, foundHeld, rootEq⟩ := ConfirmedCalls.found_of_blockEpoch rootEpochOk
      rw [callerHeld, Option.some.injEq] at foundHeld
      subst foundHeld
      have := congrArg UInt64.toNat rootEq
      omega

end EthLib.Consensus.Models.Network.Direct
