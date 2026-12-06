module

public import EthLib.Consensus.Proofs.ForkChoice.RstsDirectObligations
public import EthLib.Consensus.Proofs.ForkChoice.RstsDirectConfirmed
public import EthLib.Consensus.Proofs.ForkChoice.RstsDirectQuorum
public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.ConfirmedCalls
import all EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.ConfirmedCalls

/-!
# Proofs: a run of calls of one validator and the facts each call carries, directly on rsts runs

A run of calls is one validator running the fast confirmation rule at the steps of a list.

The validator is up at every step of the list, and its clock there reads the start of a slot.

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

variable {x : Framework.RealStsMulticastMultisetLog.Exec
    (honestNode config checks sources anchorState anchorBlock assignment genesisTimeMs anchor)}
  {u : ValidatorIndex} {events : List ℕ} {firstSlot : Slot} {limit : ℕ}
  {optimistic : ℕ → OptimisticStore preset fork}

/-! ## The steps of a run of calls -/

/-- The caller is known at the step of a call, and the call reads its record there. -/
private theorem known_of_callAt {first : FastConfirmationStore} {i n : ℕ}
    {fcr after : FastConfirmationStore}
    (calls : CallAt x u optimistic events first i n fcr after) :
    ∃ l, (x.cfg n).nodes u = some l ∧
      l.st.state.onFastConfirmation config (optimistic n) fcr = .ok after := by
  obtain ⟨up, found, -, called⟩ := calls
  obtain ⟨l, known, -⟩ := up n (List.mem_of_getElem? found)
  refine ⟨l, known, ?_⟩
  have read : stateOf (fun _ => anchor) (x.cfg n) u = l.st.state := by
    simp [stateOf, known]
  rw [read] at called
  exact called

/-- The caller's stores are forward reachable, at every step where the caller is known. -/
theorem CallsCtx.forward_direct (ctx : CallsCtx x u events firstSlot limit) (n : ℕ)
    {l : Framework.RealStsMulticastMultisetLog.Local _ _ _} (known : (x.cfg n).nodes u = some l) :
    Store.ForwardReachable config anchorState anchorBlock l.st.state :=
  (forwardReachable_direct x (fun _ => Store.ForwardReachable.anchor ctx.anchored) n u l
    known).1

/-- A call's slot, and the reading of the caller's clock there. -/
private theorem call_slot_direct (ctx : CallsCtx x u events firstSlot limit) {i n : ℕ}
    (found : events[i]? = some n) {l : Framework.RealStsMulticastMultisetLog.Local _ _ _}
    (known : (x.cfg n).nodes u = some l) :
    ∃ slot t, l.st.state.getCurrentSlot config = .ok slot ∧
      slot.toNat = firstSlot.toNat + i ∧ (x.cfg n).clock u = some t ∧
      t = genesisTimeMs.toNat + (firstSlot.toNat + i) * config.SLOT_DURATION_MS.toNat := by
  obtain ⟨slot, begin, slotOk, slotNat, beginOk, timeEq⟩ := ctx.atSlots i n l found known
  obtain ⟨start, startOk, value, -⟩ := exists_timeAtSlotMs_of_le (UInt64.le_refl slot) beginOk
  rw [beginOk, Except.ok.injEq] at startOk
  subst startOk
  exact ⟨slot, _, slotOk, slotNat, timeEq, by rw [value, slotNat]⟩

/-- Earlier calls are at earlier steps, where the caller's clock reads earlier. -/
theorem call_order_direct (ctx : CallsCtx x u events firstSlot limit)
    {j i m n : ℕ} (fm : events[j]? = some m) (fn : events[i]? = some n) (lt : j < i)
    {lm ln : Framework.RealStsMulticastMultisetLog.Local _ _ _}
    (knownM : (x.cfg m).nodes u = some lm) (knownN : (x.cfg n).nodes u = some ln) :
    m < n ∧ ∃ tm tn, (x.cfg m).clock u = some tm ∧ (x.cfg n).clock u = some tn ∧ tm < tn := by
  obtain ⟨-, tm, -, -, clockM, eqM⟩ := call_slot_direct ctx fm knownM
  obtain ⟨-, tn, -, -, clockN, eqN⟩ := call_slot_direct ctx fn knownN
  have D := UInt64.lt_iff_toNat_lt.mp ctx.slots
  simp only [UInt64.toNat_zero] at D
  have : (firstSlot.toNat + j) * config.SLOT_DURATION_MS.toNat <
      (firstSlot.toNat + i) * config.SLOT_DURATION_MS.toNat :=
    Nat.mul_lt_mul_of_pos_right (by omega) D
  have timeLt : tm < tn := by omega
  refine ⟨?_, tm, tn, clockM, clockN, timeLt⟩
  by_contra h
  have back := own_clock_mono x clockN clockM (Nat.le_of_not_gt h)
  omega

/-- A later call reads the call before it, at an earlier step and an earlier reading of the clock.

At an epoch's first slot, its observed checkpoint is the earlier call's unrealized justified one.

At any other slot, it keeps the observed checkpoint of the earlier call. -/
theorem call_succ_direct (ctx : CallsCtx x u events firstSlot limit) {j n : ℕ}
    {fcr after : FastConfirmationStore}
    (calls : CallAt x u optimistic events (getFastConfirmationStore anchor) (j + 1) n fcr after) :
    ∃ m fcr', CallAt x u optimistic events (getFastConfirmationStore anchor) j m fcr' fcr ∧
      m < n ∧ ∃ lm ln tm tn slot, (x.cfg m).nodes u = some lm ∧ (x.cfg n).nodes u = some ln ∧
        (x.cfg m).clock u = some tm ∧ (x.cfg n).clock u = some tn ∧ tm < tn ∧
        ln.st.state.getCurrentSlot config = .ok slot ∧
        slot.toNat = firstSlot.toNat + (j + 1) ∧
        ((isStartSlotAtEpoch preset slot = .ok true ∧
            after.currentEpochObservedJustifiedCheckpoint =
              lm.st.state.unrealizedJustifiedCheckpoint) ∨
          (isStartSlotAtEpoch preset slot = .ok false ∧
            after.currentEpochObservedJustifiedCheckpoint =
              fcr.currentEpochObservedJustifiedCheckpoint)) := by
  obtain ⟨m, fcr', prev⟩ := callAt_previous_direct calls
  obtain ⟨ln, knownN, calledN⟩ := known_of_callAt calls
  obtain ⟨lm, knownM, calledM⟩ := known_of_callAt prev
  obtain ⟨mn, tm, tn, clockM, clockN, tlt⟩ :=
    call_order_direct ctx prev.2.1 calls.2.1 (by omega) knownM knownN
  obtain ⟨slotN, -, slotNOk, slotNNat, -, -⟩ := call_slot_direct ctx calls.2.1 knownN
  obtain ⟨slotM, -, slotMOk, slotMNat, -, -⟩ := call_slot_direct ctx prev.2.1 knownM
  obtain ⟨sN, sNOk, -, keepPrev, atStart, notStart⟩ :=
    Store.onFastConfirmation_checkpoints calledN
  obtain rfl : slotN = sN := Except.ok.inj (slotNOk.symm.trans sNOk)
  obtain ⟨sM, sMOk, toPrev, -, -, -⟩ := Store.onFastConfirmation_checkpoints calledM
  obtain rfl : slotM = sM := Except.ok.inj (slotMOk.symm.trans sMOk)
  refine ⟨m, fcr', prev, mn, lm, ln, tm, tn, slotN, knownM, knownN, clockM, clockN, tlt, slotNOk,
    slotNNat, ?_⟩
  by_cases zero : slotN.toNat % preset.SLOTS_PER_EPOCH.toNat = 0
  · have st : isStartSlotAtEpoch preset slotN = .ok true := by
      rw [isStartSlotAtEpoch_eq]
      simp [zero]
    obtain ⟨next, nextOk⟩ := ConfirmedCalls.next_exists calledN slotNOk
    have step : addChecked slotM 1 = .ok slotN := addChecked_ok_iff.mpr ⟨by
      have := slotN.toNat_lt
      simp only [UInt64.toNat_one]
      omega, by simp only [UInt64.toNat_one]; omega⟩
    refine .inl ⟨st, ?_⟩
    rw [(atStart st).1, keepPrev next nextOk (isStartSlotAtEpoch_next_eq_false ctx.long nextOk st),
      toPrev slotN step st]
  · have st : isStartSlotAtEpoch preset slotN = .ok false := by
      rw [isStartSlotAtEpoch_eq]
      simp [zero]
    exact .inr ⟨st, (notStart st).1⟩

/-- A call's observed checkpoint is the anchor's finalized one, or an earlier call's pending one.

That earlier call is at an earlier slot, of an earlier epoch, each read in the caller's store. -/
theorem call_observed_origin_direct (ctx : CallsCtx x u events firstSlot limit)
    {i n : ℕ} {fcr after : FastConfirmationStore}
    (calls : CallAt x u optimistic events (getFastConfirmationStore anchor) i n fcr after) :
    after.currentEpochObservedJustifiedCheckpoint = anchor.finalizedCheckpoint ∨
      ∃ (j m : ℕ) (fcr' after' : FastConfirmationStore) (earlier current : Slot)
        (lm ln : Framework.RealStsMulticastMultisetLog.Local _ _ _),
        CallAt x u optimistic events (getFastConfirmationStore anchor) j m fcr' after' ∧
          j < i ∧ (x.cfg m).nodes u = some lm ∧ (x.cfg n).nodes u = some ln ∧
        lm.st.state.getCurrentSlot config = .ok earlier ∧
        ln.st.state.getCurrentSlot config = .ok current ∧
        earlier < current ∧
        computeEpochAtSlot preset earlier < computeEpochAtSlot preset current ∧
        after.currentEpochObservedJustifiedCheckpoint =
          lm.st.state.unrealizedJustifiedCheckpoint := by
  induction i generalizing n fcr after with
  | zero => exact .inl (call_zero_direct ctx.long calls).2
  | succ i ih =>
    obtain ⟨m, fcr', prev, -, lm, ln, -, -, slot, knownM, knownN, -, -, -, slotOk, slotNat,
      cases'⟩ := call_succ_direct ctx calls
    obtain ⟨slotM, -, slotMOk, slotMNat, -, -⟩ := call_slot_direct ctx prev.2.1 knownM
    have succ : (slotM.toNat + 1) / preset.SLOTS_PER_EPOCH.toNat =
        slotM.toNat / preset.SLOTS_PER_EPOCH.toNat +
          if (slotM.toNat + 1) % preset.SLOTS_PER_EPOCH.toNat = 0 then 1 else 0 := by
      rw [Nat.succ_div]
      simp [Nat.dvd_iff_mod_eq_zero]
    have slotEq : slot.toNat = slotM.toNat + 1 := by omega
    have epochNat (s : Slot) : (computeEpochAtSlot preset s).toNat =
        s.toNat / preset.SLOTS_PER_EPOCH.toNat := by
      simp only [computeEpochAtSlot, UInt64.toNat_div]
    rcases cases' with ⟨st, same⟩ | ⟨st, same⟩
    · -- At an epoch's first slot, the observed checkpoint is the previous call's pending one.
      rw [isStartSlotAtEpoch_eq, Except.ok.injEq, decide_eq_true_eq, slotEq] at st
      simp only [st, ↓reduceIte] at succ
      refine .inr ⟨i, m, fcr', fcr, slotM, slot, lm, ln, prev, by omega, knownM, knownN, slotMOk,
        slotOk, UInt64.lt_iff_toNat_lt.mpr (by omega), UInt64.lt_iff_toNat_lt.mpr ?_, same⟩
      rw [epochNat, epochNat, slotEq]
      omega
    · -- Elsewhere the call keeps the observed checkpoint of the previous call, of the same epoch.
      rw [isStartSlotAtEpoch_eq, Except.ok.injEq, decide_eq_false_iff_not, slotEq] at st
      simp only [st, ↓reduceIte, Nat.add_zero] at succ
      rcases ih prev with anchored | ⟨j, m', fcr'', after', earlier, current, lm', ln', call', lt,
          knownM', knownN', earlierOk, currentOk, slotLt, epochLt, eq⟩
      · exact .inl (same.trans anchored)
      obtain rfl : ln' = lm := Option.some.inj (knownN'.symm.trans knownM)
      obtain rfl : current = slotM := Except.ok.inj (currentOk.symm.trans slotMOk)
      refine .inr ⟨j, m', fcr'', after', earlier, slot, lm', ln, call', by omega, knownM', knownN,
        earlierOk, slotOk, UInt64.lt_iff_toNat_lt.mpr ?_, UInt64.lt_iff_toNat_lt.mpr ?_,
        same.trans eq⟩
      · have := UInt64.lt_iff_toNat_lt.mp slotLt
        omega
      · have := UInt64.lt_iff_toNat_lt.mp epochLt
        simp only [epochNat] at this ⊢
        rw [slotEq, succ]
        exact this

/-- A receiver justified at a call's observed epoch holds the observed checkpoint.

It assumes that honest stores agree on their selected checkpoints of one epoch up to the horizon.

The caller's clock at the call and the receiver's clock at its step read at most the limit. -/
theorem justified_eq_observed_direct (ctx : CallsCtx x u events firstSlot limit)
    {horizon : Epoch} (selected : SelectedCheckpointsAgree x horizon limit)
    {i n : ℕ} {fcr after : FastConfirmationStore}
    (calls : CallAt x u optimistic events (getFastConfirmationStore anchor) i n fcr after)
    {tu : ℕ} (callerClock : (x.cfg n).clock u = some tu) (callBound : tu ≤ limit)
    {w : ValidatorIndex} {k : ℕ} {lw : Framework.RealStsMulticastMultisetLog.Local _ _ _}
    (receiverKnown : (x.cfg k).nodes w = some lw) {tw : ℕ}
    (receiverClock : (x.cfg k).clock w = some tw) (bounded : tw ≤ limit)
    (sameEpoch : lw.st.state.justifiedCheckpoint.epoch =
      after.currentEpochObservedJustifiedCheckpoint.epoch)
    (inHorizon : lw.st.state.justifiedCheckpoint.epoch ≤ horizon) :
    lw.st.state.justifiedCheckpoint = after.currentEpochObservedJustifiedCheckpoint := by
  have reachedW := (forwardReachable_direct x
    (fun _ => Store.ForwardReachable.anchor ctx.anchored) k w lw receiverKnown).1.reachable
  rcases call_observed_origin_direct ctx calls with anchorCase | ⟨j, m, fcr', after', -, -, lm, ln,
      call', lt, knownM, knownN, -, -, -, -, same⟩
  · -- At the anchor's epoch, the receiver's justified checkpoint is the anchor checkpoint.
    obtain ⟨anchorRoot, anchorHashed, -, -, -, finalizedEq, -, -⟩ :=
      getForkchoiceStore_anchor ctx.anchored
    rw [anchorCase, finalizedEq] at sameEpoch ⊢
    have notZero := anchorState_hash_nonzero_direct ctx.anchored ctx.roots receiverKnown
      receiverClock bounded
    rcases reachedW.checkpoints_known ctx.sound (UInt64.le_of_eq ctx.anchorSlot) ctx.positive
        ctx.window (checkpoint := lw.st.state.justifiedCheckpoint) (by simp) with
      ⟨-, hashed, -⟩ | ⟨later, -⟩ | zero
    · have epochEq : lw.st.state.justifiedCheckpoint.epoch = getCurrentEpoch anchorState :=
        sameEpoch
      rw [← epochEq, ← Except.ok.inj (hashed.symm.trans anchorHashed)]
    · rw [sameEpoch] at later
      exact (UInt64.lt_irrefl _ later).elim
    · exact (notZero zero).elim
  -- Otherwise the observed checkpoint is an earlier call's pending one, selected in its store.
  obtain ⟨-, tm, tn, clockM, clockN, timeLt⟩ :=
    call_order_direct ctx call'.2.1 calls.2.1 lt knownM knownN
  obtain rfl : tn = tu := Option.some.inj (clockN.symm.trans callerClock)
  have mBound : tm ≤ limit := Nat.le_of_lt (timeLt.trans_le callBound)
  rw [same] at sameEpoch ⊢
  exact selected w u k m lw lm tw tm receiverKnown receiverClock bounded knownM clockM mBound _ _
    (.inl rfl) (.inr rfl) sameEpoch inHorizon

/-- A near receiver justified from a call's source epoch to its target epoch reads the source.

Otherwise two honest stores collide; it assumes selected agreement and bounded epochs to the limit.

The receiver's clock reads no earlier than the caller's at the call, each at most the limit.

Any justified checkpoint other than the source and the call's target reads it by the assumption. -/
theorem justifiedRead_of_call_direct (ctx : CallsCtx x u events firstSlot limit)
    {horizon : Epoch} (selected : SelectedCheckpointsAgree x horizon limit)
    (bounded : HonestStoreEpochsBounded x horizon limit)
    {i n : ℕ} {fcr after : FastConfirmationStore}
    (calls : CallAt x u optimistic events (getFastConfirmationStore anchor) i n fcr after)
    {lu : Framework.RealStsMulticastMultisetLog.Local _ _ _}
    (callerKnown : (x.cfg n).nodes u = some lu) {tu : ℕ}
    (callerClock : (x.cfg n).clock u = some tu) (callBound : tu ≤ limit)
    -- The call's source is on the parent's chain, and the call's head descends from the parent.
    {parentRoot head : Root} {parent : BeaconBlock preset fork}
    (onChain : SourceOnParentChain lu.st.state
      after.currentEpochObservedJustifiedCheckpoint parentRoot parent)
    (callerParent : lu.st.state.blocks[parentRoot]? = some parent)
    (descends : lu.st.state.isAncestor ⟨head, .pending⟩ ⟨parentRoot, .pending⟩ = .ok true)
    {target : Checkpoint}
    (targetOk : lu.st.state.getCurrentTarget config head = .ok target)
    -- An assumption on the run: the other early justified checkpoints read the source.
    (early : EarlyJustifiedReadsSource x parentRoot parent u n limit
      after.currentEpochObservedJustifiedCheckpoint target)
    -- The receiver is one that the drift bound reads.
    {w : ValidatorIndex} {k : ℕ} {lw : Framework.RealStsMulticastMultisetLog.Local _ _ _}
    (receiverKnown : (x.cfg k).nodes w = some lw) {tw : ℕ}
    (receiverClock : (x.cfg k).clock w = some tw) {receiverHead : ForkChoiceNode}
    {epoch : Epoch} (afterCall : tu ≤ tw) (receiveBound : tw ≤ limit)
    (upToDate : UpToDate config checks sources tw lw.st.view lw.st.state)
    (receiverHeadOk : lw.st.state.getHead config = .ok receiverHead)
    (receiverParent : lw.st.state.blocks[parentRoot]? = some parent)
    (receiverDescends : lw.st.state.isAncestor receiverHead ⟨parentRoot, .pending⟩ = .ok true)
    (epochOk : lw.st.state.getCurrentStoreEpoch config = .ok epoch)
    (near : epoch.toNat ≤ (computeEpochAtSlot preset parent.slot).toNat + 2)
    -- Its justified epoch is from the source's to the target's.
    (ordered : after.currentEpochObservedJustifiedCheckpoint.epoch ≤
      lw.st.state.justifiedCheckpoint.epoch)
    (notLate : lw.st.state.justifiedCheckpoint.epoch ≤ target.epoch) :
    lw.st.state.getCheckpointBlock lw.st.state.justifiedCheckpoint.root
      after.currentEpochObservedJustifiedCheckpoint.epoch =
        .ok after.currentEpochObservedJustifiedCheckpoint.root ∨
      HonestCollision x limit := by
  by_cases sameEpoch : lw.st.state.justifiedCheckpoint.epoch =
      after.currentEpochObservedJustifiedCheckpoint.epoch
  · -- At the source's epoch, the receiver holds the source checkpoint itself.
    obtain ⟨callerEpoch, block, callerEpochOk, -, -⟩ := Store.getCurrentTarget_eq_ok_iff.mp targetOk
    have targetEpoch := Store.epoch_eq_of_getCurrentTarget callerEpochOk targetOk
    have inHorizon : lw.st.state.justifiedCheckpoint.epoch ≤ horizon :=
      UInt64.le_trans (targetEpoch ▸ notLate)
        (bounded u n lu tu callerKnown callerClock callBound callerEpoch callerEpochOk)
    rw [justified_eq_observed_direct ctx selected calls callerClock callBound receiverKnown
      receiverClock receiveBound sameEpoch inHorizon]
    exact getCheckpointBlock_of_aboveParent_direct x ctx.anchored ctx.anchorSlot ctx.positive
      callerKnown receiverKnown callerClock receiverClock callBound receiveBound onChain
      receiverParent (.inr rfl)
  by_cases isTarget : lw.st.state.justifiedCheckpoint = target
  · -- The call's current target reads the source through the caller's head chain.
    obtain ⟨justifiedBlock, justifiedHeld⟩ :=
      Store.held_of_isAncestor (Store.isAncestor_getHead receiverHeadOk)
    rw [isTarget] at justifiedHeld ordered ⊢
    exact getCheckpointBlock_of_currentTarget_direct x ctx.anchored ctx.anchorSlot callerKnown
      receiverKnown callerClock receiverClock callBound receiveBound onChain callerParent descends
      targetOk ordered justifiedHeld
  · -- Any other justified checkpoint of those epochs reads the source by the assumption.
    have after' : after.currentEpochObservedJustifiedCheckpoint.epoch <
        lw.st.state.justifiedCheckpoint.epoch := by
      have le := UInt64.le_iff_toNat_le.mp ordered
      have ne : lw.st.state.justifiedCheckpoint.epoch.toNat ≠
          after.currentEpochObservedJustifiedCheckpoint.epoch.toNat :=
        fun eq => sameEpoch (UInt64.toNat_inj.mp eq)
      exact UInt64.lt_iff_toNat_lt.mpr (by omega)
    exact early tu callerClock w k lw tw receiverHead epoch receiverKnown receiverClock afterCall
      receiveBound upToDate receiverHeadOk receiverParent receiverDescends epochOk near after'
      notLate isTarget

/-! ## The facts carried from call to call -/

/-- The anchor root has the recency facts against the anchor's finalized checkpoint.

They hold in the caller's store at a step where its clock reads at most the limit. -/
private theorem anchor_recent_direct (ctx : CallsCtx x u events firstSlot limit) {n : ℕ}
    {l : Framework.RealStsMulticastMultisetLog.Local _ _ _} (known : (x.cfg n).nodes u = some l)
    {t : ℕ} (clock : (x.cfg n).clock u = some t) (bound : t ≤ limit) (E : ℕ) :
    ConfirmedCalls.Recent l.st.state E anchor.finalizedCheckpoint
      anchor.finalizedCheckpoint.root := by
  obtain ⟨anchorRoot, hashed, -, -, -, finEq, ujEq, -⟩ := getForkchoiceStore_anchor ctx.anchored
  have reached := (ctx.forward_direct n known).reachable
  have mono := anchor_unrealized_le_direct x (fun _ => rfl) n known
  rw [ujEq] at mono
  have mono := UInt64.le_iff_toNat_le.mp mono
  dsimp only at mono
  rw [finEq]
  intro be beOk rec
  obtain rfl := ConfirmedCalls.anchor_epoch reached ctx.anchorSlot hashed beOk
  obtain ⟨key, keyHash, aFound⟩ := reached.anchor_known
  obtain rfl : key = anchorRoot := Except.ok.inj (keyHash.symm.trans hashed)
  dsimp only
  exact ⟨by omega, by omega, reached.getCheckpointBlock_anchor ctx.anchorSlot
    ctx.anchorBoundary (ctx.absent u n l t known clock bound) aFound hashed⟩

/-- A finalized start within one epoch of the call is the anchor root.

That is in the run's first epoch, where the observed checkpoint is the anchor's. -/
private theorem finalized_recent_direct (ctx : CallsCtx x u events firstSlot limit) {n : ℕ}
    {l : Framework.RealStsMulticastMultisetLog.Local _ _ _} (known : (x.cfg n).nodes u = some l)
    {t : ℕ} (clock : (x.cfg n).clock u = some t) (bound : t ≤ limit) {slot : Slot}
    (slotOk : l.st.state.getCurrentSlot config = .ok slot) {E E0 : ℕ}
    (hE : (computeEpochAtSlot preset slot).toNat = E)
    (before : (getCurrentEpoch anchorState).toNat < E0) (first : E0 ≤ E)
    {c : Checkpoint} (cAnchor : E = E0 → c = anchor.finalizedCheckpoint) :
    ConfirmedCalls.Recent l.st.state E c l.st.state.finalizedCheckpoint.root := by
  have forward := ctx.forward_direct n known
  have reached := forward.reachable
  have nonzero := anchorState_hash_nonzero_direct ctx.anchored ctx.roots known clock bound
  have epochOk : l.st.state.getCurrentStoreEpoch config =
      .ok (computeEpochAtSlot preset slot) := by
    simp [Store.getCurrentStoreEpoch, slotOk, bind, Except.bind, pure, Except.pure]
  obtain ⟨anchorRoot, hashed, -, -, -, finEq, -, -⟩ := getForkchoiceStore_anchor ctx.anchored
  intro be beOk rec
  by_cases same : l.st.state.finalizedCheckpoint = anchor.finalizedCheckpoint
  swap
  · -- Another finalized checkpoint is at least two epochs old, too old to be recent.
    exfalso
    obtain ⟨be', read, below, lag⟩ := forward.finalized_epoch_add_two_le ctx.anchored ctx.sound
      (UInt64.le_of_eq ctx.anchorSlot) ctx.slots ctx.positive ctx.window nonzero same epochOk
    obtain rfl := Except.ok.inj (beOk.symm.trans read)
    omega
  · rw [same] at beOk ⊢
    have beEq := ConfirmedCalls.anchor_epoch reached ctx.anchorSlot hashed
      (by rw [finEq] at beOk; exact beOk)
    subst beEq
    rw [cAnchor (by omega)]
    exact anchor_recent_direct ctx known clock bound E _ beOk rec

/-- The facts carried from call `j` at step `m` to the next call.

The observed checkpoint is before the call's epoch, and is the anchor's in the run's first epoch.

The confirmed root has the recency facts in the caller's store at the step, where it is known. -/
private def Facts
    (x : Framework.RealStsMulticastMultisetLog.Exec
      (honestNode config checks sources anchorState anchorBlock assignment genesisTimeMs anchor))
    (u : ValidatorIndex) (f j m : ℕ) (after : FastConfirmationStore) : Prop :=
  after.currentEpochObservedJustifiedCheckpoint.epoch.toNat + 1 ≤
      (f + j) / preset.SLOTS_PER_EPOCH.toNat ∧
    ((f + j) / preset.SLOTS_PER_EPOCH.toNat = f / preset.SLOTS_PER_EPOCH.toNat →
      after.currentEpochObservedJustifiedCheckpoint = anchor.finalizedCheckpoint) ∧
    ∀ l, (x.cfg m).nodes u = some l →
      ConfirmedCalls.Recent l.st.state ((f + j) / preset.SLOTS_PER_EPOCH.toNat)
        after.currentEpochObservedJustifiedCheckpoint after.confirmedRoot

/-- One call: from the facts of the call before it, the facts of the call's observed checkpoint.

Every start that the call may select, kept, finalized or observed, has the recency facts. -/
private theorem start_recent_direct (ctx : CallsCtx x u events firstSlot limit) {i n : ℕ}
    {fcr after : FastConfirmationStore}
    (calls : CallAt x u optimistic events (getFastConfirmationStore anchor) i n fcr after)
    {l : Framework.RealStsMulticastMultisetLog.Local _ _ _} (known : (x.cfg n).nodes u = some l)
    {t : ℕ} (clock : (x.cfg n).clock u = some t) (bound : t ≤ limit)
    (prev : ∀ j, i = j + 1 → ∀ m fcr',
      CallAt x u optimistic events (getFastConfirmationStore anchor) j m fcr' fcr →
      ∀ tm, (x.cfg m).clock u = some tm → tm ≤ limit →
        Facts x u firstSlot.toNat j m fcr) :
    after.currentEpochObservedJustifiedCheckpoint.epoch.toNat + 1 ≤
        (firstSlot.toNat + i) / preset.SLOTS_PER_EPOCH.toNat ∧
      ((firstSlot.toNat + i) / preset.SLOTS_PER_EPOCH.toNat =
          firstSlot.toNat / preset.SLOTS_PER_EPOCH.toNat →
        after.currentEpochObservedJustifiedCheckpoint = anchor.finalizedCheckpoint) ∧
      ∀ (head : ForkChoiceNode) (slot : Slot) (start : Root),
        l.st.state.getHead config = .ok head →
        l.st.state.getCurrentSlot config = .ok slot →
        l.st.state.SelectsStart config (optimistic n) after fcr.confirmedRoot head.root
          slot start →
        ConfirmedCalls.Recent l.st.state ((firstSlot.toNat + i) / preset.SLOTS_PER_EPOCH.toNat)
          after.currentEpochObservedJustifiedCheckpoint start := by
  have forward := ctx.forward_direct n known
  have reached := forward.reachable
  obtain ⟨anchorRoot, hashed, -, -, -, finEq, -, -⟩ := getForkchoiceStore_anchor ctx.anchored
  have before := UInt64.lt_iff_toNat_lt.mp ctx.anchorEpochBefore
  simp only [computeEpochAtSlot, UInt64.toNat_div] at before
  obtain ⟨slotN, -, slotNOk, slotNNat, -, -⟩ := call_slot_direct ctx calls.2.1 known
  have hE : (computeEpochAtSlot preset slotN).toNat =
      (firstSlot.toNat + i) / preset.SLOTS_PER_EPOCH.toNat := by
    simp [computeEpochAtSlot, UInt64.toNat_div, slotNNat]
  have first : firstSlot.toNat / preset.SLOTS_PER_EPOCH.toNat ≤
      (firstSlot.toNat + i) / preset.SLOTS_PER_EPOCH.toNat := Nat.div_le_div_right (by omega)
  have rel : (after.currentEpochObservedJustifiedCheckpoint = anchor.finalizedCheckpoint ∧
        fcr.confirmedRoot = anchor.finalizedCheckpoint.root) ∨
      ∃ (j m : ℕ) (fcr' : FastConfirmationStore)
        (lm : Framework.RealStsMulticastMultisetLog.Local _ _ _) (tm : ℕ), i = j + 1 ∧
        CallAt x u optimistic events (getFastConfirmationStore anchor) j m fcr' fcr ∧ m < n ∧
        (x.cfg m).nodes u = some lm ∧ (x.cfg m).clock u = some tm ∧ tm ≤ limit ∧
        Facts x u firstSlot.toNat j m fcr ∧
        ((isStartSlotAtEpoch preset slotN = .ok true ∧
            after.currentEpochObservedJustifiedCheckpoint =
              lm.st.state.unrealizedJustifiedCheckpoint ∧
            (firstSlot.toNat + i) / preset.SLOTS_PER_EPOCH.toNat =
              (firstSlot.toNat + j) / preset.SLOTS_PER_EPOCH.toNat + 1) ∨
          (isStartSlotAtEpoch preset slotN = .ok false ∧
            after.currentEpochObservedJustifiedCheckpoint =
              fcr.currentEpochObservedJustifiedCheckpoint ∧
            (firstSlot.toNat + i) / preset.SLOTS_PER_EPOCH.toNat =
              (firstSlot.toNat + j) / preset.SLOTS_PER_EPOCH.toNat)) := by
    cases i with
    | zero =>
      obtain ⟨rfl, cEq⟩ := call_zero_direct ctx.long calls
      exact .inl ⟨cEq, rfl⟩
    | succ j =>
      obtain ⟨m, fcr', prevCall, mn, lm, ln, tm, tn, slot', knownM, knownN, clockM, clockN, tlt,
        slot'Ok, -, cases'⟩ := call_succ_direct ctx calls
      obtain rfl : ln = l := Option.some.inj (knownN.symm.trans known)
      obtain rfl : tn = t := Option.some.inj (clockN.symm.trans clock)
      obtain rfl : slotN = slot' := Except.ok.inj (slotNOk.symm.trans slot'Ok)
      have facts := prev j rfl m fcr' prevCall tm clockM (by omega)
      refine .inr ⟨j, m, fcr', lm, tm, rfl, prevCall, mn, knownM, clockM, by omega, facts, ?_⟩
      have succ : (firstSlot.toNat + j + 1) / preset.SLOTS_PER_EPOCH.toNat =
          (firstSlot.toNat + j) / preset.SLOTS_PER_EPOCH.toNat +
            if (firstSlot.toNat + j + 1) % preset.SLOTS_PER_EPOCH.toNat = 0 then 1 else 0 := by
        rw [Nat.succ_div]
        simp [Nat.dvd_iff_mod_eq_zero]
      rw [← Nat.add_assoc]
      rcases cases' with ⟨st, cEq⟩ | ⟨st, cEq⟩
      · have st' := st
        rw [isStartSlotAtEpoch_eq, Except.ok.injEq, decide_eq_true_eq, slotNNat,
          ← Nat.add_assoc] at st'
        simp only [st', ↓reduceIte] at succ
        exact .inl ⟨st, cEq, succ⟩
      · have st' := st
        rw [isStartSlotAtEpoch_eq, Except.ok.injEq, decide_eq_false_iff_not, slotNNat,
          ← Nat.add_assoc] at st'
        simp only [st', ↓reduceIte, Nat.add_zero] at succ
        exact .inr ⟨st, cEq, succ⟩
  have cFacts : after.currentEpochObservedJustifiedCheckpoint.epoch.toNat + 1 ≤
        (firstSlot.toNat + i) / preset.SLOTS_PER_EPOCH.toNat ∧
      ((firstSlot.toNat + i) / preset.SLOTS_PER_EPOCH.toNat =
          firstSlot.toNat / preset.SLOTS_PER_EPOCH.toNat →
        after.currentEpochObservedJustifiedCheckpoint = anchor.finalizedCheckpoint) := by
    rcases rel with ⟨cEq, -⟩ |
        ⟨j, m, fcr', lm, tm, rfl, prevCall, mn, knownM, -, -, ⟨cb, ca, -⟩, ⟨-, cEq, eEq⟩ |
          ⟨-, cEq, eEq⟩⟩
    · rw [cEq, finEq]
      exact ⟨by dsimp only; omega, fun _ => rfl⟩
    · obtain ⟨slotM, -, slotMOk, slotMNat, -, -⟩ := call_slot_direct ctx prevCall.2.1 knownM
      have epochM : lm.st.state.getCurrentStoreEpoch config =
          .ok (computeEpochAtSlot preset slotM) := by
        simp [Store.getCurrentStoreEpoch, slotMOk, bind, Except.bind, pure, Except.pure]
      have le := UInt64.le_iff_toNat_le.mp ((ctx.forward_direct m knownM).justified_epoch_le_current
        ctx.sound ctx.slots (UInt64.le_of_eq ctx.anchorSlot) epochM).2
      simp only [computeEpochAtSlot, UInt64.toNat_div, slotMNat] at le
      have firstJ : firstSlot.toNat / preset.SLOTS_PER_EPOCH.toNat ≤
          (firstSlot.toNat + j) / preset.SLOTS_PER_EPOCH.toNat := Nat.div_le_div_right (by omega)
      rw [cEq]
      exact ⟨by omega, fun h => absurd h (by omega)⟩
    · rw [cEq]
      exact ⟨by omega, fun h => ca (by omega)⟩
  refine ⟨cFacts.1, cFacts.2, ?_⟩
  intro head slot start headOk slotOk selects
  obtain rfl : slotN = slot := Except.ok.inj (slotNOk.symm.trans slotOk)
  rcases selects.eq_or with ⟨rfl, -, safe⟩ | rfl | ⟨rfl, atStart, -, ujHead⟩
  · -- The kept root: the previous call's facts, carried by the unrealized order and the blocks.
    rcases rel with ⟨cEq, rootEq⟩ |
        ⟨j, m, fcr', lm, tm, rfl, prevCall, mn, knownM, clockM, mb, ⟨-, -, recJ⟩, rest⟩
    · rw [rootEq, cEq]
      exact anchor_recent_direct ctx known clock bound _
    · intro be beOk rec
      have reachedM := (ctx.forward_direct m knownM).reachable
      obtain ⟨lm', knownM', calledM⟩ := known_of_callAt prevCall
      rw [show lm' = lm from Option.some.inj (knownM'.symm.trans knownM)] at calledM
      obtain ⟨be', beOk'⟩ := ConfirmedCalls.root_known reachedM ctx.sound ctx.anchorSlot
        ctx.positive ctx.window
        (anchorState_hash_nonzero_direct ctx.anchored ctx.roots knownM clockM mb) calledM
      obtain rfl : be = be' :=
        Except.ok.inj (beOk.symm.trans (getBlockEpoch_of_le_direct x mn.le knownM known beOk'))
      have mono := UInt64.le_iff_toNat_le.mp
        (unrealizedJustified_epoch_le_of_le_direct x u mn.le knownM known)
      rcases rest with ⟨st, cEq, eEq⟩ | ⟨st, cEq, eEq⟩
      · obtain ⟨Q, -, -⟩ := recJ lm knownM be beOk' (by omega)
        have T := ConfirmedCalls.chainSafe_read (safe st)
        rw [cEq] at T ⊢
        exact ⟨by omega, by omega, T⟩
      · obtain ⟨Q, R, T⟩ := recJ lm knownM be beOk' (by omega)
        rw [cEq]
        exact ⟨by omega, by omega,
          Store.getCheckpointBlock_of_blocks
            (fun found => blocks_of_le_direct x mn.le knownM known found) T⟩
  · -- The finalized root.
    exact finalized_recent_direct ctx known clock bound slotNOk hE before first cFacts.2
  · -- The observed root: its checkpoint is the head's unrealized justification.
    rcases rel with ⟨cEq, -⟩ |
        ⟨j, m, fcr', lm, tm, rfl, prevCall, mn, knownM, clockM, mb, -, ⟨-, cEq, eEq⟩ |
          ⟨st, -, -⟩⟩
    · rw [cEq]
      exact anchor_recent_direct ctx known clock bound _
    · have reachedM := (ctx.forward_direct m knownM).reachable
      rcases reachedM.checkpoints_known ctx.sound (UInt64.le_of_eq ctx.anchorSlot) ctx.positive
          ctx.window (checkpoint := lm.st.state.unrealizedJustifiedCheckpoint)
          (by simp) with ⟨epochEq, hash, -⟩ | ⟨lt, -⟩ | zero
      · have rootEq := Except.ok.inj (hash.symm.trans hashed)
        have same : after.currentEpochObservedJustifiedCheckpoint = anchor.finalizedCheckpoint :=
          calc after.currentEpochObservedJustifiedCheckpoint
              = ⟨lm.st.state.unrealizedJustifiedCheckpoint.epoch,
                  lm.st.state.unrealizedJustifiedCheckpoint.root⟩ := by rw [cEq]
            _ = anchor.finalizedCheckpoint := by rw [epochEq, rootEq, finEq]
        rw [same]
        exact anchor_recent_direct ctx known clock bound _
      · rw [← cEq] at lt
        intro be beOk rec
        rcases reached.getCheckpointBlock_of_unrealizedJustification ctx.sound
            (UInt64.le_of_eq ctx.anchorSlot) ctx.positive ctx.window
            (Store.unrealizedJustification_found ujHead) lt with
          ⟨read, -⟩ | zero
        · obtain ⟨b, bFound, bLe, self⟩ :=
            Store.getCheckpointBlock_self ctx.positive read
          obtain ⟨b', bFound', rfl⟩ := ConfirmedCalls.found_of_blockEpoch beOk
          obtain rfl : b' = b := Option.some.inj (bFound'.symm.trans bFound)
          have := UInt64.le_iff_toNat_le.mp (forward.unrealizedJustification_epoch_le ctx.sound
            ctx.positive ctx.slots (Store.unrealizedJustification_found ujHead))
          exact ⟨by omega, by omega, self⟩
        · exact absurd zero
            (anchorState_hash_nonzero_direct ctx.anchored ctx.roots known clock bound)
      · exact absurd zero
          (anchorState_hash_nonzero_direct ctx.anchored ctx.roots knownM clockM mb)
    · exact absurd (atStart.symm.trans st) (by simp)

/-- One call keeps the facts. -/
private theorem facts_step_direct (ctx : CallsCtx x u events firstSlot limit) {i n : ℕ}
    {fcr after : FastConfirmationStore}
    (calls : CallAt x u optimistic events (getFastConfirmationStore anchor) i n fcr after)
    {t : ℕ} (clock : (x.cfg n).clock u = some t) (bound : t ≤ limit)
    (prev : ∀ j, i = j + 1 → ∀ m fcr',
      CallAt x u optimistic events (getFastConfirmationStore anchor) j m fcr' fcr →
      ∀ tm, (x.cfg m).clock u = some tm → tm ≤ limit →
        Facts x u firstSlot.toNat j m fcr) :
    Facts x u firstSlot.toNat i n after := by
  obtain ⟨l, known, called⟩ := known_of_callAt calls
  obtain ⟨cb, ca, startRec⟩ := start_recent_direct ctx calls known clock bound prev
  refine ⟨cb, ca, fun l' known' => ?_⟩
  obtain rfl : l' = l := Option.some.inj (known'.symm.trans known)
  obtain ⟨head, slot, start, headOk, slotOk, selects, result⟩ :=
    Store.onFastConfirmation_checked called
  have startFacts := startRec head slot start headOk slotOk selects
  obtain ⟨slotN, -, slotNOk, slotNNat, -, -⟩ := call_slot_direct ctx calls.2.1 known
  obtain rfl : slotN = slot := Except.ok.inj (slotNOk.symm.trans slotOk)
  have hE : (computeEpochAtSlot preset slotN).toNat =
      (firstSlot.toNat + i) / preset.SLOTS_PER_EPOCH.toNat := by
    simp [computeEpochAtSlot, UInt64.toNat_div, slotNNat]
  rcases result with same | ⟨-, checked, source, chain, later, -, walked, confirmed⟩
  · rw [same]
    exact startFacts
  · exact ConfirmedCalls.root_recent (ctx.forward_direct n known) ctx.sound ctx.positive ctx.slots
      (UInt64.le_of_eq ctx.anchorSlot) slotOk hE cb startFacts checked walked
      (confirmed _ (by simp))

/-- Every call at a step where the caller's clock reads at most the limit has the facts. -/
private theorem facts_direct (ctx : CallsCtx x u events firstSlot limit) :
    ∀ i n fcr after,
      CallAt x u optimistic events (getFastConfirmationStore anchor) i n fcr after →
      ∀ t, (x.cfg n).clock u = some t → t ≤ limit → Facts x u firstSlot.toNat i n after := by
  intro i
  induction i with
  | zero =>
    intro n fcr after calls t clock bound
    exact facts_step_direct ctx calls clock bound (fun j h => absurd h (by omega))
  | succ j ih =>
    intro n fcr after calls t clock bound
    refine facts_step_direct ctx calls clock bound (fun j' h m fcr' c tm cm b => ?_)
    obtain rfl : j' = j := by omega
    exact ih m fcr' fcr c tm cm b

/-! ## The source of a call and the current target of a caller's store -/

/-- The balance source of a call is on the chain of each walked member's parent.

The source is the call's observed checkpoint, and the walk is the accepted one.

Each step of the list reads the caller's clock at a slot start, and the call's at most the limit. -/
theorem sourceOnParentChain_of_walk_direct
    (anchored : getForkchoiceStore config anchorState anchorBlock = .ok anchor)
    (sound : Invariant anchorState) (anchorSlot : anchorBlock.slot = anchorState.slot)
    (anchorBoundary : isStartSlotAtEpoch preset anchorBlock.slot = .ok true)
    (slots : 0 < config.SLOT_DURATION_MS) (positive : 0 < preset.SLOTS_PER_EPOCH.toNat)
    (long : 1 < preset.SLOTS_PER_EPOCH)
    (window : 2 * preset.SLOTS_PER_EPOCH.toNat ≤ preset.SLOTS_PER_HISTORICAL_ROOT.toNat)
    (roots : HeldBlockStateRootsNonzero x limit) (absent : AnchorParentAbsent x limit)
    (anchorEpochBefore : getCurrentEpoch anchorState < computeEpochAtSlot preset firstSlot)
    (atSlots : ∀ i n l, events[i]? = some n → (x.cfg n).nodes u = some l → ∃ slot begin,
      l.st.state.getCurrentSlot config = .ok slot ∧
      slot.toNat = firstSlot.toNat + i ∧
      computeTimeAtSlotMs config genesisTimeMs slot = .ok begin ∧
      (x.cfg n).clock u = some begin.toNat)
    {i n : ℕ} {fcr after : FastConfirmationStore}
    (calls : CallAt x u optimistic events (getFastConfirmationStore anchor) i n fcr after)
    {ln : Framework.RealStsMulticastMultisetLog.Local _ _ _}
    (callerKnown : (x.cfg n).nodes u = some ln) {tn : ℕ}
    (callerClock : (x.cfg n).clock u = some tn) (nBound : tn ≤ limit)
    {head : ForkChoiceNode} {slot : Slot} {startRoot : Root} {chain later : List Root}
    (headOk : ln.st.state.getHead config = .ok head)
    (slotOk : ln.st.state.getCurrentSlot config = .ok slot)
    (selects : ln.st.state.SelectsStart config (optimistic n) after fcr.confirmedRoot
      head.root slot startRoot)
    (checked : ln.st.state.FastConfirmationChecked config after head.root startRoot
      after.confirmedRoot)
    (walked : ln.st.state.getAncestorRoots head.root startRoot =
      .ok (chain ++ after.confirmedRoot :: later)) :
    ∀ member ∈ chain ++ [after.confirmedRoot], ∀ (block parent : BeaconBlock preset fork),
      ln.st.state.block member = .ok block →
      ln.st.state.block block.parentRoot = .ok parent →
      SourceOnParentChain ln.st.state after.currentEpochObservedJustifiedCheckpoint
        block.parentRoot parent := by
  have ctx : CallsCtx x u events firstSlot limit :=
    ⟨anchored, sound, anchorSlot, anchorBoundary, slots, positive, long, window, roots, absent,
      anchorEpochBefore, atSlots⟩
  obtain ⟨below, -, startRec⟩ := start_recent_direct ctx calls callerKnown callerClock nBound
    (fun j _ m fcr' c tm cm b => facts_direct ctx j m fcr' fcr c tm cm b)
  obtain ⟨slotN, -, slotNOk, slotNNat, -, -⟩ := call_slot_direct ctx calls.2.1 callerKnown
  obtain rfl : slotN = slot := Except.ok.inj (slotNOk.symm.trans slotOk)
  have hE : (computeEpochAtSlot preset slotN).toNat =
      (firstSlot.toNat + i) / preset.SLOTS_PER_EPOCH.toNat := by
    simp [computeEpochAtSlot, UInt64.toNat_div, slotNNat]
  intro member mem block parent blockOk parentOk
  exact ConfirmedCalls.parent_source (ctx.forward_direct n callerKnown) slots
    (UInt64.le_of_eq anchorSlot) slotNOk hE below
    (startRec head slotN startRoot headOk slotNOk selects) checked walked mem blockOk parentOk

/-- The current target of a held head in a caller's store at a step of the list can be computed.

The caller's clock reads at most the limit there, and the store is known there.

The only held block with an unknown parent is the anchor, before the call's epoch. -/
private theorem currentTarget_exists_direct (ctx : CallsCtx x u events firstSlot limit)
    {i n : ℕ} (event : events[i]? = some n)
    {l : Framework.RealStsMulticastMultisetLog.Local _ _ _} (known : (x.cfg n).nodes u = some l)
    {t : ℕ} (clock : (x.cfg n).clock u = some t) (bound : t ≤ limit) {head : Root}
    {headBlock : BeaconBlock preset fork}
    (headHeld : l.st.state.blocks[head]? = some headBlock) :
    ∃ target, l.st.state.getCurrentTarget config head = .ok target := by
  obtain ⟨slot, -, slotOk, slotEq, -, -⟩ := ctx.atSlots i n l event known
  have reached := (ctx.forward_direct n known).reachable
  have anchorLe : anchorBlock.slot ≤ anchorState.slot := UInt64.le_of_eq ctx.anchorSlot
  have lower := reached.parentsBelow anchorLe (ctx.absent u n l t known clock bound)
  obtain ⟨_, -, anchorFound⟩ := reached.anchor_known
  have startOk := computeStartSlotAtEpoch_computeEpochAtSlot (preset := preset) slot
  -- The anchor's slot is before the start of the call's epoch.
  have anchorBefore :
      anchorBlock.slot ≤ slot / preset.SLOTS_PER_EPOCH * preset.SLOTS_PER_EPOCH := by
    have value := (computeStartSlotAtEpoch_ok_iff.mp startOk).2
    have before := UInt64.lt_iff_toNat_lt.mp ctx.anchorEpochBefore
    simp only [getCurrentEpoch, computeEpochAtSlot, UInt64.toNat_div] at before value
    have later : firstSlot.toNat / preset.SLOTS_PER_EPOCH.toNat ≤
        slot.toNat / preset.SLOTS_PER_EPOCH.toNat := Nat.div_le_div_right (by omega)
    have succ := Nat.lt_mul_div_succ anchorState.slot.toNat ctx.positive
    have grow := Nat.mul_le_mul_left preset.SLOTS_PER_EPOCH.toNat
      (show anchorState.slot.toNat / preset.SLOTS_PER_EPOCH.toNat + 1 ≤
        slot.toNat / preset.SLOTS_PER_EPOCH.toNat by omega)
    rw [UInt64.le_iff_toNat_le, value, ctx.anchorSlot, Nat.mul_comm]
    omega
  obtain ⟨ancestor, walk⟩ := Store.getAncestor_ok_of_orphans_le lower
    (fun _ _ held orphan => UInt64.le_trans (reached.orphans_le anchorLe held orphan anchorFound)
      anchorBefore) (node := ⟨head, .pending⟩) headHeld
  have epochOk : l.st.state.getCurrentStoreEpoch config =
      .ok (computeEpochAtSlot preset slot) := by
    simp [Store.getCurrentStoreEpoch, slotOk, bind, Except.bind, pure, Except.pure]
  refine ⟨_, Store.getCurrentTarget_eq_ok_iff.mpr ⟨_, ancestor.root, epochOk, ?_, rfl⟩⟩
  simp [Store.getCheckpointBlock, startOk, walk, Except.mapError, bind, Except.bind, pure,
    Except.pure]

end EthLib.Consensus.Models.Network.Direct
