module

public import EthLib.Consensus.Proofs.ForkChoice.RstsDirectDelivery
public import EthLib.Consensus.Proofs.ForkChoice.RstsDirectDuties
public import EthLib.Consensus.Proofs.ForkChoice.RstsDirectViews
import EthLib.Consensus.Proofs.HonestAggregation
import EthLib.Consensus.Proofs.ForkChoice.BlockRuns
import EthLib.Consensus.Proofs.ForkChoice.Checkpoints
import EthLib.Consensus.Proofs.ForkChoice.StoreEntries
import all EthLib.Consensus.Proofs.ForkChoice.HonestProposal

/-!
# Proofs: the delivery of blocks and payloads that honest validators hold, on rsts runs

A block or a payload envelope that an honest validator holds reaches a later honest receiver.

The holder's step and the receiver's step are read at their real times, a delay apart.

The delay is the relay's bound plus the network's, from the global stabilization time on.

The receiver is read at a tick of its own, after its restarts by the catch-up bound.

Its state and clock are read right after that tick.
-/

@[expose] public section

namespace EthLib.Consensus.Models.Network.Direct

open Base Uint64 Models Serialization.Ssz

variable {preset : Preset} {fork : Fork}

/-! ## A clock reading against a later tick -/

section Generic

variable {ν μ σ κ : Type} [DecidableEq ν] [DecidableEq μ] {P : Protocol ν μ σ κ} {start : ν → σ}

open Framework.RealStsMulticastMultisetLog in
/-- With one shared clock, a reading is at most a tick's reading when its step's time is no later.

The time compared is the real time of the reading's step and the real time after the tick. -/
theorem clock_le_of_stamp_le (x : Exec (P.toRsts start)) (hclock : ClockAtTime x.toObservedRun)
    (hacts : ActsWithinSkew 0 x.toObservedRun) {i k : ℕ} {v u : ν} {ti tu : ℕ}
    (hi : (x.cfg i).clock v = some ti) (acts : x.lbl k = .tick u)
    (hu : (x.cfg k).clock u = some tu) (le : x.stamp i ≤ x.stamp (k + 1)) : ti ≤ tu := by
  have reading := clock_le_stamp x hclock hi
  have ticked := (tick_at_real_time x hclock hacts hu acts).1
  exact_mod_cast (show (ti : ℝ) ≤ tu by linarith)

open Framework.RealStsMulticastMultisetLog in
/-- A tick keeps the node's state, moves its store, or adds a message it sends to its record.

The node is read right before the tick and right after it. -/
theorem tick_cases (x : Exec (P.toRsts start))
    {n : ℕ} {u : ν} (tick : x.lbl n = .tick u)
    {l l' : Local ν μ (RstsState σ μ)} {t : ℕ}
    (known : (x.cfg n).nodes u = some l) (clock : (x.cfg n).clock u = some t)
    (after : (x.cfg (n + 1)).nodes u = some l') :
    l'.st = l.st ∨
      (∃ s', P.Moves u t l.st.view l.st.state s' ∧ l'.st = ⟨s', l.st.view⟩) ∨
      ∃ m, P.Sends u t l.st.view l.st.state m ∧ l'.st = ⟨l.st.state, insert m l.st.view⟩ := by
  have hstep := x.step n
  rw [tick] at hstep
  obtain ⟨-, l₀, t₀, res, hl, ht, hres, hc⟩ := hstep
  have hl : (x.cfg n).nodes u = some l₀ := hl
  rw [known] at hl
  cases hl
  have ht : (x.cfg n).clock u = some t₀ := ht
  rw [clock] at ht
  cases ht
  have hc : x.cfg (n + 1) = applyNodeStepResult (P.toRsts start) u res (x.cfg n) := hc
  rw [hc] at after
  rcases hres with rfl | ⟨s', moved, rfl⟩ | ⟨m, hm, rfl⟩
  · rw [applyNodeStepResult_nil _ _ _ _ l known] at after
    have after : (if u = u then some (⟨l.st, (P.toRsts start).persist l.st⟩ :
        Local ν μ (RstsState σ μ)) else (x.cfg n).nodes u) = some l' := after
    simp only [↓reduceIte, Option.some.injEq] at after
    subst after
    exact .inl rfl
  · rw [applyNodeStepResult_nil _ _ _ _ l known] at after
    have after : (if u = u then some (⟨⟨s', l.st.view⟩, (P.toRsts start).persist ⟨s', l.st.view⟩⟩ :
        Local ν μ (RstsState σ μ)) else (x.cfg n).nodes u) = some l' := after
    simp only [↓reduceIte, Option.some.injEq] at after
    subst after
    exact .inr (.inl ⟨s', moved, rfl⟩)
  · rw [applyNodeStepResult_send _ _ _ _ _ l known] at after
    have after : (if u = u then some (⟨⟨l.st.state, insert m l.st.view⟩,
        (P.toRsts start).persist ⟨l.st.state, insert m l.st.view⟩⟩ : Local ν μ (RstsState σ μ))
        else (x.cfg n).nodes u) = some l' := after
    simp only [↓reduceIte, Option.some.injEq] at after
    subst after
    exact .inr (.inr ⟨m, hm, rfl⟩)

end Generic

variable {config : Config} {checks : SignatureChecks} {sources : BlockSources preset fork}
  {anchorState : BeaconState preset fork} {anchorBlock : BeaconBlock preset fork}
  {assignment : Assignment preset} {genesisTimeMs : UInt64} {anchor : Store preset fork}

/-! ## Blocks -/

open Framework.RealStsMulticastMultisetLog in
/-- A delivery bound gives the same bound from an earlier step of the holder. -/
theorem late_of_le
    (x : Exec (honestNode config checks sources anchorState anchorBlock assignment genesisTimeMs
      anchor)) {GST : ℕ} {d : ℝ} {i n k : ℕ} (le : i ≤ n)
    (late : max (x.stamp (n + 1)) (GST : ℝ) + d ≤ x.stamp (k + 1)) :
    max (x.stamp (i + 1)) (GST : ℝ) + d ≤ x.stamp (k + 1) := by
  have := x.stamp_mono (Nat.succ_le_succ le)
  have := max_le_max_right (GST : ℝ) this
  linarith

open Framework.RealStsMulticastMultisetLog in
/-- A delivery bound gives that the holder's step is no later in real time than the receiver's. -/
theorem stamp_le_of_late
    (x : Exec (honestNode config checks sources anchorState anchorBlock assignment genesisTimeMs
      anchor)) {GST ΔR Δ : ℕ} {i n k : ℕ} (le : i ≤ n + 1)
    (late : max (x.stamp (n + 1)) (GST : ℝ) + (ΔR + Δ) ≤ x.stamp (k + 1)) :
    x.stamp i ≤ x.stamp (k + 1) := by
  have := x.stamp_mono le
  have := le_max_left (x.stamp (n + 1)) (GST : ℝ)
  have : (0 : ℝ) ≤ ΔR + Δ := by positivity
  linarith

/-- A move of the store with a record is a move with any larger record. -/
theorem handles_mono_view {time : ℕ} {view view' : Set (Message preset fork)}
    {store after : Store preset fork} (sub : view ⊆ view')
    (h : Handles config checks sources time view store after) :
    Handles config checks sources time view' store after := by
  cases h with
  | tick a b c => exact .tick a b c
  | block m ok => exact .block (sub m) ok
  | blockAttestation m r c a ok => exact .blockAttestation (sub m) r c a ok
  | blockAttesterSlashing m r c a ok => exact .blockAttesterSlashing (sub m) r c a ok
  | attestation m ok => exact .attestation (sub m) ok
  | attesterSlashing m ok => exact .attesterSlashing (sub m) ok
  | payloadAttestation m ok => exact .payloadAttestation (sub m) ok
  | envelope m ok => exact .envelope (sub m) ok
  | inclusionList m ok => exact .inclusionList (sub m) ok

/-- Up to date with a record is up to date with any smaller record: a larger record asks more. -/
theorem upToDate_anti_view {time : ℕ} {view view' : Set (Message preset fork)}
    {store : Store preset fork} (sub : view ⊆ view')
    (up : UpToDate config checks sources time view' store) :
    UpToDate config checks sources time view store :=
  ⟨up.1, fun after h => up.2 after (handles_mono_view sub h)⟩

open Framework.RealStsMulticastMultisetLog in
/-- A tick of a store up to date with its record keeps the store.

So the store right after the tick is up to date with the record right before it. -/
theorem store_upToDate_with_record_before_of_before_direct
    (x : Exec (honestNode config checks sources anchorState anchorBlock assignment genesisTimeMs
      anchor))
    {u : ValidatorIndex} {n : ℕ} (callerTick : x.lbl n = .tick u) {lu₀ lu : Local _ _ _}
    (callerBefore : (x.cfg n).nodes u = some lu₀) {tu : ℕ}
    (callerClockBefore : (x.cfg n).clock u = some tu)
    (callUpToDate : UpToDate config checks sources tu lu₀.st.view lu₀.st.state)
    (callerKnown : (x.cfg (n + 1)).nodes u = some lu) :
    UpToDate config checks sources tu lu₀.st.view lu.st.state := by
  rcases tick_cases x callerTick callerBefore callerClockBefore callerKnown with same |
      ⟨s', moved, eq⟩ | ⟨m, -, eq⟩
  · rw [same]
    exact callUpToDate
  · rw [eq, callUpToDate.2 s' moved]
    exact callUpToDate
  · rw [eq]
    exact callUpToDate

open Framework.RealStsMulticastMultisetLog in
/-- A store up to date with its record after a tick is up to date with its record before it.

The record before the tick is part of the record after it. -/
theorem store_upToDate_with_record_before_of_after_direct
    (x : Exec (honestNode config checks sources anchorState anchorBlock assignment genesisTimeMs
      anchor))
    {u : ValidatorIndex} {n : ℕ} {lu₀ lu : Local _ _ _}
    (callerBefore : (x.cfg n).nodes u = some lu₀) {tu : ℕ}
    (callerKnown : (x.cfg (n + 1)).nodes u = some lu)
    (upToDateAfter : UpToDate config checks sources tu lu.st.view lu.st.state) :
    UpToDate config checks sources tu lu₀.st.view lu.st.state :=
  upToDate_anti_view (view_mono_of_nodes x (Nat.le_succ n) callerBefore callerKnown)
    upToDateAfter

open Framework.RealStsMulticastMultisetLog in
/-- A tick reads a node known right before it. -/
theorem known_before_tick_direct
    (x : Exec (honestNode config checks sources anchorState anchorBlock assignment genesisTimeMs
      anchor))
    {u : ValidatorIndex} {n : ℕ} (callerTick : x.lbl n = .tick u) :
    ∃ l, (x.cfg n).nodes u = some l := by
  have hstep := x.step n
  rw [callerTick] at hstep
  obtain ⟨-, l₀, -, -, hl, -⟩ := hstep
  exact ⟨l₀, hl⟩

open Framework.RealStsMulticastMultisetLog in
/-- A store right after a tick, up to date with the record right before it, is fully up to date at
one of the two steps.

Either the tick kept the record, and the store is up to date with it right after the tick.

Or the tick kept the store, which is up to date with the record right before the tick. -/
theorem upToDate_after_or_before_direct
    (x : Exec (honestNode config checks sources anchorState anchorBlock assignment genesisTimeMs
      anchor))
    {u : ValidatorIndex} {n : ℕ} (callerTick : x.lbl n = .tick u) {lu₀ lu : Local _ _ _}
    (callerBefore : (x.cfg n).nodes u = some lu₀)
    (callerKnown : (x.cfg (n + 1)).nodes u = some lu) {tu : ℕ}
    (callerClock : (x.cfg (n + 1)).clock u = some tu)
    (callerUpToDate : UpToDate config checks sources tu lu₀.st.view lu.st.state) :
    (lu.st.view = lu₀.st.view ∧ UpToDate config checks sources tu lu.st.view lu.st.state) ∨
      (lu.st.state = lu₀.st.state ∧ (x.cfg n).clock u = some tu ∧
        UpToDate config checks sources tu lu₀.st.view lu₀.st.state) := by
  have clockBefore : (x.cfg n).clock u = some tu :=
    ((x.step_at n).clock_eq (by rw [callerTick]; intro _; simp)
      (by rw [callerTick]; simp)).symm.trans callerClock
  rcases tick_cases x callerTick callerBefore clockBefore callerKnown with same |
      ⟨s', -, eq⟩ | ⟨m, -, eq⟩
  · have view : lu.st.view = lu₀.st.view := by rw [same]
    exact .inl ⟨view, view ▸ callerUpToDate⟩
  · have view : lu.st.view = lu₀.st.view := by rw [eq]
    exact .inl ⟨view, view ▸ callerUpToDate⟩
  · have state : lu.st.state = lu₀.st.state := by rw [eq]
    exact .inr ⟨state, clockBefore, state ▸ callerUpToDate⟩

open Framework.RealStsMulticastMultisetLog in
/-- The same as a reading: a step at the tick or right after it, with the clock after the tick.

Its store is the store right after the tick, and is up to date with its own record. -/
theorem reading_of_record_before_direct
    (x : Exec (honestNode config checks sources anchorState anchorBlock assignment genesisTimeMs
      anchor))
    {u : ValidatorIndex} {n : ℕ} (callerTick : x.lbl n = .tick u) {lu₀ lu : Local _ _ _}
    (callerBefore : (x.cfg n).nodes u = some lu₀)
    (callerKnown : (x.cfg (n + 1)).nodes u = some lu) {tu : ℕ}
    (callerClock : (x.cfg (n + 1)).clock u = some tu)
    (callerUpToDate : UpToDate config checks sources tu lu₀.st.view lu.st.state) :
    ∃ k l, n ≤ k ∧ k ≤ n + 1 ∧ (x.cfg k).nodes u = some l ∧ (x.cfg k).clock u = some tu ∧
      UpToDate config checks sources tu l.st.view l.st.state ∧ l.st.state = lu.st.state ∧
      l.st.view ⊆ lu.st.view := by
  rcases upToDate_after_or_before_direct x callerTick callerBefore callerKnown callerClock
      callerUpToDate with ⟨-, up⟩ | ⟨state, clockBefore, up⟩
  · exact ⟨n + 1, lu, Nat.le_succ n, le_rfl, callerKnown, callerClock, up, rfl, subset_rfl⟩
  · exact ⟨n, lu₀, le_rfl, Nat.le_succ n, callerBefore, clockBefore, up, state.symm,
      view_mono_of_nodes x (Nat.le_succ n) callerBefore callerKnown⟩

open Framework.RealStsMulticastMultisetLog in
/-- The run premise `BlocksAdmitted` at a receiver whose store right after its tick is up to date
with its record before it.

It is read right after the tick if the tick kept the record, at the tick if it kept the store. -/
theorem blocksAdmitted_of_record_before_direct
    (x : Exec (honestNode config checks sources anchorState anchorBlock assignment genesisTimeMs
      anchor)) {GST Δ last : ℕ} (admitted : BlocksAdmitted x GST Δ last)
    {v u : ValidatorIndex} {n k : ℕ} {lv : Local _ _ _} (senderKnown : (x.cfg n).nodes v = some lv)
    (acts : x.lbl k = .tick u) {lu₀ lu : Local _ _ _}
    (receiverBefore : (x.cfg k).nodes u = some lu₀)
    (receiverKnown : (x.cfg (k + 1)).nodes u = some lu) {tu : ℕ}
    (receiverClock : (x.cfg (k + 1)).clock u = some tu) (bounded : tu ≤ last)
    (upToDate : UpToDate config checks sources tu lu₀.st.view lu.st.state)
    {signedBlock : SignedBeaconBlock preset fork} {blockRoot : Root}
    {state : BeaconState preset fork}
    (mem : .block signedBlock ∈ lv.st.view)
    (found : lv.st.state.blocks[blockRoot]? = some signedBlock.message)
    (late : max (x.stamp (n + 1)) (GST : ℝ) + (Δ : ℝ) ≤ x.stamp (k + 1))
    (hash : SszType.hashTreeRoot signedBlock.message = .ok blockRoot)
    (validated :
      lu.st.state.validateOnBlock config checks sources signedBlock blockRoot = .ok state) :
    ∃ after, lu.st.state.onBlock config checks sources signedBlock = .ok after := by
  rcases upToDate_after_or_before_direct x acts receiverBefore receiverKnown receiverClock
      upToDate with
    ⟨-, up⟩ | ⟨same, clockBefore, up⟩
  · exact admitted v u n (k + 1) lv lu tu senderKnown receiverKnown receiverClock bounded
      signedBlock blockRoot state mem found
      (by have := x.stamp_mono (Nat.le_succ (k + 1)); linarith) up hash validated
  · rw [same] at validated ⊢
    exact admitted v u n k lv lu₀ tu senderKnown receiverBefore clockBefore bounded signedBlock
      blockRoot state mem found late up hash validated

open Framework.RealStsMulticastMultisetLog in
/-- Under delivery, relays and compatible finality, a held block reaches an agreeing receiver.

The holder's store at each step up to its own agrees with the receiver's store on shared roots.

The receiver must pass the check of the parent's payload of each block that the holder validated.

Admission uses the separate handler-success hypothesis, not delivery alone. -/
private theorem blocks_of_partiallySynchronous_core_direct
    (x : Exec (honestNode config checks sources anchorState anchorBlock assignment genesisTimeMs
      anchor)) {GST Δ ΔW ΔR last : ℕ} (pos : 0 < Δ) (delivery : Delivery x GST Δ ΔW)
    (hclock : ClockAtTime x.toObservedRun) (hacts : ActsWithinSkew 0 x.toObservedRun)
    (relays : RelaysWithin IsBlockOrEnvelope ΔR x)
    (admitted : BlocksAdmitted x GST (ΔR + Δ) last)
    (anchored : getForkchoiceStore config anchorState anchorBlock = .ok anchor)
    {v u : ValidatorIndex} {n k : ℕ} {lv lu : Local _ _ _}
    (senderKnown : (x.cfg n).nodes v = some lv)
    -- The receiver is read right after a tick, after its restarts by the catch-up bound.
    (acts : x.lbl k = .tick u) (restarts : RestartsBefore x GST ΔW k u)
    {lu₀ : Local _ _ _} (receiverBefore : (x.cfg k).nodes u = some lu₀)
    (receiverKnown : (x.cfg (k + 1)).nodes u = some lu) {tu : ℕ}
    (receiverClock : (x.cfg (k + 1)).clock u = some tu)
    (agree : ∀ i ≤ n, ∀ li : Local _ _ _, (x.cfg i).nodes v = some li →
      ∀ (r : Root) (left right : BeaconBlock preset fork),
      li.st.state.blocks[r]? = some left → lu.st.state.blocks[r]? = some right → left = right)
    (late : max (x.stamp (n + 1)) (GST : ℝ) + (ΔR + Δ) ≤ x.stamp (k + 1)) (bounded : tu ≤ last)
    -- Its store right after the tick is up to date with its record right before it.
    (upToDate : UpToDate config checks sources tu lu₀.st.view lu.st.state)
    (finalizedKnown : ∃ finalizedBlock,
      lu.st.state.blocks[lu.st.state.finalizedCheckpoint.root]? = some finalizedBlock)
    (parentPayload : ∀ i, i < n → ∀ li : Local _ _ _, (x.cfg i).nodes v = some li →
      ∀ (signed : SignedBeaconBlock preset fork) blockRoot post,
      li.st.state.validateOnBlock config checks sources signed blockRoot = .ok post →
      (∃ parent, lu.st.state.blocks[signed.message.parentRoot]? = some parent) →
      lu.st.state.validateParentPayload signed.message = .ok ())
    {root : Root} {block : BeaconBlock preset fork}
    (found : lv.st.state.blocks[root]? = some block)
    (final : lv.st.state.getCheckpointBlock root lu.st.state.finalizedCheckpoint.epoch =
      .ok lu.st.state.finalizedCheckpoint.root) :
    lu.st.state.blocks[root]? = some block ∧
      ∀ epoch checkpointRoot,
        lu.st.state.finalizedCheckpoint.epoch ≤ epoch →
        lv.st.state.getCheckpointBlock root epoch = .ok checkpointRoot →
        lu.st.state.getCheckpointBlock root epoch = .ok checkpointRoot := by
  unfold Store.getCheckpointBlock at final
  simp only [bind_ok_iff, mapError_ok_iff, pure, Except.pure, Except.ok.injEq] at final
  obtain ⟨finalSlot, finalStart, ancestor, walk, ancestorRoot⟩ := final
  have base : ∃ b, lu.st.state.blocks[ancestor.root]? = some b := by
    rw [ancestorRoot]
    exact finalizedKnown
  -- The tick keeps the receiver's clock, and the receiver is known before it.
  have receiverClock₀ : (x.cfg k).clock u = some tu :=
    ((x.step_at k).clock_eq (by rw [acts]; intro _; simp) (by rw [acts]; simp)).symm.trans
      receiverClock
  have reachedReceiver := (reachable_direct x (fun _ => Store.Reachable.anchor anchored) (k + 1) u
    lu receiverKnown).1
  have admission (r : Root) (b p : BeaconBlock preset fork)
      (bf : lv.st.state.blocks[r]? = some b)
      (pf : lv.st.state.blocks[b.parentRoot]? = some p)
      (above : finalSlot < b.slot) (_lower : p.slot < b.slot)
      (pk : lu.st.state.blocks[b.parentRoot]? = some p)
      (parentWalk : lu.st.state.getAncestor
        ⟨b.parentRoot, Store.parentPayloadStatus b p⟩ finalSlot = .ok ancestor) :
      lu.st.state.blocks[r]? = some b := by
    rcases exists_validated_of_blocks_direct x senderKnown bf with
      old | ⟨i, before, lᵢ, iKnown, sb, post, mem, msg, hash, valid⟩
    · -- A block of the start store stays in every store from the anchor.
      exact (state_invariant (P := honestForkChoice config checks sources anchorState anchorBlock
        assignment genesisTimeMs) (I := fun _ s => s.blocks[r]? = some b) (fun _ => old)
        (fun _ _ _ _ _ held moved => moved.blocks_of_found held) x (k + 1) u lu
        receiverKnown).1
    -- The block was in the holder's record before, so it was relayed and delivered.
    have memN := view_mono_of_nodes x before.le iKnown senderKnown mem
    obtain ⟨ti, iClock⟩ := clock_of_known x (q := v) (i := i) (by rw [iKnown]; simp)
    have memK := (mem_record_of_gossip x pos delivery hclock hacts relays iKnown iClock mem
        (by trivial) acts restarts (late_of_le x before.le late) receiverBefore)
    obtain ⟨pre, preFound, _, _, _⟩ := Store.validateOnBlock_ok valid
    obtain ⟨other, otherFound, _⟩ := reachedReceiver.blockStatesFromParents pk
    have states : pre = other := blockStates_eq_direct x anchored rfl rfl iKnown receiverKnown
      (agree i before.le lᵢ iKnown) preFound (msg ▸ otherFound)
    have otherPre : lu.st.state.blockStates[sb.message.parentRoot]? = some pre := by
      rw [states, msg]
      exact otherFound
    have parentCheck : lu.st.state.validateParentPayload sb.message = .ok () :=
      parentPayload i before lᵢ iKnown sb r post valid ⟨p, msg ▸ pk⟩
    obtain ⟨ti', iClock', ci⟩ := clock_bounds_direct x v i iKnown
    rw [iClock, Option.some.injEq] at iClock'
    subst ti'
    obtain ⟨tu', uClock', ck⟩ := clock_bounds_direct x u (k + 1) receiverKnown
    rw [receiverClock, Option.some.injEq] at uClock'
    subst tu'
    -- The holder's reading at its step is at most the receiver's reading at its tick.
    have time : ti ≤ tu := clock_le_of_stamp_le x hclock hacts iClock acts receiverClock₀
      (stamp_le_of_late x (Nat.le_succ_of_le before.le) late)
    have tick := upToDate.1
    have initialLe := UInt64.le_iff_toNat_le.mp ck.2.1
    have clockLe : lᵢ.st.state.timeMs ≤ lu.st.state.timeMs :=
      UInt64.le_iff_toNat_le.mpr (by have := ci.2.2; omega)
    obtain ⟨current, currentOk, notFuture⟩ := (Store.validateOnBlock_checks valid).1
    have atTime := mapError_ok_iff.mp currentOk
    rw [ci.1] at atTime
    obtain ⟨next, nextOk, increasing⟩ := exists_computeSlotAtTimeMs_of_le clockLe atTime
    have nextSlot : lu.st.state.getCurrentSlot config = .ok next := by
      unfold Store.getCurrentSlot
      rw [ck.1, nextOk]
      rfl
    have parentCheckpoint : lu.st.state.getCheckpointBlock sb.message.parentRoot
        lu.st.state.finalizedCheckpoint.epoch = .ok lu.st.state.finalizedCheckpoint.root := by
      have rootWalk := Store.getAncestor_root (store := lu.st.state)
        ⟨b.parentRoot, Store.parentPayloadStatus b p⟩ .pending finalSlot
      rw [parentWalk] at rootWalk
      unfold Store.getCheckpointBlock
      rw [msg, finalStart]
      simpa [bind, Except.bind, pure, Except.pure, Except.mapError, Functor.map, Except.map,
        ancestorRoot] using rootWalk.symm
    have validated := Store.validateOnBlock_of_parent_state valid preFound otherPre parentCheck
      nextSlot (UInt64.le_trans notFuture increasing) finalStart (msg ▸ above) parentCheckpoint
    obtain ⟨after, added⟩ := blocksAdmitted_of_record_before_direct x admitted senderKnown acts
      receiverBefore receiverKnown receiverClock bounded upToDate memN (msg ▸ bf)
      (by exact_mod_cast late) hash validated
    have fixed := upToDate.2 after (.block memK added)
    have inserted : after.blocks[r]? = some sb.message := by
      by_cases known : lu.st.state.blocks.contains r
      · have same := Store.onBlock_known (config := config) (checks := checks)
          (sources := sources) hash known
        rw [same] at added
        cases added
        obtain ⟨existing, existingFound⟩ := Option.isSome_iff_exists.mp
          (by rwa [Std.TreeMap.contains_eq_isSome_getElem?] at known)
        have eq := agree n le_rfl lv senderKnown r b existing bf existingFound
        simpa [msg, eq] using existingFound
      · exact (Store.onBlock_new hash known added).2.1
    simpa [fixed, msg] using inserted
  obtain ⟨⟨b, bf, bk⟩, agree⟩ := Store.getAncestor_of_admission
    (agree n le_rfl lv senderKnown) base admission walk
  have eq := Option.some.inj (found.symm.trans bf)
  subst b
  refine ⟨bk, ?_⟩
  intro epoch checkpointRoot higher success
  unfold Store.getCheckpointBlock at success ⊢
  simp only [bind_ok_iff, mapError_ok_iff, pure, Except.pure, Except.ok.injEq] at success ⊢
  obtain ⟨target, targetOk, node, nodeOk, rootOk⟩ := success
  have slotLe : finalSlot ≤ target := by
    have f := (Uint64.mulChecked_ok_iff.mp finalStart).2
    have t := (Uint64.mulChecked_ok_iff.mp targetOk).2
    apply UInt64.le_iff_toNat_le.mpr
    rw [f, t]
    exact Nat.mul_le_mul_right _ (UInt64.le_iff_toNat_le.mp higher)
  exact ⟨target, targetOk, node, (agree target slotLe).trans nodeOk, rootOk⟩

/-! ## Payloads, from Gloas -/

open Framework.RealStsMulticastMultisetLog in
/-- From Gloas, delivery and relays carry a payload an honest holder verified to a later receiver.

Otherwise two honest stores collide, each at a step where its own clock reads at most the time.

The receiver holds the state of the payload's block. -/
theorem payloadVerified_of_partiallySynchronous_direct
    (x : Exec (honestNode config checks sources anchorState anchorBlock assignment genesisTimeMs
      anchor)) {GST Δ ΔW ΔR last : ℕ} (pos : 0 < Δ) (delivery : Delivery x GST Δ ΔW)
    (hclock : ClockAtTime x.toObservedRun) (hacts : ActsWithinSkew 0 x.toObservedRun)
    (relays : RelaysWithin IsBlockOrEnvelope ΔR x) (gloas : .glamsterdam ≤ fork)
    -- The anchor block must not be after the anchor state.
    --
    -- So no walk reaches the parent of the anchor block.
    (anchorSlot : anchorBlock.slot ≤ anchorState.slot)
    (anchored : getForkchoiceStore config anchorState anchorBlock = .ok anchor)
    {v u : ValidatorIndex} {n k : ℕ} {lv lu : Local _ _ _}
    (senderKnown : (x.cfg n).nodes v = some lv)
    -- The receiver is read right after a tick, after its restarts by the catch-up bound.
    (acts : x.lbl k = .tick u) (restarts : RestartsBefore x GST ΔW k u)
    {lu₀ : Local _ _ _} (receiverBefore : (x.cfg k).nodes u = some lu₀)
    (receiverKnown : (x.cfg (k + 1)).nodes u = some lu) {tu : ℕ}
    (receiverClock : (x.cfg (k + 1)).clock u = some tu)
    (late : max (x.stamp (n + 1)) (GST : ℝ) + (ΔR + Δ) ≤ x.stamp (k + 1)) (bounded : tu ≤ last)
    -- Take each envelope in the receiver's record that its store accepts.
    --
    -- The store of the receiver already marks the root of that envelope verified.
    (closed : ∀ (signed : SignedExecutionPayloadEnvelope preset fork) after,
      .envelope gloas signed ∈ lu₀.st.view →
      lu.st.state.onExecutionPayloadEnvelope config checks sources gloas signed = .ok after →
      lu.st.state.isPayloadVerified gloas signed.message.beaconBlockRoot = true)
    {root : Root} (verified : lv.st.state.isPayloadVerified gloas root = true)
    -- The receiver holds the state of the payload's block.
    (held : ∃ state, lu.st.state.blockStates[root]? = some state) :
    lu.st.state.isPayloadVerified gloas root = true ∨ HonestCollision x last := by
  rcases blocksAgree_or_collision_direct x last with agree | collision
  swap
  · exact .inr collision
  left
  -- The tick keeps the receiver's clock, and the receiver is known before it.
  have receiverClock₀ : (x.cfg k).clock u = some tu :=
    ((x.step_at k).clock_eq (by rw [acts]; intro _; simp) (by rw [acts]; simp)).symm.trans
      receiverClock
  have reachedSender := reachable_direct x (fun _ => Store.Reachable.anchor anchored)
  have reachedReceiver := (reachedSender (k + 1) u lu receiverKnown).1
  -- The payload came from an envelope that the holder accepted before.
  rcases exists_envelope_of_verified_direct x gloas senderKnown verified with
    initial | ⟨i, before, lᵢ, iKnown, envelope, _, mem, rfl, fresh, handled⟩
  · obtain ⟨_, -, -, -, fields⟩ := getForkchoiceStore_fields anchored
    simp [Store.isPayloadVerified, (fields gloas).2.1] at initial
  obtain ⟨ti, iClock⟩ := clock_of_known x (q := v) (i := i) (by rw [iKnown]; simp)
  -- The holder's reading at its step is at most the receiver's reading at its tick.
  have iBound : ti ≤ last := (clock_le_of_stamp_le x hclock hacts iClock acts receiverClock₀
    (stamp_le_of_late x (Nat.le_succ_of_le before.le) late)).trans bounded
  have oneBlock := agree v u i (k + 1) lᵢ lu ti tu iKnown iClock iBound receiverKnown
    receiverClock bounded
  -- Delivery and the holder's relay put the envelope in the receiver's record.
  have memK := (mem_record_of_gossip x pos delivery hclock hacts relays iKnown iClock mem
      (by trivial) acts restarts (late_of_le x before.le late) receiverBefore)
  obtain ⟨state, stateFound, dataOk, envelopeOk, recorded, record, -⟩ :=
    Store.onExecutionPayloadEnvelope_ok (fun _ => fresh) handled
  obtain ⟨other, otherFound⟩ := held
  have sameState : state = other := blockStates_eq_direct x anchored rfl rfl iKnown receiverKnown
    oneBlock stateFound otherFound
  subst sameState
  -- The receiver records the envelope as the holder did.
  obtain ⟨recordedHere, recordHere⟩ : ∃ recordedHere, lu.st.state.recordEnvelope
      sources envelope.message.beaconBlockRoot envelope.message.payload = .ok recordedHere := by
    unfold Store.recordEnvelope at record ⊢
    split
    · rename_i heze
      simp only [heze, dite_true, Store.recordPayloadInclusionListSatisfaction, bind_ok_iff,
        mapError_ok_iff, pure, Except.pure, Except.ok.injEq] at record
      obtain ⟨block, blockOk, slot, slotOk, dependent, dependentOk, -⟩ := record
      simp only [Store.getShufflingDependentRoot, bind_ok_iff, mapError_ok_iff, pure,
        Except.pure, Except.ok.injEq] at dependentOk
      obtain ⟨dependentSlot, dependentSlotOk, ancestor, walk, -⟩ := dependentOk
      -- The receiver holds the block, so the holder's walk from it succeeds there too.
      obtain ⟨here, hereFound⟩ := reachedReceiver.known_of_blockState otherFound
      obtain rfl := oneBlock _ _ _ (Store.block_ok_iff.mp blockOk) hereFound
      -- The walk ends at a held block of the holder, which is not below the anchor block.
      obtain ⟨reached, reachedHeld, reachedLe⟩ := Store.getAncestor_le walk
      have walkHere := Store.getAncestor_of_same_blocks reachedReceiver oneBlock
        (UInt64.le_trans ((reachedSender i v lᵢ iKnown).1.anchorSlot_le anchorSlot reachedHeld)
          reachedLe)
        ⟨_, hereFound⟩ walk
      exact ⟨_, by simp [Store.recordPayloadInclusionListSatisfaction,
        Store.block_ok_iff.mpr hereFound, slotOk, Store.getShufflingDependentRoot,
        dependentSlotOk, walkHere, bind, Except.bind, pure, Except.pure, Except.mapError]; rfl⟩
    · exact ⟨_, rfl⟩
  -- From Heze, a receiver that holds the payload already marks it verified.
  by_cases known : .hegota ≤ fork ∧
      lu.st.state.isPayloadVerified gloas envelope.message.beaconBlockRoot = true
  · exact known.2
  have acceptedHere := Store.onExecutionPayloadEnvelope_of_ok
    (fun heze => by simpa [heze] using known) otherFound dataOk envelopeOk recordHere
  -- The receiver already marks verified the root of each envelope of its record that it accepts.
  exact closed _ _ memK acceptedHere

/-! ## Blocks, at every fork -/

open Framework.RealStsMulticastMultisetLog in
/-- At every fork, delivery, relays and compatible finality deliver a held block, or stores collide.

Admission uses the separate handler-success hypothesis, not delivery alone.

From Gloas a block on its parent's payload needs that payload, which is delivered too.

From Gloas the anchor block must not be after the anchor state. -/
theorem blocks_of_partiallySynchronous_of_anchorSlot_direct
    (x : Exec (honestNode config checks sources anchorState anchorBlock assignment genesisTimeMs
      anchor)) {GST Δ ΔW ΔR last : ℕ} (pos : 0 < Δ) (delivery : Delivery x GST Δ ΔW)
    (hclock : ClockAtTime x.toObservedRun) (hacts : ActsWithinSkew 0 x.toObservedRun)
    (relays : RelaysWithin IsBlockOrEnvelope ΔR x)
    (anchorSlot : .glamsterdam ≤ fork → anchorBlock.slot ≤ anchorState.slot)
    (admitted : BlocksAdmitted x GST (ΔR + Δ) last)
    (anchored : getForkchoiceStore config anchorState anchorBlock = .ok anchor)
    {v u : ValidatorIndex} {n k : ℕ} {lv lu : Local _ _ _}
    (senderKnown : (x.cfg n).nodes v = some lv)
    -- The receiver is read right after a tick, after its restarts by the catch-up bound.
    (acts : x.lbl k = .tick u) (restarts : RestartsBefore x GST ΔW k u)
    {lu₀ : Local _ _ _} (receiverBefore : (x.cfg k).nodes u = some lu₀)
    (receiverKnown : (x.cfg (k + 1)).nodes u = some lu) {tu : ℕ}
    (receiverClock : (x.cfg (k + 1)).clock u = some tu)
    (late : max (x.stamp (n + 1)) (GST : ℝ) + (ΔR + Δ) ≤ x.stamp (k + 1)) (bounded : tu ≤ last)
    -- Its store right after the tick is up to date with its record right before it.
    (upToDate : UpToDate config checks sources tu lu₀.st.view lu.st.state)
    (finalizedKnown : ∃ finalizedBlock,
      lu.st.state.blocks[lu.st.state.finalizedCheckpoint.root]? = some finalizedBlock)
    {root : Root} {block : BeaconBlock preset fork}
    (found : lv.st.state.blocks[root]? = some block)
    (final : lv.st.state.getCheckpointBlock root lu.st.state.finalizedCheckpoint.epoch =
      .ok lu.st.state.finalizedCheckpoint.root) :
    (lu.st.state.blocks[root]? = some block ∧
      ∀ epoch checkpointRoot,
        lu.st.state.finalizedCheckpoint.epoch ≤ epoch →
        lv.st.state.getCheckpointBlock root epoch = .ok checkpointRoot →
        lu.st.state.getCheckpointBlock root epoch = .ok checkpointRoot) ∨
    HonestCollision x last := by
  -- The tick keeps the receiver's clock, and the receiver is known before it.
  have receiverClock₀ : (x.cfg k).clock u = some tu :=
    ((x.step_at k).clock_eq (by rw [acts]; intro _; simp) (by rw [acts]; simp)).symm.trans
      receiverClock
  -- The holder's reading at each earlier step is at most the receiver's at its tick.
  have senderBound : ∀ i ≤ n, ∀ ti, (x.cfg i).clock v = some ti → ti ≤ last :=
    fun i le ti iClock => (clock_le_of_stamp_le x hclock hacts iClock acts receiverClock₀
      (stamp_le_of_late x (Nat.le_succ_of_le le) late)).trans bounded
  rcases blocksAgree_or_collision_direct x last with agree | collision
  swap
  · exact .inr collision
  have agreeAt (i : ℕ) (le : i ≤ n) (li : Local _ _ _) (iKnown : (x.cfg i).nodes v = some li) :=
    let ⟨ti, iClock⟩ := clock_of_known x (q := v) (i := i) (by rw [iKnown]; simp)
    agree v u i (k + 1) li lu ti tu iKnown iClock (senderBound i le ti iClock) receiverKnown
      receiverClock bounded
  refine .inl (blocks_of_partiallySynchronous_core_direct x pos delivery hclock hacts relays
    admitted anchored senderKnown acts restarts receiverBefore receiverKnown receiverClock agreeAt
    late bounded upToDate finalizedKnown ?_ found final)
  intro i before li iKnown signed blockRoot post valid ⟨parent, parentFound⟩
  by_cases gloas : .glamsterdam ≤ fork
  swap
  · exact Store.validateParentPayload_of_lt (Nat.lt_of_not_le gloas)
  -- A full parent had its payload verified at the holder, so it is delivered too.
  obtain ⟨_, -, senderCheck, -, -⟩ := Store.validateOnBlock_ok valid
  obtain ⟨sent, sentFound, sentVerified⟩ :=
    (Store.validateParentPayload_ok_iff gloas).mp senderCheck
  obtain rfl := agreeAt i before.le li iKnown _ _ _ sentFound parentFound
  refine (Store.validateParentPayload_ok_iff gloas).mpr ⟨sent, parentFound, fun full => ?_⟩
  -- The receiver holds the parent's state, as it holds the parent.
  have reached := (reachable_direct x (fun _ => Store.Reachable.anchor anchored) (k + 1) u lu
    receiverKnown).1
  obtain ⟨parentState, parentStateFound, -⟩ := reached.blockStatesFromParents parentFound
  rcases payloadVerified_of_partiallySynchronous_direct x pos delivery hclock hacts relays gloas
      (anchorSlot gloas) anchored iKnown acts restarts receiverBefore receiverKnown receiverClock
      (late_of_le x before.le late) bounded
      (fun _ _ mem accepted => upToDate.2 _ (.envelope mem accepted) ▸
        Store.onExecutionPayloadEnvelope_verified accepted) (sentVerified full)
      ⟨parentState, parentStateFound⟩ with delivered | collision
  · exact delivered
  · -- A collision of bounded honest stores contradicts their agreement.
    exact absurd collision (not_honestCollision_of_agree_direct agree)

/-! ## Votes and proposals of honest validators -/

open Framework.RealStsMulticastMultisetLog in
/-- Under delivery with delay `Δ`, a vote of a duty reaches an honest receiver `Δ` later.

The vote's tick and the receiver's step are read at their real times.

The receiver is read at a tick, after its restarts by the catch-up bound. -/
theorem VoteAt.mem_view_direct
    {x : Exec (honestNode config checks sources anchorState anchorBlock assignment genesisTimeMs
      anchor)} {Δ ΔW : ℕ} (pos : 0 < Δ) (delivery : Delivery x 0 Δ ΔW)
    {v u : ValidatorIndex} {slot : Slot} {committeeIndex : CommitteeIndex} {time n : ℕ}
    {l : Local _ _ _} {attestation : Attestation preset fork}
    {indexed : IndexedAttestation preset fork}
    (vote : VoteAt x v slot committeeIndex time n l attestation indexed) {k : ℕ}
    (acts : x.lbl k = .tick u) (restarts : RestartsBefore x 0 ΔW k u)
    (late : max (x.stamp (n + 1)) 0 + Δ ≤ x.stamp (k + 1))
    {lu : Local _ _ _} (receiverKnown : (x.cfg k).nodes u = some lu) :
    .attestation attestation ∈ lu.st.view := by
  obtain ⟨envelope, fresh, carries⟩ := vote.sends
  have seen := mem_record_of_send_of_delivery x pos delivery vote.tick
    (sign_mem_of_tick x vote.tick fresh) acts restarts (by rw [Nat.cast_zero]; exact late)
    receiverKnown
  rwa [carries] at seen

open Framework.RealStsMulticastMultisetLog in
/-- Under delivery with delay `Δ`, a proposal reaches an honest receiver `Δ` later.

The proposal's tick and the receiver's step are read at their real times.

The receiver is read at a tick, after its restarts by the catch-up bound. -/
theorem ProposalAt.mem_view_direct
    {x : Exec (honestNode config checks sources anchorState anchorBlock assignment genesisTimeMs
      anchor)} {Δ ΔW : ℕ} (pos : 0 < Δ) (delivery : Delivery x 0 Δ ΔW)
    {v u : ValidatorIndex} {slot : Slot} {time n : ℕ} {l : Local _ _ _}
    {signed : SignedBeaconBlock preset fork} (proposal : ProposalAt x v slot time n l signed)
    {k : ℕ} (acts : x.lbl k = .tick u) (restarts : RestartsBefore x 0 ΔW k u)
    (late : max (x.stamp (n + 1)) 0 + Δ ≤ x.stamp (k + 1))
    {lu : Local _ _ _} (receiverKnown : (x.cfg k).nodes u = some lu) :
    .block signed ∈ lu.st.view := by
  obtain ⟨envelope, fresh, carries⟩ := proposal.sends
  have seen := mem_record_of_send_of_delivery x pos delivery proposal.tick
    (sign_mem_of_tick x proposal.tick fresh) acts restarts (by rw [Nat.cast_zero]; exact late)
    receiverKnown
  rwa [carries] at seen

open Framework.RealStsMulticastMultisetLog in
/-- Under delivery, a receiver whose store is up to date with its record before its tick records an
honest vote it accepts.

The receiver reads the same indexed attestation and does not count the signer as an equivocator.

Its latest vote has at least the honest vote's rank. -/
theorem VoteAt.recorded_direct
    {x : Exec (honestNode config checks sources anchorState anchorBlock assignment genesisTimeMs
      anchor)} {Δ ΔW : ℕ} (pos : 0 < Δ) (delivery : Delivery x 0 Δ ΔW)
    {v u : ValidatorIndex} {slot : Slot} {committeeIndex : CommitteeIndex} {time n : ℕ}
    {l : Local _ _ _} {attestation : Attestation preset fork}
    {indexed : IndexedAttestation preset fork}
    (vote : VoteAt x v slot committeeIndex time n l attestation indexed) {k : ℕ}
    (acts : x.lbl k = .tick u) (restarts : RestartsBefore x 0 ΔW k u)
    (late : max (x.stamp (n + 1)) 0 + Δ ≤ x.stamp (k + 1))
    -- The receiver is read right after its tick.
    {lu₀ lu : Local _ _ _} (receiverBefore : (x.cfg k).nodes u = some lu₀)
    (_receiverKnown : (x.cfg (k + 1)).nodes u = some lu) {tu : ℕ}
    (_receiverClock : (x.cfg (k + 1)).clock u = some tu)
    -- Its store right after the tick is up to date with its record right before it.
    (upToDate : UpToDate config checks sources tu lu₀.st.view lu.st.state)
    {after : Store preset fork}
    -- Delivery alone does not establish handler success, so acceptance is a hypothesis.
    (accepted : lu.st.state.onAttestation config checks attestation false = .ok after)
    (reads : ReadsAttestation config checks lu.st.state attestation indexed)
    (counted : v ∉ lu.st.state.equivocatingIndices) :
    ∃ m, lu.st.state.latestMessages[v]? = some m ∧
      (LatestMessage.ofAttestation attestation).rank ≤ m.rank :=
  -- The vote is in the record before the tick.
  upToDate.recorded (vote.mem_view_direct pos delivery acts restarts late receiverBefore) accepted
    reads (by simp [vote.alone]) counted

open Framework.RealStsMulticastMultisetLog in
/-- A receiver that records an honest vote retains a vote of at least that rank at later steps.

The acceptance hypotheses apply right after the receiver's tick `k`.

The later step is a tick too, and the receiver is read right after it. -/
theorem VoteAt.recorded_of_le_direct
    {x : Exec (honestNode config checks sources anchorState anchorBlock assignment genesisTimeMs
      anchor)} {Δ ΔW : ℕ} (pos : 0 < Δ) (delivery : Delivery x 0 Δ ΔW)
    {v u : ValidatorIndex} {slot : Slot} {committeeIndex : CommitteeIndex} {time n : ℕ}
    {l : Local _ _ _} {attestation : Attestation preset fork}
    {indexed : IndexedAttestation preset fork}
    (vote : VoteAt x v slot committeeIndex time n l attestation indexed) {k : ℕ}
    (acts : x.lbl k = .tick u) (restarts : RestartsBefore x 0 ΔW k u)
    (late : max (x.stamp (n + 1)) 0 + Δ ≤ x.stamp (k + 1))
    {lu₀ lu : Local _ _ _} (receiverBefore : (x.cfg k).nodes u = some lu₀)
    (receiverKnown : (x.cfg (k + 1)).nodes u = some lu) {tu : ℕ}
    (receiverClock : (x.cfg (k + 1)).clock u = some tu)
    -- Its store right after the tick is up to date with its record right before it.
    (upToDate : UpToDate config checks sources tu lu₀.st.view lu.st.state)
    {after : Store preset fork}
    (accepted : lu.st.state.onAttestation config checks attestation false = .ok after)
    (reads : ReadsAttestation config checks lu.st.state attestation indexed)
    (counted : v ∉ lu.st.state.equivocatingIndices) {later : ℕ} (le : k ≤ later)
    -- The later step is a tick of the receiver too, after its restarts by the catch-up bound.
    (_laterActs : x.lbl later = .tick u) (_laterRestarts : RestartsBefore x 0 ΔW later u)
    {ll : Local _ _ _} (laterKnown : (x.cfg (later + 1)).nodes u = some ll) :
    ∃ m, ll.st.state.latestMessages[v]? = some m ∧
      (LatestMessage.ofAttestation attestation).rank ≤ m.rank := by
  obtain ⟨m, found, rank⟩ := vote.recorded_direct pos delivery acts restarts late receiverBefore
    receiverKnown receiverClock upToDate accepted reads counted
  obtain ⟨last, kept, grew⟩ := latestMessages_rank_direct x (Nat.succ_le_succ le) receiverKnown
    laterKnown found
  exact ⟨last, kept, UInt64.le_trans rank grew⟩

open Framework.RealStsMulticastMultisetLog in
/-- Under delivery, an up-to-date honest store holds a proposal that its handler accepts. -/
theorem ProposalAt.contains_of_synchronous_direct
    {x : Exec (honestNode config checks sources anchorState anchorBlock assignment genesisTimeMs
      anchor)} {Δ ΔW : ℕ} (pos : 0 < Δ) (delivery : Delivery x 0 Δ ΔW)
    {v u : ValidatorIndex} {slot : Slot} {time n : ℕ} {l : Local _ _ _}
    {signed : SignedBeaconBlock preset fork} (proposal : ProposalAt x v slot time n l signed)
    {root : Root} (rooted : SszType.hashTreeRoot signed.message = .ok root) {k : ℕ}
    (acts : x.lbl k = .tick u) (restarts : RestartsBefore x 0 ΔW k u)
    (late : max (x.stamp (n + 1)) 0 + Δ ≤ x.stamp (k + 1))
    -- The receiver is read right after its tick.
    {lu : Local _ _ _} (receiverKnown : (x.cfg (k + 1)).nodes u = some lu) {tu : ℕ}
    (_receiverClock : (x.cfg (k + 1)).clock u = some tu)
    (upToDate : UpToDate config checks sources tu lu.st.view lu.st.state)
    (accepted : ∃ after, lu.st.state.onBlock config checks sources signed = .ok after) :
    lu.st.state.blocks.contains root := by
  -- The block is in the record by then, and an up-to-date store has taken each block it accepts.
  obtain ⟨lu₀, receiverKnown₀⟩ : ∃ l, (x.cfg k).nodes u = some l := by
    have hstep := x.step k
    rw [acts] at hstep
    obtain ⟨-, l₀, -, -, hl, -⟩ := hstep
    exact ⟨l₀, hl⟩
  obtain ⟨after, step⟩ := accepted
  exact upToDate.contains_of_onBlock
    (view_mono_of_nodes x (Nat.le_succ k) receiverKnown₀ receiverKnown
      (proposal.mem_view_direct pos delivery acts restarts late receiverKnown₀)) step rooted

open Framework.RealStsMulticastMultisetLog in
/-- Under delivery, an up-to-date receiver that accepts a proposal holds it or a block at its root.

Otherwise the receiver holds another block at the root of the block. -/
theorem ProposalAt.held_of_synchronous_direct
    {x : Exec (honestNode config checks sources anchorState anchorBlock assignment genesisTimeMs
      anchor)} (anchored : getForkchoiceStore config anchorState anchorBlock = .ok anchor)
    {Δ ΔW : ℕ} (pos : 0 < Δ) (delivery : Delivery x 0 Δ ΔW)
    {v u : ValidatorIndex} {slot : Slot} {time n : ℕ} {l : Local _ _ _}
    {signed : SignedBeaconBlock preset fork} (proposal : ProposalAt x v slot time n l signed)
    {root : Root} (rooted : SszType.hashTreeRoot signed.message = .ok root) {k₀ : ℕ}
    (acts : x.lbl k₀ = .tick u) (restarts : RestartsBefore x 0 ΔW k₀ u)
    (arrived : max (x.stamp (n + 1)) 0 + Δ ≤ x.stamp (k₀ + 1))
    -- The receiver is read right after its tick.
    {l₀ : Local _ _ _} (receiverKnown : (x.cfg (k₀ + 1)).nodes u = some l₀) {t₀ : ℕ}
    (receiverClock : (x.cfg (k₀ + 1)).clock u = some t₀)
    (upToDate : UpToDate config checks sources t₀ l₀.st.view l₀.st.state)
    (accepted : ∃ after, l₀.st.state.onBlock config checks sources signed = .ok after) :
    l₀.st.state.blocks[root]? = some signed.message ∨
      ∃ other, l₀.st.state.blocks[root]? = some other ∧
        other ≠ signed.message ∧ SszType.hashTreeRoot other = .ok root := by
  have forward := (forwardReachable_direct x (fun _ => Store.ForwardReachable.anchor anchored)
    (k₀ + 1) u l₀ receiverKnown).1
  -- Under delivery the receiver holds a block at the root by then.
  have contains := proposal.contains_of_synchronous_direct pos delivery rooted acts restarts arrived
    receiverKnown receiverClock upToDate accepted
  obtain ⟨other, held⟩ := Option.isSome_iff_exists.mp
    (Std.TreeMap.contains_eq_isSome_getElem?.symm.trans contains)
  by_cases same : other = signed.message
  · exact .inl (same ▸ held)
  · exact .inr ⟨other, held, same, forward.reachable.root held⟩

open Framework.RealStsMulticastMultisetLog in
/-- From Gloas, a receiver passes the payload check of an honest duty vote for a block it holds.

The receiver reads the vote a delay after its tick, both at their real times.

Each envelope of its record that the receiver accepts has its root marked verified in its store.

Otherwise two honest stores collide, each at a step where its own clock reads at most the time. -/
theorem VoteAt.validatePayloadVote_or_collision_direct
    {x : Exec (honestNode config checks sources anchorState anchorBlock assignment genesisTimeMs
      anchor)} {Δ ΔW ΔR : ℕ} (pos : 0 < Δ) (delivery : Delivery x 0 Δ ΔW)
    (hclock : ClockAtTime x.toObservedRun) (hacts : ActsWithinSkew 0 x.toObservedRun)
    (relays : RelaysWithin IsBlockOrEnvelope ΔR x)
    (gloas : .glamsterdam ≤ fork) (anchorSlot : anchorBlock.slot ≤ anchorState.slot)
    (anchored : getForkchoiceStore config anchorState anchorBlock = .ok anchor) {last : ℕ}
    {v w : ValidatorIndex} {slot : Slot} {committeeIndex : CommitteeIndex}
    {deadline n arrival : ℕ} {l : Local _ _ _}
    {attestation : Attestation preset fork} {indexed : IndexedAttestation preset fork}
    (vote : VoteAt x v slot committeeIndex deadline n l attestation indexed)
    -- The receiver is read right after its tick.
    (acts : x.lbl arrival = .tick w) (restarts : RestartsBefore x 0 ΔW arrival w)
    {lw₀ lw : Local _ _ _} (receiverBefore : (x.cfg arrival).nodes w = some lw₀)
    (receiverKnown : (x.cfg (arrival + 1)).nodes w = some lw) {ta : ℕ}
    (receiverClock : (x.cfg (arrival + 1)).clock w = some ta)
    (late : max (x.stamp (n + 1)) 0 + (ΔR + Δ) ≤ x.stamp (arrival + 1))
    (arrivalBound : ta ≤ last)
    (closed : ∀ (signed : SignedExecutionPayloadEnvelope preset fork) after,
      .envelope gloas signed ∈ lw₀.st.view →
      lw.st.state.onExecutionPayloadEnvelope config checks sources gloas signed = .ok after →
      lw.st.state.isPayloadVerified gloas signed.message.beaconBlockRoot = true)
    {voted : BeaconBlock preset fork}
    (votedKnown : lw.st.state.blocks[attestation.data.beaconBlockRoot]? = some voted) :
    lw.st.state.validatePayloadVote gloas attestation voted = .ok () ∨ HonestCollision x last := by
  have late₀ : max (x.stamp (n + 1)) ((0 : ℕ) : ℝ) + (ΔR + Δ) ≤ x.stamp (arrival + 1) := by
    rw [Nat.cast_zero]
    exact late
  rcases blocksAgree_or_collision_direct x last with agree | collision
  swap
  · exact .inr collision
  -- The voter's head is the voted block, since the two stores agree.
  obtain ⟨head, headBlock, -, state, headOk, headKnown, -, -, made⟩ := vote.honestData
  obtain ⟨indexOk, -, slotEq, rootEq, -, -⟩ := getAttestationData_eq_ok_iff.mp made
  -- The voter's reading at its tick is at most the receiver's reading at its tick.
  have receiverClock₀ : (x.cfg arrival).clock w = some ta :=
    ((x.step_at arrival).clock_eq (by rw [acts]; intro _; simp) (by rw [acts]; simp)).symm.trans
      receiverClock
  have nBound : deadline ≤ last := (clock_le_of_stamp_le x hclock hacts vote.atTime acts
    receiverClock₀ (stamp_le_of_late x (Nat.le_succ n) late₀)).trans arrivalBound
  obtain rfl : headBlock = voted := agree v w n (arrival + 1) l lw deadline ta vote.known
    vote.atTime nBound receiverKnown receiverClock arrivalBound _ _ _
    (by rw [rootEq]; exact headKnown) votedKnown
  -- A vote at its head's slot or on an empty head names no payload.
  by_cases same : headBlock.slot = state.slot
  · rw [attestationDataIndex_of_glamsterdam_of_eq gloas same, Except.ok.injEq] at indexOk
    exact .inl (by simp [Store.validatePayloadVote, ← indexOk, pure, Except.pure])
  rw [attestationDataIndex_of_glamsterdam_of_ne gloas same] at indexOk
  cases status : head.payloadStatus <;> rw [status] at indexOk <;>
    simp only [Except.ok.injEq, reduceCtorEq] at indexOk
  · exact .inl (by simp [Store.validatePayloadVote, ← indexOk, pure, Except.pure])
  -- A full head has its payload verified at the voter, and delivery and relays carry it.
  have verified := Store.isPayloadVerified_of_getHead gloas headOk status
  rw [← rootEq] at verified
  obtain ⟨st, stFound, -⟩ :=
    (reachable_direct x (fun _ => Store.Reachable.anchor anchored) (arrival + 1) w lw
      receiverKnown).1.blockStatesFromParents votedKnown
  rcases payloadVerified_of_partiallySynchronous_direct x pos delivery hclock hacts relays gloas
      anchorSlot anchored vote.known acts restarts receiverBefore receiverKnown receiverClock late₀
      arrivalBound closed verified ⟨st, stFound⟩ with delivered | collision
  · have slotNe : headBlock.slot ≠ attestation.data.slot := slotEq ▸ same
    exact .inl (by simp [Store.validatePayloadVote, ← indexOk, slotNe, delivered, pure,
      Except.pure])
  · exact .inr collision

/-! ## The head after an honest proposal -/

open Framework.RealStsMulticastMultisetLog in
/-- Before Gloas, under delivery, a timely honest block heads an honest store, or roots collide.

The receiver is up to date right after a tick a delay after the proposal, before the deadline.

It assumes that the block handler of the receiver then accepts the block.

Later in the slot, the votes against the block must weigh less than the boost. -/
theorem getHead_eq_of_synchronous_proposal_direct (before : fork < .glamsterdam)
    {x : Exec (honestNode config checks sources anchorState anchorBlock assignment genesisTimeMs
      anchor)} (anchored : getForkchoiceStore config anchorState anchorBlock = .ok anchor)
    (anchorSlot : anchorBlock.slot ≤ anchorState.slot)
    {Δ ΔW : ℕ} (pos : 0 < Δ) (delivery : Delivery x 0 Δ ΔW)
    (hclock : ClockAtTime x.toObservedRun) (hacts : ActsWithinSkew 0 x.toObservedRun)
    {v u : ValidatorIndex} {slot : Slot} {time n : ℕ} {l : Local _ _ _}
    {signed : SignedBeaconBlock preset fork} (proposal : ProposalAt x v slot time n l signed)
    {root : Root} (rooted : SszType.hashTreeRoot signed.message = .ok root)
    -- The root is not 32 zero bytes, the value that means no boost.
    (nonzero : root ≠ Vector.replicate 32 0) {due : UInt64}
    (dueOk : getAttestationDueMs config fork = .ok due) (inSlot : due < config.SLOT_DURATION_MS)
    -- The receiver is up to date at a tick a delay after the proposal, before attestations are due.
    --
    -- It is read right after that tick.
    {k₀ : ℕ} (acts : x.lbl k₀ = .tick u) (restarts : RestartsBefore x 0 ΔW k₀ u)
    (arrived : max (x.stamp (n + 1)) 0 + Δ ≤ x.stamp (k₀ + 1))
    {l₀ : Local _ _ _} (heldKnown : (x.cfg (k₀ + 1)).nodes u = some l₀) {t₀ : ℕ}
    (heldClock : (x.cfg (k₀ + 1)).clock u = some t₀) (early : t₀ < time + due.toNat)
    (upToDate : UpToDate config checks sources t₀ l₀.st.view l₀.st.state)
    -- An assumption: the block handler of the receiver then accepts the block.
    --
    -- An up-to-date store accepts a block of its record only when it holds a block at its root.
    (accepted : ∃ after, l₀.st.state.onBlock config checks sources signed = .ok after)
    -- An assumption on the adversary: the receiver then holds no other block of the slot.
    (unique : ∀ other block, l₀.st.state.blocks[other]? = some block →
      block.slot = slot → other = root)
    -- An assumption on the head, before the receiver holds the block, in the slot.
    --
    -- The head and the parent have one dependent root for the epoch.
    (onDependent : ∀ m ≤ k₀, ∀ lm : Local _ _ _, (x.cfg m).nodes u = some lm →
      lm.st.state.blocks[root]? = none →
      lm.st.state.getCurrentSlot config = .ok slot →
      ∃ head dependent, lm.st.state.getHead config = .ok head ∧
        lm.st.state.getShufflingDependentRoot head.root
          (computeEpochAtSlot preset slot) = .ok dependent ∧
        lm.st.state.getShufflingDependentRoot signed.message.parentRoot
          (computeEpochAtSlot preset slot) = .ok dependent)
    -- A later tick of the receiver in the slot, after its restarts by the catch-up bound.
    --
    -- The receiver is read right after that tick.
    {k : ℕ} (later : k₀ ≤ k) (_laterActs : x.lbl k = .tick u)
    (_laterRestarts : RestartsBefore x 0 ΔW k u) {lk : Local _ _ _}
    (isKnown : (x.cfg (k + 1)).nodes u = some lk)
    (stays : lk.st.state.getCurrentSlot config = .ok slot)
    -- An assumption on roots: no block that the store holds has the parent root of the anchor.
    (unknown : lk.st.state.blocks[anchorBlock.parentRoot]? = none)
    {state : BeaconState preset fork} {nodes : List ForkChoiceNode} {score : Gwei}
    (justifiedState : lk.st.state.checkpointState lk.st.state.justifiedCheckpoint = .ok state)
    (tree : lk.st.state.getFilteredNodeTree config = .ok nodes)
    (viable : ⟨root, .pending⟩ ∈ nodes)
    (proposerScore : lk.st.state.getProposerScore config = .ok score)
    -- The votes against the block weigh less than the boost.
    (light : ∀ lower, lk.st.state.stakeAgainst lower state root < score.toNat)
    {head : ForkChoiceNode} (found : lk.st.state.getHead config = .ok head) :
    -- Otherwise the receiver holds another block at the root of the block: a collision.
    head = ⟨root, .pending⟩ ∨ ∃ other, l₀.st.state.blocks[root]? = some other ∧
      other ≠ signed.message ∧ SszType.hashTreeRoot other = .ok root := by
  have forward := forwardReachable_direct x (fun _ => Store.ForwardReachable.anchor anchored)
  -- The proposal's tick and the receiver's tick are at their readings, a positive delay apart.
  have duePositive : 0 < due := by
    have sent := (tick_at_real_time x hclock hacts proposal.atTime proposal.tick).1
    have heldClock₀ : (x.cfg k₀).clock u = some t₀ :=
      ((x.step_at k₀).clock_eq (by rw [acts]; intro _; simp) (by rw [acts]; simp)).symm.trans
        heldClock
    have received := (tick_at_real_time x hclock hacts heldClock₀ acts).1
    have := le_max_left (x.stamp (n + 1)) 0
    have gap : ((time + Δ : ℕ) : ℝ) ≤ t₀ := by push_cast; linarith
    have gap : time + Δ ≤ t₀ := by exact_mod_cast gap
    exact UInt64.lt_iff_toNat_lt.mpr (by simp; omega)
  rcases proposal.held_of_synchronous_direct anchored pos delivery rooted acts restarts arrived
    heldKnown heldClock upToDate accepted with held | collision
  swap
  · exact .inr collision
  -- Before it holds the block, no other block of the slot took the boost.
  have headed (m : ℕ) (le : m ≤ k₀ + 1) (lm : Local _ _ _) (mKnown : (x.cfg m).nodes u = some lm)
      (absent : lm.st.state.blocks[root]? = none)
      (current : lm.st.state.getCurrentSlot config = .ok slot) :=
    -- Right after the tick the receiver holds the block, so a step without it is no later.
    have before : m ≤ k₀ := by
      rcases Nat.lt_or_eq_of_le le with lower | same
      · exact Nat.le_of_lt_succ lower
      · subst same
        rw [heldKnown, Option.some.injEq] at mKnown
        subst mKnown
        rw [held] at absent
        cases absent
    And.intro (onDependent m before lm mKnown absent current)
      (proposerBoostRoot_eq_zero_of_unique_direct x le mKnown heldKnown (forward m u lm mKnown).1
        unique absent current)
  exact .inl (getHead_eq_of_proposal_direct before anchored anchorSlot proposal rooted nonzero
    dueOk duePositive inSlot heldKnown heldClock early held headed (Nat.succ_le_succ later) isKnown
    stays unknown
    justifiedState tree viable proposerScore light found)

open Framework.RealStsMulticastMultisetLog in
/-- From Gloas, under delivery, a timely honest block heads an honest store, or roots collide.

The receiver is up to date right after a tick a delay after the proposal, before the deadline.

The boost applies, and the proposer built on the node of the parent that the store extends.

The conclusion is on the root of the head, which is a node of the block. -/
theorem getHead_root_eq_of_synchronous_proposal_of_gloas_direct (gloas : .glamsterdam ≤ fork)
    {x : Exec (honestNode config checks sources anchorState anchorBlock assignment genesisTimeMs
      anchor)} (anchored : getForkchoiceStore config anchorState anchorBlock = .ok anchor)
    (anchorSlot : anchorBlock.slot ≤ anchorState.slot)
    {Δ ΔW : ℕ} (pos : 0 < Δ) (delivery : Delivery x 0 Δ ΔW)
    (hclock : ClockAtTime x.toObservedRun) (hacts : ActsWithinSkew 0 x.toObservedRun)
    {v u : ValidatorIndex} {slot : Slot} {time n : ℕ} {l : Local _ _ _}
    {signed : SignedBeaconBlock preset fork} (proposal : ProposalAt x v slot time n l signed)
    {root : Root} (rooted : SszType.hashTreeRoot signed.message = .ok root)
    -- The root is not 32 zero bytes, the value that means no boost.
    (nonzero : root ≠ Vector.replicate 32 0) {due : UInt64}
    (dueOk : getAttestationDueMs config fork = .ok due) (inSlot : due < config.SLOT_DURATION_MS)
    -- The receiver is up to date at a tick a delay after the proposal, before attestations are due.
    --
    -- It is read right after that tick.
    {k₀ : ℕ} (acts : x.lbl k₀ = .tick u) (restarts : RestartsBefore x 0 ΔW k₀ u)
    (arrived : max (x.stamp (n + 1)) 0 + Δ ≤ x.stamp (k₀ + 1))
    {l₀ : Local _ _ _} (heldKnown : (x.cfg (k₀ + 1)).nodes u = some l₀) {t₀ : ℕ}
    (heldClock : (x.cfg (k₀ + 1)).clock u = some t₀) (early : t₀ < time + due.toNat)
    (upToDate : UpToDate config checks sources t₀ l₀.st.view l₀.st.state)
    -- An assumption: the block handler of the receiver then accepts the block.
    --
    -- An up-to-date store accepts a block of its record only when it holds a block at its root.
    (accepted : ∃ after, l₀.st.state.onBlock config checks sources signed = .ok after)
    -- An assumption on the adversary: the receiver then holds no other block of the slot.
    (unique : ∀ other block, l₀.st.state.blocks[other]? = some block →
      block.slot = slot → other = root)
    -- An assumption on the head, before the receiver holds the block, in the slot.
    --
    -- The head and the parent have one dependent root for the epoch.
    (onDependent : ∀ m ≤ k₀, ∀ lm : Local _ _ _, (x.cfg m).nodes u = some lm →
      lm.st.state.blocks[root]? = none →
      lm.st.state.getCurrentSlot config = .ok slot →
      ∃ head dependent, lm.st.state.getHead config = .ok head ∧
        lm.st.state.getShufflingDependentRoot head.root
          (computeEpochAtSlot preset slot) = .ok dependent ∧
        lm.st.state.getShufflingDependentRoot signed.message.parentRoot
          (computeEpochAtSlot preset slot) = .ok dependent)
    -- A later tick of the receiver in the slot, after its restarts by the catch-up bound.
    --
    -- The receiver is read right after that tick.
    {k : ℕ} (later : k₀ ≤ k) (_laterActs : x.lbl k = .tick u)
    (_laterRestarts : RestartsBefore x 0 ΔW k u) {lk : Local _ _ _}
    (isKnown : (x.cfg (k + 1)).nodes u = some lk)
    (stays : lk.st.state.getCurrentSlot config = .ok slot)
    -- An assumption on roots: no block that the store holds has the parent root of the anchor.
    (unknown : lk.st.state.blocks[anchorBlock.parentRoot]? = none)
    {state : BeaconState preset fork} {nodes : List ForkChoiceNode} {score : Gwei}
    (justifiedState : lk.st.state.checkpointState lk.st.state.justifiedCheckpoint = .ok state)
    (tree : lk.st.state.getFilteredNodeTree config = .ok nodes)
    (viable : ⟨root, .pending⟩ ∈ nodes)
    -- The boost applies, which from Gloas also asks the parent of the block.
    (applies : lk.st.state.shouldApplyProposerBoost config gloas = .ok true)
    (proposerScore : lk.st.state.getProposerScore config = .ok score)
    -- An assumption on the proposer: it built on the node of the parent that the store extends.
    (decided : ∀ parent extend,
      lk.st.state.blocks[signed.message.parentRoot]? = some parent →
      lk.st.state.shouldExtendPayload config gloas signed.message.parentRoot = .ok extend →
      extend = (Store.parentPayloadStatus signed.message parent == .full))
    -- The votes against the pending node of the block weigh less than the boost.
    (light : ∀ lower, lk.st.state.stakeAgainstNode lower state root < score.toNat)
    {head : ForkChoiceNode} (found : lk.st.state.getHead config = .ok head) :
    -- Otherwise the receiver holds another block at the root of the block: a collision.
    head.root = root ∨ ∃ other, l₀.st.state.blocks[root]? = some other ∧
      other ≠ signed.message ∧ SszType.hashTreeRoot other = .ok root := by
  have forward := forwardReachable_direct x (fun _ => Store.ForwardReachable.anchor anchored)
  -- The proposal's tick and the receiver's tick are at their readings, a positive delay apart.
  have duePositive : 0 < due := by
    have sent := (tick_at_real_time x hclock hacts proposal.atTime proposal.tick).1
    have heldClock₀ : (x.cfg k₀).clock u = some t₀ :=
      ((x.step_at k₀).clock_eq (by rw [acts]; intro _; simp) (by rw [acts]; simp)).symm.trans
        heldClock
    have received := (tick_at_real_time x hclock hacts heldClock₀ acts).1
    have := le_max_left (x.stamp (n + 1)) 0
    have gap : ((time + Δ : ℕ) : ℝ) ≤ t₀ := by push_cast; linarith
    have gap : time + Δ ≤ t₀ := by exact_mod_cast gap
    exact UInt64.lt_iff_toNat_lt.mpr (by simp; omega)
  rcases proposal.held_of_synchronous_direct anchored pos delivery rooted acts restarts arrived
    heldKnown heldClock upToDate accepted with held | collision
  swap
  · exact .inr collision
  -- Before it holds the block, no other block of the slot took the boost.
  have headed (m : ℕ) (le : m ≤ k₀ + 1) (lm : Local _ _ _) (mKnown : (x.cfg m).nodes u = some lm)
      (absent : lm.st.state.blocks[root]? = none)
      (current : lm.st.state.getCurrentSlot config = .ok slot) :=
    -- Right after the tick the receiver holds the block, so a step without it is no later.
    have before : m ≤ k₀ := by
      rcases Nat.lt_or_eq_of_le le with lower | same
      · exact Nat.le_of_lt_succ lower
      · subst same
        rw [heldKnown, Option.some.injEq] at mKnown
        subst mKnown
        rw [held] at absent
        cases absent
    And.intro (onDependent m before lm mKnown absent current)
      (proposerBoostRoot_eq_zero_of_unique_direct x le mKnown heldKnown (forward m u lm mKnown).1
        unique absent current)
  exact .inl (getHead_root_eq_of_proposal_of_gloas_direct gloas anchored anchorSlot proposal rooted
    nonzero dueOk duePositive inSlot heldKnown heldClock early held headed (Nat.succ_le_succ later)
    isKnown stays unknown justifiedState tree viable applies proposerScore decided light found)

end EthLib.Consensus.Models.Network.Direct
