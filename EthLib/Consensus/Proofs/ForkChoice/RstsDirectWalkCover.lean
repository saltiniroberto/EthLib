module

public import EthLib.Consensus.Proofs.ForkChoice.RstsDirectHistoricalCoverage
public import EthLib.Consensus.Proofs.ForkChoice.RstsDirectCallSteps
public import EthLib.Consensus.Proofs.ForkChoice.RstsDirectViability
import all EthLib.Consensus.Proofs.ForkChoice.RstsDirectHistoricalCoverage
import all EthLib.Consensus.Proofs.ForkChoice.RstsDirectObserved
import all EthLib.Consensus.Proofs.ForkChoice.RstsDirectCallRuns
import all EthLib.Consensus.Proofs.ForkChoice.RstsDirectCallSteps
import all EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.ConfirmedCalls

/-!
# Proofs: the members of a call's walk covered, on rsts runs

A call confirms each member of its walk, from its start up to its stored root.

Every up-to-date honest head from the call to a horizon then descends from each member.

Each head is that of a store whose validator meets the receiver condition since `since`.

Otherwise two honest stores collide, or historical, cross-store or held-state evidence holds.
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

/-! ## The members of a call's walk -/

open Framework.RealStsMulticastMultisetLog Classical in
/-- Every up-to-date honest head from a call to the horizon descends from each member of its walk.

Each head is that of a store whose validator meets the receiver condition since `since`.

Otherwise one of the five evidence alternatives holds.

An induction on time and along the walk covers the members one by one. -/
theorem walkMembers_cover_direct
    {since : ℕ} (ctx : StepCtx x pre Δ ΔW ΔR limit since horizon anchorEpoch u events firstSlot)
    (unforgeable : UnforgeableOnRun x) (noCut : NoCrashDuring x.toObservedRun)
    -- The stores read up to the horizon agree on their selected checkpoints and finality.
    (agree : SelectedCheckpointsAgree x horizon limit)
    (finality : ∀ a b i j la lb ta tb, (x.cfg i).nodes a = some la →
      (x.cfg i).clock a = some ta → ta ≤ limit → (x.cfg j).nodes b = some lb →
      (x.cfg j).clock b = some tb → tb ≤ limit →
      ∀ second : Checkpoint, (second = lb.st.state.justifiedCheckpoint ∨
        second = lb.st.state.unrealizedJustifiedCheckpoint) →
      la.st.state.finalizedCheckpoint.epoch ≤ second.epoch →
      lb.st.state.getCheckpointBlock second.root la.st.state.finalizedCheckpoint.epoch =
        .ok la.st.state.finalizedCheckpoint.root)
    -- They hold the same block at each root they both hold.
    (blocks : ∀ a b i j la lb ta tb, (x.cfg i).nodes a = some la → (x.cfg i).clock a = some ta →
      ta ≤ limit → (x.cfg j).nodes b = some lb → (x.cfg j).clock b = some tb → tb ≤ limit →
      ∀ (r : Root) (left right : BeaconBlock preset fork),
      la.st.state.blocks[r]? = some left → lb.st.state.blocks[r]? = some right → left = right)
    -- The quorums drift within the horizon.
    (quorum : QuorumDriftWithin x horizon limit)
    (forkWindow : ∀ next ∈ config.nextFork fork, horizon.toNat < next.2.toNat)
    -- Each call of the list is a tick of the caller, read right before the tick.
    (callTicks : ∀ (j : ℕ) m, events[j]? = some m → x.lbl m = .tick u)
    {i n : ℕ} {fcr after : FastConfirmationStore}
    (calls : CallAt x u optimistic events (getFastConfirmationStore anchor) i n fcr after)
    {ln : Local _ _ _} (known : (x.cfg n).nodes u = some ln) {tn : ℕ}
    (clock : (x.cfg n).clock u = some tn) (nBound : tn ≤ limit)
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
    (startCovers : HonestHeadsCover x 0 ΔW start since tn (limit + 1))
    (inputs : CallCheckpointInputs x 0 ΔW since 0 anchor.finalizedCheckpoint.root u n after head
      start after.confirmedRoot limit)
    (holds : HonestHoldsFrom x 0 ΔW after.confirmedRoot since tn limit)
    (onChainAll : ∀ member ∈ chain ++ [after.confirmedRoot],
      ∀ (block parent : BeaconBlock preset fork),
      ln.st.state.block member = .ok block →
      ln.st.state.block block.parentRoot = .ok parent →
      SourceOnParentChain ln.st.state after.currentEpochObservedJustifiedCheckpoint
        block.parentRoot parent)
    -- The covers read receivers since `since`, at most the anchor block's slot start.
    {anchorTime : UInt64}
    (anchorTimeOk : computeTimeAtSlotMs config genesisTimeMs anchorBlock.slot = .ok anchorTime)
    (sinceAnchor : since ≤ anchorTime.toNat)
    -- The caller is after its restarts by the catch-up bound at the call.
    (callerRestarts : RestartsBefore x 0 ΔW n u)
    -- It is up at each slot start after `since`, up to the call.
    (callerUpAtCall : UpAtSlotStarts x u since tn)
    -- It is restarted long enough before its ticks at those slot starts.
    (callerRestartsAtCall : RestartsFromSlots x 0 ΔW u since tn)
    -- At each rollover the caller is read right after a tick, meeting the receiver condition.
    --
    -- It is up after its justified slots, and restarted long enough before its ticks there.
    (rolloverReads : ∀ l, (x.cfg n).nodes u = some l →
      ∀ (target : Checkpoint) (nextEpoch : Epoch) (first : Slot) (begin : UInt64),
      l.st.state.getCurrentTarget config head.root = .ok target →
      addChecked target.epoch 1 = .ok nextEpoch →
      computeStartSlotAtEpoch preset nextEpoch = .ok first →
      computeTimeAtSlotMs config genesisTimeMs first = .ok begin → begin.toNat ≤ limit →
      ∀ k lk, x.lbl k = .tick u → (x.cfg (k + 1)).nodes u = some lk →
      (x.cfg (k + 1)).clock u = some begin.toNat →
      ReceiverCondition x 0 ΔW u since k begin.toNat ∧
        UpAfterJustifiedSlots x u lk.st.state begin.toNat ∧
        RestartsAfterJustifiedSlots x 0 ΔW u lk.st.state begin.toNat)
    -- The caller is up at a step where its clock reads the start of the epoch after the call's.
    (rolloverUp : ∀ epoch, ln.st.state.getCurrentStoreEpoch config = .ok epoch →
      ∀ (next : Epoch) (first : Slot) (begin : UInt64), addChecked epoch 1 = .ok next →
      computeStartSlotAtEpoch preset next = .ok first →
      computeTimeAtSlotMs config genesisTimeMs first = .ok begin →
      ∃ i, (x.cfg i).clock u = some begin.toNat ∧ (x.cfg i).nodes u ≠ none ∧
        u ∉ (x.cfg i).crashed)
    -- The caller restarted long enough before each of its ticks reading that start.
    (rolloverRestarts : ∀ epoch, ln.st.state.getCurrentStoreEpoch config = .ok epoch →
      ∀ (next : Epoch) (first : Slot) (begin : UInt64), addChecked epoch 1 = .ok next →
      computeStartSlotAtEpoch preset next = .ok first →
      computeTimeAtSlotMs config genesisTimeMs first = .ok begin →
      ∀ m, x.lbl m = .tick u → (x.cfg (m + 1)).clock u = some begin.toNat →
        RestartsBefore x 0 ΔW m u)
    -- The caller came online by `since`, and is up at each slot start after it, up to that start.
    {oc tc : ℕ} (callOnline : ComesOnlineAt x u oc tc) (callStarted : tc ≤ since)
    (callUp : ∀ epoch, ln.st.state.getCurrentStoreEpoch config = .ok epoch →
      ∀ (next : Epoch) (first : Slot) (begin : UInt64), addChecked epoch 1 = .ok next →
      computeStartSlotAtEpoch preset next = .ok first →
      computeTimeAtSlotMs config genesisTimeMs first = .ok begin →
      UpAtSlotStarts x u since begin.toNat)
    -- It is restarted long enough before its ticks at those slot starts.
    (callRestartsAt : ∀ epoch, ln.st.state.getCurrentStoreEpoch config = .ok epoch →
      ∀ (next : Epoch) (first : Slot) (begin : UInt64), addChecked epoch 1 = .ok next →
      computeStartSlotAtEpoch preset next = .ok first →
      computeTimeAtSlotMs config genesisTimeMs first = .ok begin →
      RestartsFromSlots x 0 ΔW u since begin.toNat)
    -- A validator up and honest from the call epoch's first slot is up at its duties there.
    (callDutiesUp : ∀ epoch, ln.st.state.getCurrentStoreEpoch config = .ok epoch →
      ∀ (epochStart : Slot) (epochBegin : UInt64),
      computeStartSlotAtEpoch preset epoch = .ok epochStart →
      computeTimeAtSlotMs config genesisTimeMs epochStart = .ok epochBegin →
      ∀ v ∈ UpHonest x (epochBegin.toNat - ΔW) limit, ∀ slot index deadline,
      assignment.committee v slot = some index →
      IsAttestationDeadline fork config genesisTimeMs slot deadline →
      computeEpochAtSlot preset slot = epoch →
      ∃ i, (x.cfg i).clock v = some deadline ∧ (x.cfg i).nodes v ≠ none ∧
        v ∉ (x.cfg i).crashed)
    -- Each counted validator is up where its clock reads each of its deadlines in the window.
    --
    -- The window ends at the slot before the current slot of a store read at or after `limit`.
    (dutiesUp : ∀ w m lw tw (referenceSlot finish : Slot), (x.cfg m).nodes w = some lw →
      (x.cfg m).clock w = some tw → limit ≤ tw →
      UpToDate config checks sources tw lw.st.view lw.st.state →
      lw.st.state.getCurrentSlot config = .ok referenceSlot →
      subChecked referenceSlot 1 = .ok finish →
      ∀ v ∈ UpHonest x (since - ΔW) limit, UpAtSlotStarts x v since limit →
      ∀ s committeeIndex, slot ≤ s → s ≤ finish →
      assignment.committee v s = some committeeIndex →
      ∀ deadline, IsAttestationDeadline fork config genesisTimeMs s deadline →
        ∃ i, (x.cfg i).clock v = some deadline ∧ (x.cfg i).nodes v ≠ none ∧
          v ∉ (x.cfg i).crashed) :
    (∀ m ∈ chain ++ [after.confirmedRoot], HonestHeadsCover x 0 ΔW m since tn (limit + 1)) ∨
      Bad x pre limit := by
  have callTick := callTicks i n calls.2.1
  have upToDate := ctx.upToDate n (List.mem_of_getElem? calls.2.1) ln tn known clock
  obtain ⟨slot', begin, slotOk', index, beginOk, atClock⟩ := ctx.atSlots i n ln calls.2.1 known
  obtain rfl : slot = slot' := Except.ok.inj (slotOk.symm.trans slotOk')
  have timeEq : tn = begin.toNat := Option.some.inj (clock.symm.trans atClock)
  obtain ⟨-, recent, realizedHead, memberObligations⟩ :=
    obligations ln known head slot start source chain later headOk slotOk selects sourceOk walked
  obtain ⟨anchorTime', signLo, anchorTimeOk', signLoAnchor, signLoSince, signRoom, signed⟩ :=
    ctx.signedAll
  obtain rfl : anchorTime' = anchorTime := Except.ok.inj (anchorTimeOk'.symm.trans anchorTimeOk)
  have sinceRoom : ΔW ≤ since := signRoom.trans signLoSince
  have maxLookahead : 1 ≤ preset.MAX_SEED_LOOKAHEAD.toNat := by
    have : 3 ≤ preset.MAX_SEED_LOOKAHEAD.toNat := ctx.exitWindow
    omega
  have callerReached := (reachable_direct x (fun _ => Store.Reachable.anchor ctx.anchored) n u ln
    known).1
  -- The caller's record right after its tick: the same store at the same reading, up to date.
  obtain ⟨l', knownAfter, clockAfter, sameState, -⟩ :=
    caller_after_tick_direct x callTick known clock upToDate
  have upToDateAfter := store_upToDate_with_record_before_of_before_direct x callTick known clock
    upToDate knownAfter
  -- The root is viable at each covered time, unless stores collide or evidence holds.
  by_cases collision : HonestCollision x limit
  · exact .inr (.inl collision)
  by_cases historical : HistoricalDirectSafetyEvidence x pre limit
  · exact .inr (.inr (.inl historical))
  by_cases heldEvidence : HeldStateFinalityEvidence x pre limit
  · exact .inr (.inr (.inr (.inr (.inr heldEvidence))))
  by_cases cross : CrossStoreJustifiedEvidence x pre limit
  · exact .inr (.inr (.inr (.inr (.inl cross))))
  have rootViable : ∀ T, tn ≤ T → T ≤ limit →
      HonestHeadsCover x 0 ΔW after.confirmedRoot since tn T →
      RootViableAt x 0 ΔW after.confirmedRoot since T (computeEpochAtSlot preset slot) :=
    fun T low high covers =>
    (rootViableAt_of_checked_or_evidence_direct x unforgeable noCut ctx.hclock ctx.hacts pre
      ctx.pos ctx.delivery ctx.relays ctx.slots ctx.admitted ctx.fits ctx.prompt ctx.votes
      ctx.windows ctx.fit ctx.ring ctx.incrementPositive ctx.anchored ctx.anchorSlot
      ctx.anchorBoundary ctx.anchorEpochOk ctx.bounded ctx.roots ctx.absent ctx.pinned
      anchorTimeOk signLoAnchor signLoSince signRoom signed quorum ctx.unslashed ctx.terminal
      ctx.anchorGenesis ctx.parameters ctx.genesis ctx.heldEarly ctx.enough ctx.included
      ctx.ceiling ctx.scoreFits ctx.weights ctx.supply callTick known clock callerRestarts
      callerUpAtCall callerRestartsAtCall upToDate slotOk beginOk timeEq headOk inputs walked
      recent realizedHead startCovers holds T low high covers ctx.room rolloverReads rolloverUp
      rolloverRestarts callOnline callStarted callUp callRestartsAt callDutiesUp).resolve_right
      (not_or.mpr ⟨collision, not_or.mpr ⟨historical, not_or.mpr ⟨heldEvidence, cross⟩⟩⟩)
  -- The start's recent historical root, from the call invariant at the start.
  obtain ⟨epoch, -, -, startEpoch, epochOk, -, -, startEpochOk, recentStart, -⟩ := checked
  obtain ⟨historical, historicalEpoch, epochStart, epochStartTime, startBelow,
    historicalEpochOk, near, epochStartOk, epochStartTimeOk, historyCovers⟩ :=
    (startInv ln known).2.1 epoch startEpoch epochOk startEpochOk recentStart
  obtain ⟨_, historicalKnown, -⟩ := ConfirmedCalls.found_of_blockEpoch historicalEpochOk
  have epochEq := Store.getCurrentStoreEpoch_eq slotOk epochOk
  -- The call's epoch starts after the anchor block's slot start, so after `since`.
  have sinceEpoch : since ≤ epochStartTime.toNat := by
    have epochLt :
        (getCurrentEpoch anchorState).toNat < (computeEpochAtSlot preset slot).toNat := by
      have mono : (computeEpochAtSlot preset firstSlot).toNat ≤
          (computeEpochAtSlot preset slot).toNat := by
        simp only [computeEpochAtSlot, UInt64.toNat_div]
        exact Nat.div_le_div_right (by omega)
      have := UInt64.lt_iff_toNat_lt.mp ctx.anchorEpochBefore
      omega
    have anchorLe : anchorBlock.slot ≤ epochStart := UInt64.le_iff_toNat_le.mpr (by
      have startNat := (computeStartSlotAtEpoch_ok_iff.mp (epochEq ▸ epochStartOk)).2
      rw [getCurrentEpoch_toNat, ← ctx.anchorSlot] at epochLt
      have := Nat.lt_mul_of_div_lt epochLt ctx.positive
      omega)
    obtain ⟨anchorTime', anchorTimeOk', -, anchorLeStart⟩ :=
      exists_timeAtSlotMs_of_le anchorLe epochStartTimeOk
    rw [anchorTimeOk, Except.ok.injEq] at anchorTimeOk'
    subst anchorTime'
    have := UInt64.le_iff_toNat_le.mp anchorLeStart
    omega
  have walkedAll : ln.st.state.getAncestorRoots head.root start =
      .ok ((chain ++ [after.confirmedRoot]) ++ later) := by
    simpa using walked
  -- An induction on time and along the walk.
  refine walk_covers_direct (chain ++ [after.confirmedRoot])
    (ConfirmedCalls.parentOrSelf ln.st.state) (ConfirmedCalls.parentOrSelf_of_walk walkedAll)
    startCovers ?_
  intro T hT earlier m hm parentCovers
  by_cases early : T + 1 ≤ tn
  · exact .inl fun _ low high => absurd high (by omega)
  have callerTime : tn ≤ T := by omega
  have collisionAt : HonestCollision x T → HonestCollision x limit :=
    fun ⟨a, b, i, j, la, lb, ta, tb, ki, ci, ti, kj, cj, tj, rest⟩ =>
      ⟨a, b, i, j, la, lb, ta, tb, ki, ci, ti.trans hT, kj, cj, tj.trans hT, rest⟩
  have memWalk : m ∈ chain ++ after.confirmedRoot :: later := by
    rcases List.mem_append.mp hm with h | h
    · exact List.mem_append_left _ h
    · simp [List.mem_singleton.mp h]
  -- The member's reads, from its confirmation.
  obtain ⟨support, threshold, supportOk, thresholdOk, -⟩ :=
    Store.exists_threshold_lt_of_isOneConfirmed (confirmedAll m hm)
  obtain ⟨s, block, parent, boost, first, last, maximum, discount, adversary, sOk, blockOk,
    parentOk, boostOk, firstOk, lastOk, maximumOk, discountOk, adversaryOk⟩ :=
    Store.computeSafetyThreshold_eq_ok thresholdOk
  obtain rfl : slot = s := Except.ok.inj (slotOk.symm.trans sOk)
  obtain ⟨beforeBlock, participants, -, beforeOk, participantsOk, -, -⟩ :=
    Store.exists_stake_parentVotersOf_of_computeEmptySlotSupportDiscount blockOk parentOk
      firstOk discountOk
  obtain ⟨shift, margin, runReserve, earlyReads, reserveAll, late, newlyActive⟩ :=
    memberObligations m hm ln tn known clock block parent first last beforeBlock boost maximum
      support discount adversary participants blockOk parentOk boostOk firstOk lastOk beforeOk
      maximumOk participantsOk supportOk discountOk adversaryOk
  obtain ⟨r, mr, lr, tr, referenceSlot, finish, referenceKnown, referenceClock, referenceTime,
    referenceUpToDate, referenceSlotOk, finishOk⟩ := ctx.reference
  rw [show ConfirmedCalls.parentOrSelf ln.st.state m = block.parentRoot by
    simp [ConfirmedCalls.parentOrSelf, blockOk]] at parentCovers
  -- The parent's slot and the windows' start are after the anchor block's slot start.
  have memberHeld := Store.block_ok_iff.mp blockOk
  have parentHeld := Store.block_ok_iff.mp parentOk
  have parentBelow := callerReached.parentsBelow (UInt64.le_of_eq ctx.anchorSlot)
    (ctx.absent u n ln tn known clock nBound) m block parent memberHeld parentHeld
  have callerForward := ctx.forward_direct n known
  obtain ⟨callerSlot, callerSlotOk, callerBlocks, -⟩ :=
    callerForward.slots_le_current ctx.slots (UInt64.le_of_eq ctx.anchorSlot)
  rw [slotOk, Except.ok.injEq] at callerSlotOk
  subst callerSlotOk
  have notFuture := callerBlocks m block memberHeld
  have parentLe : parent.slot ≤ slot :=
    UInt64.le_of_lt (UInt64.lt_of_lt_of_le parentBelow notFuture)
  obtain ⟨parentTime, parentTimeOk, -, -⟩ := exists_timeAtSlotMs_of_le parentLe beginOk
  have anchorParent := callerReached.anchorSlot_le (UInt64.le_of_eq ctx.anchorSlot) parentHeld
  have sinceParent : since ≤ parentTime.toNat := by
    obtain ⟨anchorTime', anchorTimeOk', -, anchorLe⟩ :=
      exists_timeAtSlotMs_of_le anchorParent parentTimeOk
    rw [anchorTimeOk, Except.ok.injEq] at anchorTimeOk'
    subst anchorTime'
    have := UInt64.le_iff_toNat_le.mp anchorLe
    omega
  have firstNat := (addChecked_ok_iff.mp firstOk).2
  have firstLe : first ≤ slot := UInt64.le_iff_toNat_le.mpr (by
    have := UInt64.lt_iff_toNat_lt.mp (UInt64.lt_of_lt_of_le parentBelow notFuture)
    simp only [UInt64.toNat_one] at firstNat
    omega)
  obtain ⟨firstTime, firstTimeOk, -, -⟩ := exists_timeAtSlotMs_of_le firstLe beginOk
  have sinceFirst : since ≤ firstTime.toNat := by
    have parentFirst : parent.slot ≤ first := UInt64.le_iff_toNat_le.mpr (by
      simp only [UInt64.toNat_one] at firstNat
      omega)
    obtain ⟨parentTime', parentTimeOk', -, parentLe'⟩ :=
      exists_timeAtSlotMs_of_le parentFirst firstTimeOk
    rw [parentTimeOk, Except.ok.injEq] at parentTimeOk'
    subst parentTime'
    have := UInt64.le_iff_toNat_le.mp parentLe'
    omega
  -- The honest sets of the member's obligations start at `since`.
  have epochStartOk' : computeStartSlotAtEpoch preset (computeEpochAtSlot preset slot) =
      .ok epochStart := epochEq ▸ epochStartOk
  have loEq : min (min firstTime.toNat epochStartTime.toNat) since = since := by omega
  have sinceLimit : since ≤ limit := by
    have := epochStart_le_call ctx.positive beginOk epochStartOk' epochStartTimeOk
    omega
  have runReserve' := runReserve firstTime epochStart epochStartTime firstTimeOk epochStartOk'
    epochStartTimeOk
  have reserve := reserveAll r mr lr tr referenceSlot finish referenceKnown referenceClock
    referenceTime referenceUpToDate referenceSlotOk finishOk firstTime epochStart epochStartTime
    firstTimeOk epochStartOk' epochStartTimeOk
  have late' := late firstTime epochStart epochStartTime firstTimeOk epochStartOk'
    epochStartTimeOk
  rw [loEq] at runReserve' reserve late'
  -- The member's near exit bound at time T, or a collision.
  have onChain := onChainAll m hm block parent blockOk parentOk
  have within := source_within_direct ctx known clock nBound sourceOk parentOk onChain.1
  rcases receiverWindowExitsNear_of_sourceOnParentChain_direct x ctx.anchored ctx.anchorSlot
      ctx.positive ctx.exitWindow known clock callerTime sourceOk within parentOk firstOk onChain
      parentCovers with exits | collision
  swap
  · exact .inr (.inl (collisionAt collision))
  -- The member's walk relations in the caller's store.
  obtain ⟨-, startBlock, -, startFound, -⟩ :=
    Store.slot_lt_of_mem_getAncestorRoots walked (by simp) memWalk
  have startHeld := Store.block_ok_iff.mp startFound
  have headDescends : ln.st.state.isAncestor ⟨head.root, .pending⟩ ⟨m, .pending⟩ = .ok true := by
    obtain ⟨older, newer, split⟩ := List.append_of_mem memWalk
    exact (Store.parentRoot_of_getAncestorRoots (split ▸ walked) blockOk).2.1
  have historicalBelow := Store.isAncestor_trans startHeld historicalKnown
    (ConfirmedCalls.parent_above startHeld walked hm blockOk) startBelow
  have rootAbove := ConfirmedCalls.root_descends_of_walk walked hm
  -- Each member is viable wherever the root is.
  have viableAt : ∀ T', tn ≤ T' → T' ≤ T → HonestHeadsCover x 0 ΔW m since tn T' →
      RootViableAt x 0 ΔW m since T' (computeEpochAtSlot preset slot) := by
    intro T' low high _ w k l nodes hd tick receiverKnown receiverClock cond ready receiverHead
      tree
    have rootCovers : HonestHeadsCover x 0 ΔW after.confirmedRoot since tn T' :=
      (earlier after.confirmedRoot (by simp)).mono le_rfl le_rfl high
    have kHigh : T' ≤ limit := high.trans hT
    have below : l.st.state.isAncestor ⟨after.confirmedRoot, .pending⟩ ⟨m, .pending⟩ =
        .ok true :=
      Store.isAncestor_of_same_blocks
        (reachable_direct x (fun _ => Store.Reachable.anchor ctx.anchored) (k + 1) w l
          receiverKnown).1
        (fun r b c hb hc => blocks u w n (k + 1) ln l tn T' known clock nBound receiverKnown
          receiverClock kHigh r b c hb hc)
        memberHeld (callerReached.anchorSlot_le (UInt64.le_of_eq ctx.anchorSlot) memberHeld)
        (holds w k l T' tick receiverKnown receiverClock cond (by omega) kHigh ready) rootAbove
    -- A member below the justified block stays there; otherwise the root's epoch bound carries.
    rcases rootViable T' low kHigh rootCovers w k l nodes hd tick receiverKnown receiverClock cond
        ready receiverHead tree with above | ⟨inTree, early⟩
    · obtain ⟨_, memberFound⟩ := Store.held_of_isAncestor below
      obtain ⟨_, rootFound, -⟩ := Store.slot_le_of_isAncestor memberFound below
      exact .inl (Store.isAncestor_trans rootFound memberFound above below)
    · exact (Store.viable_of_ancestor tree below (.inr inTree)).imp_right fun memberIn =>
        ⟨memberIn, early⟩
  -- Each near receiver justified by the call's epoch reads the source checkpoint.
  have callerDescends : ln.st.state.isAncestor ⟨head.root, .pending⟩
      ⟨block.parentRoot, .pending⟩ = .ok true :=
    Store.isAncestor_trans memberHeld parentHeld headDescends
      (Store.isAncestor_pending_parent_of_slot_lt memberHeld parentHeld parentBelow)
  obtain ⟨headBlock, headHeld, -⟩ := Store.slot_le_of_isAncestor memberHeld headDescends
  obtain ⟨target, targetOk⟩ :=
    currentTarget_exists_direct ctx.toCallsCtx calls.2.1 known clock nBound headHeld
  have targetEpoch : target.epoch = computeEpochAtSlot preset slot :=
    (Store.epoch_eq_of_getCurrentTarget epochOk targetOk).trans epochEq
  have afterStart := anchor_time_lt_call_direct ctx.toCallsCtx calls.2.1 known clock
  obtain ⟨due, dueOk⟩ := ctx.fits.1
  have readsSinceOk : IsAttestationDeadline fork config genesisTimeMs parent.slot
      (parentTime.toNat + due.toNat) := ⟨parentTime, due, parentTimeOk, dueOk, rfl⟩
  have reads : NearJustifiedReadsSource x ΔW block.parentRoot parent u
      (parentTime.toNat + due.toNat) (n + 1) T after.currentEpochObservedJustifiedCheckpoint
      (computeEpochAtSlot preset slot) := by
    intro tu' callClock w k lw tw receiverHead receiverEpoch receiverKnown receiverClock low high
      antecedent receiverUpToDate receiverHeadOk receiverParent receiverDescends receiverEpochOk
      receiverNear boundLe
    obtain rfl : tu' = tn := Option.some.inj (callClock.symm.trans clockAfter)
    have kBound : tw ≤ limit := high.trans hT
    -- The receiver's last tick left its store, and was long enough after its restarts.
    obtain ⟨k₀, k₀Lt, tick, lastTick, lk, knownK, clockK, sameStateK, sub, readyK⟩ :=
      upToDate_at_last_tick_direct x receiverKnown receiverClock
        (show anchor.timeMs.toNat < tw by omega) receiverUpToDate
    have cond := antecedent k₀ k₀Lt tick lastTick lk knownK clockK sameStateK sub
    -- The receiver is justified at least at the source's epoch.
    have ordered := observed_epoch_le_justified_of_finality_direct ctx.toCallsCtx ctx.pos
      ctx.delivery ctx.hclock ctx.hacts ctx.relays ctx.admitted ctx.fits blocks finality
      callTicks calls known clock tick cond.1 knownK clockK low kBound readyK
    rw [sameStateK] at ordered
    refine .inl ⟨ordered, ?_⟩
    exact (justifiedRead_of_call_direct ctx.toCallsCtx agree ctx.bounded calls known clock nBound
      onChain parentHeld callerDescends targetOk (earlyReads target targetOk) receiverKnown
      receiverClock low kBound receiverUpToDate receiverHeadOk receiverParent receiverDescends
      receiverEpochOk receiverNear ordered (targetEpoch ▸ boundLe)).resolve_right collision
  -- The premises read up to the horizon, read up to the time T.
  have admittedT : BlocksAdmitted x 0 (ΔR + Δ) T :=
    fun v w a k lv lw tw kv kw cw le => ctx.admitted v w a k lv lw tw kv kw cw (le.trans hT)
  have votesT : ValidatedDutyVotes x T :=
    fun v s c d a b o t₀ on st le => ctx.votes v s c d a b o t₀ on st (le.trans hT)
  have windowsT : AssignmentWindowAgreement x T :=
    fun w k l t kn cl le => ctx.windows w k l t kn cl (le.trans hT)
  have boundedT : HonestStoreEpochsBounded x horizon T :=
    fun w k l t kn cl le => ctx.bounded w k l t kn cl (le.trans hT)
  have rootsT : HeldBlockStateRootsNonzero x T :=
    fun w k l t kn cl le => ctx.roots w k l t kn cl (le.trans hT)
  have unslashedT : HonestCountedStatesUnslashed x T :=
    fun w k l t st kn cl le => ctx.unslashed w k l t st kn cl (le.trans hT)
  have ceilingT : CheckpointStakeCeiling x (2 * 10 ^ 17) T :=
    fun w k l t kn cl le => ctx.ceiling w k l t kn cl (le.trans hT)
  have heldEarlyT : HeldStatesBeforeUpgrade x T :=
    fun w k l t kn cl le => ctx.heldEarly w k l t kn cl (le.trans hT)
  have enoughT : HeldRunStakeFloor x pre horizon T :=
    fun w k l t kn cl le => ctx.enough w k l t kn cl (le.trans hT)
  have terminalT : HeldTerminalStakeFloor x horizon T :=
    fun w k l t kn cl le => ctx.terminal w k l t kn cl (le.trans hT)
  have absentT : AnchorParentAbsent x T :=
    fun a k l t kn cl le => ctx.absent a k l t kn cl (le.trans hT)
  have membership := votersInHeadWindow_of_newlyActive_direct x ctx.anchored
    (UInt64.le_of_eq ctx.anchorSlot) ctx.positive ctx.minLookahead maxLookahead ctx.ring
    (fun w k l t kn cl low high => newlyActive w k l t kn cl low (high.trans hT))
  -- The late majority up to the time T counts a larger honest set.
  have lateT : LateDutyMajority x ΔW (computeEpochAtSlot preset parent.slot) since since tn T := by
    intro w k l t ep st kn cl low high ready epOk gap stOk
    obtain ⟨dutyEpoch, dutyBegin, next, beginTime, endTime, h₁, h₂, h₃, h₄, h₅, h₆, count⟩ :=
      late' w k l t ep st kn cl low (high.trans hT) ready epOk gap stOk
    refine ⟨dutyEpoch, dutyBegin, next, beginTime, endTime, h₁, h₂, h₃, h₄, h₅, h₆,
      Nat.lt_of_lt_of_le count (Nat.mul_le_mul_left 2 (stake_mono ?_))⟩
    intro v member
    simp only [Finset.mem_filter] at member ⊢
    exact ⟨member.1, UpHonest.mono member.2.1 le_rfl hT, member.2.2⟩
  have aligned := callerReached.checkpointState_aligned ctx.sound ctx.maxAligned sourceOk
  -- #4 reads the caller right after its tick, at the same store.
  rw [← sameState] at slotOk blockOk parentOk sourceOk maximumOk participantsOk supportOk
  rw [← sameState] at discountOk adversaryOk headDescends historicalBelow epochOk
  rw [← sameState] at historicalEpochOk headOk reserve onChain
  rcases sourceWindowReadsAbove_of_sourceOnParentChain_direct x ctx.anchored ctx.anchorSlot
      ctx.positive ctx.exitWindow knownAfter clockAfter callerTime sourceOk within parentOk onChain
      ceilingT (fun gloas => honestRegistries_of_room_direct x ctx.slots gloas ctx.anchored
        (UInt64.le_of_eq ctx.anchorSlot) ctx.sound boundedT (ctx.room gloas))
    with sourceReads | collision
  swap
  · exact .inr (.inl (collisionAt collision))
  -- The drift bound of the member's excess, from the reserve over the runs from the source.
  have drift := (windowMarginDriftNear_of_upRunDriftReserve_direct x ctx.hclock ctx.hacts
    ctx.anchored ctx.anchorSlot ctx.sound ctx.slots ctx.positive ctx.window ctx.roots
    ctx.unslashed ctx.bounded forkWindow knownAfter clockAfter nBound sourceOk onChain
    ((Nat.sub_le since ΔW).trans sinceLimit) runReserve').resolve_right collision
  -- The member's step at time T.
  rcases honestHeadsCover_of_viableAt_direct ctx.pos ctx.delivery ctx.hclock ctx.hacts ctx.relays
      unforgeable noCut ctx.slots ctx.minLookahead maxLookahead ctx.ring admittedT ctx.half
      votesT ctx.fits (Prompt.of_le_direct ctx.prompt hT) windowsT ctx.anchored ctx.sound
      ctx.anchorSlot ctx.anchorBoundary ctx.anchorGenesis callTick callerRestarts known
      knownAfter clockAfter upToDateAfter membership ⟨head, headOk, rfl⟩ slotOk beginOk timeEq
      blockOk parentOk sourceOk boostOk firstOk lastOk beforeOk maximumOk participantsOk within
      aligned ctx.increment supportOk discountOk adversaryOk margin callerTime sourceReads
      firstTimeOk parentTimeOk sinceParent sinceFirst le_rfl sinceRoom hT reserve referenceKnown
      referenceClock (hT.trans referenceTime) referenceUpToDate referenceSlotOk finishOk boundedT
      rootsT unslashedT ceilingT ctx.scoreFits ctx.parameters ctx.genesis pre heldEarlyT enoughT
      terminalT headDescends historicalBelow epochOk historicalEpochOk near epochStartOk
      epochStartTimeOk sinceEpoch (historyCovers.mono le_rfl le_rfl (by omega)) callOnline
      (callStarted.trans sinceEpoch) (callerUpAtCall.mono sinceEpoch le_rfl)
      (callerRestartsAtCall.mono sinceEpoch le_rfl) absentT parentCovers ctx.fit viableAt
      readsSinceOk reads exits lateT (drift.of_le_direct hT)
      (dutiesUp r mr lr tr referenceSlot finish referenceKnown referenceClock referenceTime
        referenceUpToDate referenceSlotOk finishOk) ctx.room with
    covered | collision | evidence
  · exact .inl covered
  · exact .inr (.inl (collisionAt collision))
  · exact .inr (.inr (.inl (historicalEvidence_of_le hT evidence)))

end EthLib.Consensus.Models.Network.Direct
