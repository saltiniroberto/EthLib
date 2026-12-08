module

public import EthLib.Consensus.Proofs.ForkChoice.RstsDirectWalkCover
import all EthLib.Consensus.Proofs.ForkChoice.RstsDirectObserved
import all EthLib.Consensus.Proofs.ForkChoice.RstsDirectCallSteps

/-!
# Proofs: the call invariant of a run of calls, on rsts runs

Each call of the fast confirmation rule by one honest validator keeps the call invariant.

The invariant then holds at each call of a run of consecutive calls up to a horizon.

The root stored by the last call is then on every later up-to-date honest head.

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

section

variable {x : Framework.RealStsMulticastMultisetLog.Exec
    (honestNode config checks sources anchorState anchorBlock assignment genesisTimeMs anchor)}
  {u : ValidatorIndex} {events : List ℕ} {firstSlot : Slot} {limit : ℕ}
  {optimistic : ℕ → OptimisticStore preset fork} {g : ForkedBeaconState preset}
  {Δ ΔW ΔR : ℕ} {horizon anchorEpoch : Epoch}

/-! ## The call step -/

open Framework.RealStsMulticastMultisetLog in
/-- One call of one honest validator keeps the call invariant, given it at every earlier call.

The invariant's covers read receivers that meet the receiver condition since `since`.

Otherwise one of the five evidence alternatives holds. -/
private theorem callInvariant_step_direct {pre : Run config checks g ⟨fork, anchorState⟩}
    {since : ℕ} (ctx : StepCtx x pre Δ ΔW ΔR limit since horizon anchorEpoch u events firstSlot)
    (unforgeable : UnforgeableOnRun x) (noCut : NoCrashDuring x.toObservedRun)
    -- An assumption on the run: before Altair its quorum drift is within each call's reserve.
    (beforeAltair : fork < .altair → QuorumDriftWithin x horizon limit)
    (band : preset.IncrementWithinUpwardBand)
    (withdrawDelay : 1 ≤ config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    (caps : CapOrder preset) (activation : ActivationWithinMaxEffective preset)
    (forkWindow : ∀ next ∈ config.nextFork fork, horizon.toNat < next.2.toNat)
    -- The covers read receivers since `since`, at most the anchor block's slot start.
    {anchorTime : UInt64}
    (anchorTimeOk : computeTimeAtSlotMs config genesisTimeMs anchorBlock.slot = .ok anchorTime)
    (sinceAnchor : since ≤ anchorTime.toNat)
    -- Each call of the list is a tick of the caller, read right before the tick.
    (callTicks : ∀ (j : ℕ) m, events[j]? = some m → x.lbl m = .tick u)
    -- At each call the caller is after its restarts by the catch-up bound.
    (callerRestarts : ∀ i n fcr after,
      CallAt x u optimistic events (getFastConfirmationStore anchor) i n fcr after →
      RestartsBefore x 0 ΔW n u)
    -- It is up at each slot start after `since`, up to each call.
    (callerUpAtCall : ∀ i n fcr after,
      CallAt x u optimistic events (getFastConfirmationStore anchor) i n fcr after →
      ∀ tn, (x.cfg n).clock u = some tn → UpAtSlotStarts x u since tn)
    -- It is restarted long enough before its ticks at those slot starts.
    (callerRestartsAtCall : ∀ i n fcr after,
      CallAt x u optimistic events (getFastConfirmationStore anchor) i n fcr after →
      ∀ tn, (x.cfg n).clock u = some tn → RestartsFromSlots x 0 ΔW u since tn)
    -- At each rollover after a call the caller is read right after a tick.
    --
    -- There it meets the receiver condition and is up after its justified slots.
    --
    -- It is restarted long enough before its ticks there.
    (rolloverReads : ∀ i n fcr after,
      CallAt x u optimistic events (getFastConfirmationStore anchor) i n fcr after →
      ∀ l (head : ForkChoiceNode), (x.cfg n).nodes u = some l →
      l.st.state.getHead config = .ok head →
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
    -- At each call the caller is up where its clock reads the start of the epoch after the call's.
    (rolloverUp : ∀ i n fcr after,
      CallAt x u optimistic events (getFastConfirmationStore anchor) i n fcr after →
      ∀ l, (x.cfg n).nodes u = some l →
      ∀ epoch, l.st.state.getCurrentStoreEpoch config = .ok epoch →
      ∀ (next : Epoch) (first : Slot) (begin : UInt64), addChecked epoch 1 = .ok next →
      computeStartSlotAtEpoch preset next = .ok first →
      computeTimeAtSlotMs config genesisTimeMs first = .ok begin →
      ∃ i, (x.cfg i).clock u = some begin.toNat ∧ (x.cfg i).nodes u ≠ none ∧
        u ∉ (x.cfg i).crashed)
    -- The caller restarted long enough before each of its ticks reading that start.
    (rolloverRestarts : ∀ i n fcr after,
      CallAt x u optimistic events (getFastConfirmationStore anchor) i n fcr after →
      ∀ l, (x.cfg n).nodes u = some l →
      ∀ epoch, l.st.state.getCurrentStoreEpoch config = .ok epoch →
      ∀ (next : Epoch) (first : Slot) (begin : UInt64), addChecked epoch 1 = .ok next →
      computeStartSlotAtEpoch preset next = .ok first →
      computeTimeAtSlotMs config genesisTimeMs first = .ok begin →
      ∀ m, x.lbl m = .tick u → (x.cfg (m + 1)).clock u = some begin.toNat →
        RestartsBefore x 0 ΔW m u)
    -- The caller came online by `since`, and is up at each slot start after it, up to that start.
    {oc tc : ℕ} (callOnline : ComesOnlineAt x u oc tc) (callStarted : tc ≤ since)
    (callUp : ∀ i n fcr after,
      CallAt x u optimistic events (getFastConfirmationStore anchor) i n fcr after →
      ∀ l, (x.cfg n).nodes u = some l →
      ∀ epoch, l.st.state.getCurrentStoreEpoch config = .ok epoch →
      ∀ (next : Epoch) (first : Slot) (begin : UInt64), addChecked epoch 1 = .ok next →
      computeStartSlotAtEpoch preset next = .ok first →
      computeTimeAtSlotMs config genesisTimeMs first = .ok begin →
      UpAtSlotStarts x u since begin.toNat)
    -- It is restarted long enough before its ticks at those slot starts.
    (callRestartsAt : ∀ i n fcr after,
      CallAt x u optimistic events (getFastConfirmationStore anchor) i n fcr after →
      ∀ l, (x.cfg n).nodes u = some l →
      ∀ epoch, l.st.state.getCurrentStoreEpoch config = .ok epoch →
      ∀ (next : Epoch) (first : Slot) (begin : UInt64), addChecked epoch 1 = .ok next →
      computeStartSlotAtEpoch preset next = .ok first →
      computeTimeAtSlotMs config genesisTimeMs first = .ok begin →
      RestartsFromSlots x 0 ΔW u since begin.toNat)
    -- A validator up and honest from a call epoch's first slot is up at its duties there.
    (callDutiesUp : ∀ i n fcr after,
      CallAt x u optimistic events (getFastConfirmationStore anchor) i n fcr after →
      ∀ l, (x.cfg n).nodes u = some l →
      ∀ epoch, l.st.state.getCurrentStoreEpoch config = .ok epoch →
      ∀ (epochStart : Slot) (epochBegin : UInt64),
      computeStartSlotAtEpoch preset epoch = .ok epochStart →
      computeTimeAtSlotMs config genesisTimeMs epochStart = .ok epochBegin →
      ∀ v ∈ UpHonest x (epochBegin.toNat - ΔW) limit, ∀ slot index deadline,
      assignment.committee v slot = some index →
      IsAttestationDeadline fork config genesisTimeMs slot deadline →
      computeEpochAtSlot preset slot = epoch →
      ∃ i, (x.cfg i).clock v = some deadline ∧ (x.cfg i).nodes v ≠ none ∧
        v ∉ (x.cfg i).crashed)
    -- Each counted validator is up where its clock reads each of its deadlines in a call's window.
    --
    -- The window ends at the slot before the current slot of a store read at or after `limit`.
    (dutiesUp : ∀ i n fcr after,
      CallAt x u optimistic events (getFastConfirmationStore anchor) i n fcr after →
      ∀ l (slot : Slot), (x.cfg n).nodes u = some l →
      l.st.state.getCurrentSlot config = .ok slot →
      ∀ w m lw tw (referenceSlot finish : Slot), (x.cfg m).nodes w = some lw →
      (x.cfg m).clock w = some tw → limit ≤ tw →
      UpToDate config checks sources tw lw.st.view lw.st.state →
      lw.st.state.getCurrentSlot config = .ok referenceSlot →
      subChecked referenceSlot 1 = .ok finish →
      ∀ v ∈ UpHonest x (since - ΔW) limit, UpAtSlotStarts x v since limit →
      ∀ s committeeIndex, slot ≤ s → s ≤ finish →
      assignment.committee v s = some committeeIndex →
      ∀ deadline, IsAttestationDeadline fork config genesisTimeMs s deadline →
        ∃ i, (x.cfg i).clock v = some deadline ∧ (x.cfg i).nodes v ≠ none ∧
          v ∉ (x.cfg i).crashed)
    {i n : ℕ} {fcr after : FastConfirmationStore}
    (calls : CallAt x u optimistic events (getFastConfirmationStore anchor) i n fcr after)
    {ln : Local _ _ _} (known : (x.cfg n).nodes u = some ln) {tn : ℕ}
    (clock : (x.cfg n).clock u = some tn) (nBound : tn ≤ limit)
    (obligations : CallObligations x ΔW since 0 limit u optimistic n fcr after)
    (earlier : ∀ i' < i, ∀ n' fcr' after',
      CallAt x u optimistic events (getFastConfirmationStore anchor) i' n' fcr' after' →
      CallInvariant x 0 ΔW since 0 limit anchor.finalizedCheckpoint.root u n'
        after'.confirmedRoot) :
    CallInvariant x 0 ΔW since 0 limit anchor.finalizedCheckpoint.root u n after.confirmedRoot ∨
      Bad x pre limit := by
  -- Honest justified checkpoints agree, or the cross-store justified evidence holds.
  rcases selectedCheckpointsAgree_or_evidence_direct x ctx.anchored ctx.anchorSlot ctx.roots
      ctx.absent ctx.parameters ctx.genesis pre ctx.heldEarly ctx.enough ctx.terminal with
    agree | evidence
  swap
  · exact .inr (.inr (.inr (.inr (.inl evidence))))
  -- Each store's finalized checkpoint is on the chain of each justified one, or evidence holds.
  rcases crossStoreFinality_or_evidence_direct x ctx.anchored ctx.anchorSlot ctx.anchorBoundary
      ctx.slots ctx.bounded ctx.roots ctx.absent ctx.parameters ctx.genesis pre ctx.heldEarly
      ctx.enough ctx.terminal with finality | evidence
  swap
  · exact .inr (.inr (.inr (.inl evidence)))
  -- Honest stores agree on blocks, or two collide.
  rcases blocksAgree_or_collision_direct x limit with blocks | collision
  swap
  · exact .inr (.inl collision)
  -- The stake of each call's voters drifts by at most the call's reserve.
  have quorum : QuorumDriftWithin x horizon limit := by
    -- Before Altair the premise supplies the bound.
    by_cases altair : .altair ≤ fork
    swap
    · exact beforeAltair (Nat.lt_of_not_le altair)
    have maxLookahead : 1 ≤ preset.MAX_SEED_LOOKAHEAD.toNat := by
      have : 3 ≤ preset.MAX_SEED_LOOKAHEAD.toNat := ctx.exitWindow
      omega
    have bls := ctx.bls
    subst bls
    exact quorumDriftWithin_direct x ctx.anchored ctx.anchorSlot ctx.slots ctx.positive
      ctx.genesis pre ctx.room altair forkWindow ctx.bounded maxLookahead band withdrawDelay caps
      activation
  have anchorFacts := anchor_facts_direct ctx
  have member : n ∈ events := List.mem_of_getElem? calls.2.1
  have callTick := callTicks i n calls.2.1
  -- The call reads the caller's record at its step.
  have called : ln.st.state.onFastConfirmation config (optimistic n) fcr = .ok after := by
    have read : stateOf (fun _ => anchor) (x.cfg n) u = ln.st.state := by
      simp [stateOf, known]
    rw [← read]
    exact calls.2.2.2
  obtain ⟨head, slot, start0, headOk, slotOk, selects, result⟩ :=
    Store.onFastConfirmation_checked called
  -- The start is the previous call's stored root, the finalized root or the observed justified one.
  --
  -- The selected start keeps the invariant and, for a walk, covers from the call on.
  have startFacts : (CallInvariant x 0 ΔW since 0 limit anchor.finalizedCheckpoint.root u n
        start0 ∧ HonestHeadsCover x 0 ΔW start0 since tn (limit + 1)) ∨
      Bad x pre limit ∨
      (start0 = ln.st.state.finalizedCheckpoint.root ∧
        CallInvariant x 0 ΔW since 0 limit anchor.finalizedCheckpoint.root u n start0 ∧
        (ln.st.state.finalizedCheckpoint = anchor.finalizedCheckpoint →
          HonestHeadsCover x 0 ΔW start0 since tn (limit + 1))) := by
    obtain ⟨base, baseCase, startCase⟩ := selects
    rcases startCase with ⟨rfl, _⟩ | ⟨rfl, replaces⟩
    · rcases baseCase with ⟨rfl, _⟩ | ⟨rfl, _⟩
      · exact .inl (carried_facts_direct ctx calls known clock nBound earlier)
      · refine .inr (.inr ⟨rfl, finalized_invariant_direct ctx blocks finality anchorFacts member
          callTick known clock nBound, fun same => ?_⟩)
        rw [same]
        exact (anchorFacts n member ln tn known clock nBound).2
    · rcases observed_facts_direct ctx unforgeable agree finality
          (fun n member ln tn known clock bound => (anchorFacts n member ln tn known clock bound).1)
          callTicks calls known clock nBound slotOk replaces with facts | bad
      · exact .inl facts
      · exact .inr (.inl bad)
  -- The call's stored root is its start, or a root on the walk from its head to that start.
  rcases result with same | ⟨-, checked, source, chain, later, sourceOk, walked, confirmedAll⟩
  · -- No walk: the stored root is the selected start.
    rw [same]
    rcases startFacts with facts | bad | ⟨_, inv, _⟩
    · exact .inl facts.1
    · exact .inr bad
    · exact .inl inv
  -- A walk: the start's facts, then the walk's inputs, holding, coverage and invariant.
  have startBoth : (CallInvariant x 0 ΔW since 0 limit anchor.finalizedCheckpoint.root u n
        start0 ∧ HonestHeadsCover x 0 ΔW start0 since tn (limit + 1)) ∨
      Bad x pre limit := by
    rcases startFacts with facts | bad | ⟨rfl, inv, covers⟩
    · exact .inl facts
    · exact .inr bad
    · exact .inl ⟨inv, covers (finalized_start_anchor_direct ctx known clock nBound checked)⟩
  rcases startBoth with ⟨startInv, startCovers⟩ | bad
  swap
  · exact .inr bad
  have inputs := walk_inputs_direct ctx unforgeable noCut calls callTick known clock nBound headOk
    slotOk selects checked sourceOk walked confirmedAll obligations startInv anchorTimeOk
    sinceAnchor
  -- The anchor block's slot starts before the call, so `since` is before it.
  have sinceBefore : since < tn := by
    have afterStart := anchor_time_lt_call_direct ctx.toCallsCtx calls.2.1 known clock
    obtain ⟨genesisEq, anchorTimeEq⟩ := getForkchoiceStore_timeMs ctx.anchored
    rw [genesisEq, ctx.anchorGenesis, ← ctx.anchorSlot, anchorTimeOk] at anchorTimeEq
    have := congrArg UInt64.toNat (Except.ok.inj anchorTimeEq)
    omega
  rcases walk_holds_direct ctx unforgeable noCut calls callTick known clock nBound headOk slotOk
      selects checked sourceOk walked confirmedAll obligations sinceBefore with holds | bad
  swap
  · exact .inr bad
  have onChainAll := sourceOnParentChain_of_walk_direct ctx.anchored ctx.sound ctx.anchorSlot
    ctx.anchorBoundary ctx.slots ctx.positive ctx.long ctx.window ctx.roots ctx.absent
    ctx.anchorEpochBefore ctx.atSlots calls known clock nBound headOk slotOk selects checked walked
  -- Each walked member is covered from the call to the horizon, from the coverage of its parent.
  rcases walkMembers_cover_direct ctx unforgeable noCut agree finality blocks quorum forkWindow
      callTicks calls known clock nBound headOk slotOk selects checked sourceOk walked
      confirmedAll obligations startInv startCovers inputs holds onChainAll anchorTimeOk
      sinceAnchor (callerRestarts i n fcr after calls) (callerUpAtCall i n fcr after calls tn clock)
      (callerRestartsAtCall i n fcr after calls tn clock)
      (fun l known' => rolloverReads i n fcr after calls l head known'
        (Option.some.inj (known'.symm.trans known) ▸ headOk))
      (rolloverUp i n fcr after calls ln known)
      (rolloverRestarts i n fcr after calls ln known) callOnline callStarted
      (callUp i n fcr after calls ln known) (callRestartsAt i n fcr after calls ln known)
      (callDutiesUp i n fcr after calls ln known)
      (dutiesUp i n fcr after calls ln slot known slotOk) with covers | bad
  swap
  · exact .inr bad
  exact .inl (walk_invariant_direct ctx calls known clock headOk slotOk checked walked confirmedAll
    startInv inputs (covers after.confirmedRoot (by simp)))

/-! ## The call invariant at each call of a run -/

open Framework.RealStsMulticastMultisetLog in
/-- The call invariant holds at each call of one honest validator by the limit, or evidence holds.

The invariant's covers read receivers that meet the receiver condition since `since`.

The alternatives are a collision of two honest stores and four kinds of accountable-safety evidence.

Before Altair it assumes the quorum drift bound, which also accepts a collision of honest stores.
-/
theorem callInvariant_of_run_direct {since : ℕ}
    -- The execution verifies signatures with BLS, as the pulled-up head state of the rule does.
    (pre : Run config checks g ⟨fork, anchorState⟩) (bls : checks = .bls)
    (anchorGenesis : secondsToMilliseconds anchorState.genesisTime = genesisTimeMs)
    -- The network delivers within `Δ` and relays blocks within `ΔR`.
    --
    -- Clocks read real time, and steps act within no skew.
    (pos : 0 < Δ) (delivery : Delivery x 0 Δ ΔW) (hclock : ClockAtTime x.toObservedRun)
    (hacts : ActsWithinSkew 0 x.toObservedRun) (relays : RelaysWithin IsBlockOrEnvelope ΔR x)
    -- No message carries a forged honest statement, and no crash cuts a step short.
    (unforgeable : UnforgeableOnRun x) (noCut : NoCrashDuring x.toObservedRun)
    (slots : 0 < config.SLOT_DURATION_MS)
    (minLookahead : 1 ≤ preset.MIN_SEED_LOOKAHEAD.toNat)
    (exitWindow : preset.SeedLookaheadAtLeastThree)
    (ring : preset.MIN_SEED_LOOKAHEAD.toNat + 3 < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    -- From Gloas, the anchor's registry leaves room up to the horizon, an assumption on the anchor.
    --
    -- Like the weak-head bound below, it says nothing before Gloas.
    (room : .glamsterdam ≤ fork → AnchorRegistryRoom preset anchorState horizon)
    -- From Gloas the head weights of the configuration fit, a configuration fact.
    (weights : .glamsterdam ≤ fork → config.HeadWeightsFit preset (2 * 10 ^ 17))
    -- From Gloas, honest justified states through the limit bound each weak-head weight.
    --
    -- The bound is 2·10^17 Gwei, and this assumption says nothing before Gloas.
    (supply : .glamsterdam ≤ fork → CheckpointHeadWeightCeiling x (2 * 10 ^ 17) limit)
    (admitted : BlocksAdmitted x 0 (ΔR + Δ) limit)
    (half : 2 * config.CONFIRMATION_BYZANTINE_THRESHOLD.toNat ≤ 100)
    (long : 1 < preset.SLOTS_PER_EPOCH)
    -- The maximum effective balances of the preset are aligned, as they are on mainnet and minimal.
    (maxAligned : MaxEffectiveBalancesAligned preset)
    (votes : ValidatedDutyVotes x limit) (fits : DelayFits fork config genesisTimeMs (ΔR + Δ))
    (prompt : Prompt x limit) (windows : AssignmentWindowAgreement x limit)
    (fit : config.CommitteeWindowsFit preset)
    (anchored : getForkchoiceStore config anchorState anchorBlock = .ok anchor)
    (anchorSlot : anchorBlock.slot = anchorState.slot)
    (anchorBoundary : isStartSlotAtEpoch preset anchorBlock.slot = .ok true)
    (anchorEpochOk : anchor.justifiedCheckpoint.epoch = anchorEpoch)
    (increment : preset.EFFECTIVE_BALANCE_INCREMENT.toNat % 100 = 0)
    (bounded : HonestStoreEpochsBounded x horizon limit)
    (roots : HeldBlockStateRootsNonzero x limit)
    (unslashed : HonestCountedStatesUnslashed x limit)
    (ceiling : CheckpointStakeCeiling x (2 * 10 ^ 17) limit)
    (scoreFits : config.ProposerScoreFits preset (2 * 10 ^ 17))
    (parameters : DirectSafety.Parameters preset) (genesis : Genesis config checks g)
    (enough : HeldRunStakeFloor x pre horizon limit)
    (terminal : HeldTerminalStakeFloor x horizon limit)
    (absent : AnchorParentAbsent x limit)
    -- An assumption on the run outside Electra up to Gloas: each call's justification is pinned.
    (pinned : ¬ (.pectra ≤ fork ∧ fork < .glamsterdam) → JustifiedPinned x anchorEpoch 0 0 limit)
    -- An assumption on the run from Electra up to Gloas: the pin, or the guard and preset facts.
    --
    -- With the guard, the preset facts and the other premises, the pin follows without evidence.
    --
    -- The preset facts hold on mainnet and minimal.
    (pinOrGuard : .pectra ≤ fork → fork < .glamsterdam →
      JustifiedPinned x anchorEpoch 0 0 limit ∨ (PinGuarded x limit ∧ PinPresetFacts preset))
    -- An assumption on the run: the anchor's latest header is the anchor block's.
    --
    -- Its state root is zero.
    --
    -- The anchor store checks neither condition.
    (anchorHeader : anchorState.latestBlockHeader.slot = anchorBlock.slot ∧
      anchorState.latestBlockHeader.proposerIndex = anchorBlock.proposerIndex ∧
      anchorState.latestBlockHeader.parentRoot = anchorBlock.parentRoot ∧
      SszType.hashTreeRoot anchorBlock.body = .ok anchorState.latestBlockHeader.bodyRoot)
    (anchorZero : anchorState.latestBlockHeader.stateRoot = Vector.replicate 32 0)
    -- The inclusion delay is positive on mainnet and minimal.
    (delay : preset.InclusionDelayPositive)
    -- The covers read receivers since `since`, at most the anchor block's slot start.
    {anchorTime : UInt64}
    (anchorTimeOk : computeTimeAtSlotMs config genesisTimeMs anchorBlock.slot = .ok anchorTime)
    (sinceAnchor : since ≤ anchorTime.toNat)
    -- An assumption on the run: Byzantine stake is under two thirds in each vote-counting state.
    --
    -- It holds after the anchor's justified epoch.
    --
    -- It buys the honest signer of each later justification.
    --
    -- Its honest validators are up and honest from `ΔW` before `signLo` to the limit.
    --
    -- They are up at each slot start after `since`, up to the limit.
    {signLo : ℕ} (signLoAnchor : signLo ≤ anchorTime.toNat) (signLoSince : signLo ≤ since)
    (signRoom : ΔW ≤ signLo)
    (byzantine : ByzantineCountedStake x anchorEpoch (signLo - ΔW) since 0 limit)
    -- An assumption on the run: before Altair its quorum drift is within each call's reserve.
    (beforeAltair : fork < .altair → QuorumDriftWithin x horizon limit)
    (band : preset.IncrementWithinUpwardBand)
    (withdrawDelay : 1 ≤ config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    (caps : CapOrder preset) (activation : ActivationWithinMaxEffective preset)
    (forkWindow : ∀ next ∈ config.nextFork fork, horizon.toNat < next.2.toNat)
    (included : TargetIncluded x 0 ΔW since limit) (stale : StaleHeadVotersInWindow x limit)
    -- An honest store is up to date at or after the limit, and its slot has a checked predecessor.
    (reference : ∃ w m lw tw, ∃ referenceSlot finish : Slot, (x.cfg m).nodes w = some lw ∧
      (x.cfg m).clock w = some tw ∧ limit ≤ tw ∧
      UpToDate config checks sources tw lw.st.view lw.st.state ∧
      lw.st.state.getCurrentSlot config = .ok referenceSlot ∧
      subChecked referenceSlot 1 = .ok finish)
    -- An assumption on the run: the first slot's epoch is at least two.
    --
    -- It is also after the epoch of the anchor state.
    (confirmationEpoch : 2 ≤ computeEpochAtSlot preset firstSlot)
    (anchorEpochBefore : getCurrentEpoch anchorState < computeEpochAtSlot preset firstSlot)
    -- The caller's store is up to date at each call, at its own clock there.
    (upToDate : ∀ n ∈ events, ∀ l t, (x.cfg n).nodes u = some l → (x.cfg n).clock u = some t →
      UpToDate config checks sources t l.st.view l.st.state)
    -- The calls are at the starts of consecutive slots from the first slot.
    (atSlots : ∀ i n l, events[i]? = some n → (x.cfg n).nodes u = some l → ∃ slot begin,
      l.st.state.getCurrentSlot config = .ok slot ∧
      slot.toNat = firstSlot.toNat + i ∧
      computeTimeAtSlotMs config genesisTimeMs slot = .ok begin ∧
      (x.cfg n).clock u = some begin.toNat)
    -- Each call assumes its obligations.
    --
    -- Only the calls up to this one are read, so the run may end at this call.
    (obligations : ∀ i n fcr after,
      CallAt x u optimistic events (getFastConfirmationStore anchor) i n fcr after →
      CallObligations x ΔW since 0 limit u optimistic n fcr after)
    -- Each call of the list is a tick of the caller, read right before the tick.
    (callTicks : ∀ (j : ℕ) m, events[j]? = some m → x.lbl m = .tick u)
    -- At each call the caller is after its restarts by the catch-up bound.
    (callerRestarts : ∀ i n fcr after,
      CallAt x u optimistic events (getFastConfirmationStore anchor) i n fcr after →
      RestartsBefore x 0 ΔW n u)
    -- It is up at each slot start after `since`, up to each call.
    (callerUpAtCall : ∀ i n fcr after,
      CallAt x u optimistic events (getFastConfirmationStore anchor) i n fcr after →
      ∀ tn, (x.cfg n).clock u = some tn → UpAtSlotStarts x u since tn)
    -- It is restarted long enough before its ticks at those slot starts.
    (callerRestartsAtCall : ∀ i n fcr after,
      CallAt x u optimistic events (getFastConfirmationStore anchor) i n fcr after →
      ∀ tn, (x.cfg n).clock u = some tn → RestartsFromSlots x 0 ΔW u since tn)
    -- At each rollover after a call the caller is read right after a tick.
    --
    -- There it meets the receiver condition and is up after its justified slots.
    --
    -- It is restarted long enough before its ticks there.
    (rolloverReads : ∀ i n fcr after,
      CallAt x u optimistic events (getFastConfirmationStore anchor) i n fcr after →
      ∀ l (head : ForkChoiceNode), (x.cfg n).nodes u = some l →
      l.st.state.getHead config = .ok head →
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
    -- At each call the caller is up where its clock reads the start of the epoch after the call's.
    (rolloverUp : ∀ i n fcr after,
      CallAt x u optimistic events (getFastConfirmationStore anchor) i n fcr after →
      ∀ l, (x.cfg n).nodes u = some l →
      ∀ epoch, l.st.state.getCurrentStoreEpoch config = .ok epoch →
      ∀ (next : Epoch) (first : Slot) (begin : UInt64), addChecked epoch 1 = .ok next →
      computeStartSlotAtEpoch preset next = .ok first →
      computeTimeAtSlotMs config genesisTimeMs first = .ok begin →
      ∃ i, (x.cfg i).clock u = some begin.toNat ∧ (x.cfg i).nodes u ≠ none ∧
        u ∉ (x.cfg i).crashed)
    -- The caller restarted long enough before each of its ticks reading that start.
    (rolloverRestarts : ∀ i n fcr after,
      CallAt x u optimistic events (getFastConfirmationStore anchor) i n fcr after →
      ∀ l, (x.cfg n).nodes u = some l →
      ∀ epoch, l.st.state.getCurrentStoreEpoch config = .ok epoch →
      ∀ (next : Epoch) (first : Slot) (begin : UInt64), addChecked epoch 1 = .ok next →
      computeStartSlotAtEpoch preset next = .ok first →
      computeTimeAtSlotMs config genesisTimeMs first = .ok begin →
      ∀ m, x.lbl m = .tick u → (x.cfg (m + 1)).clock u = some begin.toNat →
        RestartsBefore x 0 ΔW m u)
    -- The caller came online by `since`, and is up at each slot start after it, up to that start.
    {oc tc : ℕ} (callOnline : ComesOnlineAt x u oc tc) (callStarted : tc ≤ since)
    (callUp : ∀ i n fcr after,
      CallAt x u optimistic events (getFastConfirmationStore anchor) i n fcr after →
      ∀ l, (x.cfg n).nodes u = some l →
      ∀ epoch, l.st.state.getCurrentStoreEpoch config = .ok epoch →
      ∀ (next : Epoch) (first : Slot) (begin : UInt64), addChecked epoch 1 = .ok next →
      computeStartSlotAtEpoch preset next = .ok first →
      computeTimeAtSlotMs config genesisTimeMs first = .ok begin →
      UpAtSlotStarts x u since begin.toNat)
    -- It is restarted long enough before its ticks at those slot starts.
    (callRestartsAt : ∀ i n fcr after,
      CallAt x u optimistic events (getFastConfirmationStore anchor) i n fcr after →
      ∀ l, (x.cfg n).nodes u = some l →
      ∀ epoch, l.st.state.getCurrentStoreEpoch config = .ok epoch →
      ∀ (next : Epoch) (first : Slot) (begin : UInt64), addChecked epoch 1 = .ok next →
      computeStartSlotAtEpoch preset next = .ok first →
      computeTimeAtSlotMs config genesisTimeMs first = .ok begin →
      RestartsFromSlots x 0 ΔW u since begin.toNat)
    -- A validator up and honest from a call epoch's first slot is up at its duties there.
    (callDutiesUp : ∀ i n fcr after,
      CallAt x u optimistic events (getFastConfirmationStore anchor) i n fcr after →
      ∀ l, (x.cfg n).nodes u = some l →
      ∀ epoch, l.st.state.getCurrentStoreEpoch config = .ok epoch →
      ∀ (epochStart : Slot) (epochBegin : UInt64),
      computeStartSlotAtEpoch preset epoch = .ok epochStart →
      computeTimeAtSlotMs config genesisTimeMs epochStart = .ok epochBegin →
      ∀ v ∈ UpHonest x (epochBegin.toNat - ΔW) limit, ∀ slot index deadline,
      assignment.committee v slot = some index →
      IsAttestationDeadline fork config genesisTimeMs slot deadline →
      computeEpochAtSlot preset slot = epoch →
      ∃ i, (x.cfg i).clock v = some deadline ∧ (x.cfg i).nodes v ≠ none ∧
        v ∉ (x.cfg i).crashed)
    -- Each counted validator is up where its clock reads each of its deadlines in a call's window.
    --
    -- The window ends at the slot before the current slot of a store read at or after `limit`.
    (dutiesUp : ∀ i n fcr after,
      CallAt x u optimistic events (getFastConfirmationStore anchor) i n fcr after →
      ∀ l (slot : Slot), (x.cfg n).nodes u = some l →
      l.st.state.getCurrentSlot config = .ok slot →
      ∀ w m lw tw (referenceSlot finish : Slot), (x.cfg m).nodes w = some lw →
      (x.cfg m).clock w = some tw → limit ≤ tw →
      UpToDate config checks sources tw lw.st.view lw.st.state →
      lw.st.state.getCurrentSlot config = .ok referenceSlot →
      subChecked referenceSlot 1 = .ok finish →
      ∀ v ∈ UpHonest x (since - ΔW) limit, UpAtSlotStarts x v since limit →
      ∀ s committeeIndex, slot ≤ s → s ≤ finish →
      assignment.committee v s = some committeeIndex →
      ∀ deadline, IsAttestationDeadline fork config genesisTimeMs s deadline →
        ∃ i, (x.cfg i).clock v = some deadline ∧ (x.cfg i).nodes v ≠ none ∧
          v ∉ (x.cfg i).crashed)
    {i n : ℕ} {fcr after : FastConfirmationStore}
    (calls : CallAt x u optimistic events (getFastConfirmationStore anchor) i n fcr after)
    {ln : Local _ _ _} (known : (x.cfg n).nodes u = some ln) {tn : ℕ}
    (clock : (x.cfg n).clock u = some tn) (bound : tn ≤ limit) :
    CallInvariant x 0 ΔW since 0 limit anchor.finalizedCheckpoint.root u n after.confirmedRoot ∨
      Bad x pre limit := by
  -- Honest stores hold only states before the next fork, from the horizon.
  have heldEarly := heldStatesBeforeUpgrade_of_bounded_direct x anchored anchorSlot slots
    fit.positive forkWindow bounded
  -- Two epochs of slots fit in the ring of historical roots.
  have window : 2 * preset.SLOTS_PER_EPOCH.toNat ≤ preset.SLOTS_PER_HISTORICAL_ROOT.toNat := by
    have := parameters.roots
    omega
  have callsCtx : CallsCtx x u events firstSlot limit :=
    { anchored, sound := (DirectSafety.run_justified_separated pre genesis).1, anchorSlot,
      anchorBoundary, slots, positive := fit.positive, long, window, roots, absent,
      anchorEpochBefore, atSlots }
  -- Honest validators sign each justified checkpoint after the anchor's epoch.
  have afterAnchor : getCurrentEpoch anchorState ≤ anchorEpoch := by
    obtain ⟨_, -, -, -, anchorJustified, -⟩ := getForkchoiceStore_anchor anchored
    rw [← anchorEpochOk, anchorJustified]
    exact UInt64.le_refl _
  -- The signers' window starts by the anchor block's slot start, before the call.
  have ordered : signLo - ΔW ≤ limit := by
    have afterStart := anchor_time_lt_call_direct callsCtx calls.2.1 known clock
    obtain ⟨genesisEq, anchorTimeEq⟩ := getForkchoiceStore_timeMs anchored
    rw [genesisEq, anchorGenesis, ← anchorSlot, anchorTimeOk] at anchorTimeEq
    have := congrArg UInt64.toNat (Except.ok.inj anchorTimeEq)
    omega
  have signed := justifiedHonestlySigned_direct x hclock hacts anchored anchorSlot anchorHeader
    anchorZero slots parameters delay genesis pre roots absent heldEarly bounded enough terminal
    afterAnchor ordered byzantine
  by_cases bad : Bad x pre limit
  · exact .inr bad
  -- From Electra up to Gloas, the voters of each call pin its justification.
  have pinnedRun : JustifiedPinned x anchorEpoch 0 0 limit := by
    by_cases electraWindow : .pectra ≤ fork ∧ fork < .glamsterdam
    · rcases pinOrGuard electraWindow.1 electraWindow.2 with held | ⟨guarded, facts⟩
      · exact held
      -- Without evidence, each honest finalized checkpoint is on each honest justified chain.
      have finality := (crossStoreFinality_or_evidence_direct x anchored anchorSlot anchorBoundary
        slots bounded roots absent parameters genesis pre heldEarly enough terminal).resolve_right
        fun evidence => bad (.inr (.inr (.inl evidence)))
      exact justifiedPinned_of_setting_direct x hclock hacts bls anchored anchorSlot anchorEpochOk
        anchorHeader anchorZero parameters delay genesis pre roots absent bounded enough terminal
        unslashed (fun a b i j la lb ta tb knownA clockA boundA knownB clockB boundB =>
          finality a b i j la lb ta tb knownA clockA boundA knownB clockB boundB _ (.inl rfl))
        guarded electraWindow.2 electraWindow.1 forkWindow band caps exitWindow maxAligned long
        facts
    · exact pinned electraWindow
  have ctx : StepCtx x pre Δ ΔW ΔR limit since horizon anchorEpoch u events firstSlot :=
    { toCallsCtx := callsCtx, bls, anchorGenesis, pos, delivery, hclock, hacts, relays,
      minLookahead, exitWindow, ring, room, weights, supply, admitted, half, maxAligned,
      incrementPositive := band.1, votes, fits, prompt, windows, fit, anchorEpochOk, increment,
      bounded, unslashed, ceiling, scoreFits, parameters, genesis, heldEarly, enough, terminal,
      pinned := pinnedRun,
      signedAll := ⟨anchorTime, signLo, anchorTimeOk, signLoAnchor, signLoSince, signRoom, signed⟩,
      included, stale, reference, confirmationEpoch, upToDate }
  refine .inl ?_
  -- The call invariant holds at every call by the limit, by strong induction on the index.
  induction i using Nat.strong_induction_on generalizing n fcr after ln tn with
  | _ i earlier =>
    rcases callInvariant_step_direct ctx unforgeable noCut beforeAltair band withdrawDelay caps
      activation forkWindow anchorTimeOk sinceAnchor callTicks callerRestarts callerUpAtCall
      callerRestartsAtCall rolloverReads rolloverUp rolloverRestarts callOnline callStarted
      callUp callRestartsAt callDutiesUp dutiesUp calls known clock bound
      (obligations i n fcr after calls)
      -- The run's calls are ordered in time, so an earlier call is also by the limit.
      (fun i' lt n' fcr' after' prev => by
        obtain ⟨l', known', -⟩ := prev.1 n' (List.mem_of_getElem? prev.2.1)
        obtain ⟨-, begin', -, -, -, clock'⟩ := atSlots i' n' l' prev.2.1 known'
        obtain ⟨-, tm, tn', clockM, clockN, before⟩ :=
          call_order_direct callsCtx prev.2.1 calls.2.1 lt known' known
        obtain rfl : tm = begin'.toNat := Option.some.inj (clockM.symm.trans clock')
        obtain rfl : tn' = tn := Option.some.inj (clockN.symm.trans clock)
        exact earlier i' lt prev known' clock' (by omega)) with
      holds | evidence
    · exact holds
    · exact absurd evidence bad

/-! ## The confirmed root of a run's last call -/

open Framework.RealStsMulticastMultisetLog in
/-- The confirmed root of the last of consecutive calls of one honest validator covers honest heads.

Every up-to-date honest head descends from it, from the slot after the last call to the horizon.

Each head is that of a store whose validator meets the receiver condition since `since`.

Before Altair it assumes the quorum drift bound, which also accepts a collision of honest stores.
-/
theorem confirmedRoot_covers_direct {since : ℕ}
    -- The execution verifies signatures with BLS, as the pulled-up head state of the rule does.
    (pre : Run config checks g ⟨fork, anchorState⟩) (bls : checks = .bls)
    (anchorGenesis : secondsToMilliseconds anchorState.genesisTime = genesisTimeMs)
    -- The network delivers within `Δ` and relays blocks within `ΔR`.
    --
    -- Clocks read real time, and steps act within no skew.
    (pos : 0 < Δ) (delivery : Delivery x 0 Δ ΔW) (hclock : ClockAtTime x.toObservedRun)
    (hacts : ActsWithinSkew 0 x.toObservedRun) (relays : RelaysWithin IsBlockOrEnvelope ΔR x)
    -- No message carries a forged honest statement, and no crash cuts a step short.
    (unforgeable : UnforgeableOnRun x) (noCut : NoCrashDuring x.toObservedRun)
    (slots : 0 < config.SLOT_DURATION_MS)
    (minLookahead : 1 ≤ preset.MIN_SEED_LOOKAHEAD.toNat)
    (exitWindow : preset.SeedLookaheadAtLeastThree)
    (ring : preset.MIN_SEED_LOOKAHEAD.toNat + 3 < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    -- From Gloas, the anchor's registry leaves room up to the horizon, an assumption on the anchor.
    --
    -- Like the weak-head bound below, it says nothing before Gloas.
    (room : .glamsterdam ≤ fork → AnchorRegistryRoom preset anchorState horizon)
    -- From Gloas the head weights of the configuration fit, a configuration fact.
    (weights : .glamsterdam ≤ fork → config.HeadWeightsFit preset (2 * 10 ^ 17))
    -- From Gloas, honest justified states through the limit bound each weak-head weight.
    --
    -- The bound is 2·10^17 Gwei, and this assumption says nothing before Gloas.
    (supply : .glamsterdam ≤ fork → CheckpointHeadWeightCeiling x (2 * 10 ^ 17) limit)
    (admitted : BlocksAdmitted x 0 (ΔR + Δ) limit)
    (half : 2 * config.CONFIRMATION_BYZANTINE_THRESHOLD.toNat ≤ 100)
    (long : 1 < preset.SLOTS_PER_EPOCH)
    -- The maximum effective balances of the preset are aligned, as they are on mainnet and minimal.
    (maxAligned : MaxEffectiveBalancesAligned preset)
    (votes : ValidatedDutyVotes x limit) (fits : DelayFits fork config genesisTimeMs (ΔR + Δ))
    (prompt : Prompt x limit) (windows : AssignmentWindowAgreement x limit)
    (fit : config.CommitteeWindowsFit preset)
    (anchored : getForkchoiceStore config anchorState anchorBlock = .ok anchor)
    (anchorSlot : anchorBlock.slot = anchorState.slot)
    (anchorBoundary : isStartSlotAtEpoch preset anchorBlock.slot = .ok true)
    (anchorEpochOk : anchor.justifiedCheckpoint.epoch = anchorEpoch)
    (increment : preset.EFFECTIVE_BALANCE_INCREMENT.toNat % 100 = 0)
    (bounded : HonestStoreEpochsBounded x horizon limit)
    (roots : HeldBlockStateRootsNonzero x limit)
    (unslashed : HonestCountedStatesUnslashed x limit)
    (ceiling : CheckpointStakeCeiling x (2 * 10 ^ 17) limit)
    (scoreFits : config.ProposerScoreFits preset (2 * 10 ^ 17))
    (parameters : DirectSafety.Parameters preset) (genesis : Genesis config checks g)
    (enough : HeldRunStakeFloor x pre horizon limit)
    (terminal : HeldTerminalStakeFloor x horizon limit)
    (absent : AnchorParentAbsent x limit)
    -- An assumption on the run outside Electra up to Gloas: each call's justification is pinned.
    (pinned : ¬ (.pectra ≤ fork ∧ fork < .glamsterdam) → JustifiedPinned x anchorEpoch 0 0 limit)
    -- An assumption on the run from Electra up to Gloas: the pin, or the guard and preset facts.
    --
    -- With the guard, the preset facts and the other premises, the pin follows without evidence.
    --
    -- The preset facts hold on mainnet and minimal.
    (pinOrGuard : .pectra ≤ fork → fork < .glamsterdam →
      JustifiedPinned x anchorEpoch 0 0 limit ∨ (PinGuarded x limit ∧ PinPresetFacts preset))
    -- An assumption on the run: the anchor's latest header is the anchor block's.
    --
    -- Its state root is zero.
    --
    -- The anchor store checks neither condition.
    (anchorHeader : anchorState.latestBlockHeader.slot = anchorBlock.slot ∧
      anchorState.latestBlockHeader.proposerIndex = anchorBlock.proposerIndex ∧
      anchorState.latestBlockHeader.parentRoot = anchorBlock.parentRoot ∧
      SszType.hashTreeRoot anchorBlock.body = .ok anchorState.latestBlockHeader.bodyRoot)
    (anchorZero : anchorState.latestBlockHeader.stateRoot = Vector.replicate 32 0)
    -- The inclusion delay is positive on mainnet and minimal.
    (delay : preset.InclusionDelayPositive)
    -- The covers read receivers since `since`, at most the anchor block's slot start.
    {anchorTime : UInt64}
    (anchorTimeOk : computeTimeAtSlotMs config genesisTimeMs anchorBlock.slot = .ok anchorTime)
    (sinceAnchor : since ≤ anchorTime.toNat)
    -- An assumption on the run: Byzantine stake is under two thirds in each vote-counting state.
    --
    -- It holds after the anchor's justified epoch.
    --
    -- It buys the honest signer of each later justification.
    --
    -- Its honest validators are up and honest from `ΔW` before `signLo` to the limit.
    --
    -- They are up at each slot start after `since`, up to the limit.
    {signLo : ℕ} (signLoAnchor : signLo ≤ anchorTime.toNat) (signLoSince : signLo ≤ since)
    (signRoom : ΔW ≤ signLo)
    (byzantine : ByzantineCountedStake x anchorEpoch (signLo - ΔW) since 0 limit)
    -- An assumption on the run: before Altair its quorum drift is within each call's reserve.
    (beforeAltair : fork < .altair → QuorumDriftWithin x horizon limit)
    (band : preset.IncrementWithinUpwardBand)
    (withdrawDelay : 1 ≤ config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    (caps : CapOrder preset) (activation : ActivationWithinMaxEffective preset)
    (forkWindow : ∀ next ∈ config.nextFork fork, horizon.toNat < next.2.toNat)
    (included : TargetIncluded x 0 ΔW since limit) (stale : StaleHeadVotersInWindow x limit)
    -- An honest store is up to date at or after the limit, and its slot has a checked predecessor.
    (reference : ∃ w m lw tw, ∃ referenceSlot finish : Slot, (x.cfg m).nodes w = some lw ∧
      (x.cfg m).clock w = some tw ∧ limit ≤ tw ∧
      UpToDate config checks sources tw lw.st.view lw.st.state ∧
      lw.st.state.getCurrentSlot config = .ok referenceSlot ∧
      subChecked referenceSlot 1 = .ok finish)
    -- An assumption on the run: the first slot's epoch is at least two.
    --
    -- It is also after the epoch of the anchor state.
    (confirmationEpoch : 2 ≤ computeEpochAtSlot preset firstSlot)
    (anchorEpochBefore : getCurrentEpoch anchorState < computeEpochAtSlot preset firstSlot)
    -- The caller's store is up to date at each call, at its own clock there.
    (upToDate : ∀ n ∈ events, ∀ l t, (x.cfg n).nodes u = some l → (x.cfg n).clock u = some t →
      UpToDate config checks sources t l.st.view l.st.state)
    -- The calls are at the starts of consecutive slots from the first slot.
    (atSlots : ∀ i n l, events[i]? = some n → (x.cfg n).nodes u = some l → ∃ slot begin,
      l.st.state.getCurrentSlot config = .ok slot ∧
      slot.toNat = firstSlot.toNat + i ∧
      computeTimeAtSlotMs config genesisTimeMs slot = .ok begin ∧
      (x.cfg n).clock u = some begin.toNat)
    -- Each call assumes its obligations.
    --
    -- Only the calls up to this one are read, so the run may end at this call.
    (obligations : ∀ i n fcr after,
      CallAt x u optimistic events (getFastConfirmationStore anchor) i n fcr after →
      CallObligations x ΔW since 0 limit u optimistic n fcr after)
    -- Each call of the list is a tick of the caller, read right before the tick.
    (callTicks : ∀ (j : ℕ) m, events[j]? = some m → x.lbl m = .tick u)
    -- At each call the caller is after its restarts by the catch-up bound.
    (callerRestarts : ∀ i n fcr after,
      CallAt x u optimistic events (getFastConfirmationStore anchor) i n fcr after →
      RestartsBefore x 0 ΔW n u)
    -- It is up at each slot start after `since`, up to each call.
    (callerUpAtCall : ∀ i n fcr after,
      CallAt x u optimistic events (getFastConfirmationStore anchor) i n fcr after →
      ∀ tn, (x.cfg n).clock u = some tn → UpAtSlotStarts x u since tn)
    -- It is restarted long enough before its ticks at those slot starts.
    (callerRestartsAtCall : ∀ i n fcr after,
      CallAt x u optimistic events (getFastConfirmationStore anchor) i n fcr after →
      ∀ tn, (x.cfg n).clock u = some tn → RestartsFromSlots x 0 ΔW u since tn)
    -- At each rollover after a call the caller is read right after a tick.
    --
    -- There it meets the receiver condition and is up after its justified slots.
    --
    -- It is restarted long enough before its ticks there.
    (rolloverReads : ∀ i n fcr after,
      CallAt x u optimistic events (getFastConfirmationStore anchor) i n fcr after →
      ∀ l (head : ForkChoiceNode), (x.cfg n).nodes u = some l →
      l.st.state.getHead config = .ok head →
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
    -- At each call the caller is up where its clock reads the start of the epoch after the call's.
    (rolloverUp : ∀ i n fcr after,
      CallAt x u optimistic events (getFastConfirmationStore anchor) i n fcr after →
      ∀ l, (x.cfg n).nodes u = some l →
      ∀ epoch, l.st.state.getCurrentStoreEpoch config = .ok epoch →
      ∀ (next : Epoch) (first : Slot) (begin : UInt64), addChecked epoch 1 = .ok next →
      computeStartSlotAtEpoch preset next = .ok first →
      computeTimeAtSlotMs config genesisTimeMs first = .ok begin →
      ∃ i, (x.cfg i).clock u = some begin.toNat ∧ (x.cfg i).nodes u ≠ none ∧
        u ∉ (x.cfg i).crashed)
    -- The caller restarted long enough before each of its ticks reading that start.
    (rolloverRestarts : ∀ i n fcr after,
      CallAt x u optimistic events (getFastConfirmationStore anchor) i n fcr after →
      ∀ l, (x.cfg n).nodes u = some l →
      ∀ epoch, l.st.state.getCurrentStoreEpoch config = .ok epoch →
      ∀ (next : Epoch) (first : Slot) (begin : UInt64), addChecked epoch 1 = .ok next →
      computeStartSlotAtEpoch preset next = .ok first →
      computeTimeAtSlotMs config genesisTimeMs first = .ok begin →
      ∀ m, x.lbl m = .tick u → (x.cfg (m + 1)).clock u = some begin.toNat →
        RestartsBefore x 0 ΔW m u)
    -- The caller came online by `since`, and is up at each slot start after it, up to that start.
    {oc tc : ℕ} (callOnline : ComesOnlineAt x u oc tc) (callStarted : tc ≤ since)
    (callUp : ∀ i n fcr after,
      CallAt x u optimistic events (getFastConfirmationStore anchor) i n fcr after →
      ∀ l, (x.cfg n).nodes u = some l →
      ∀ epoch, l.st.state.getCurrentStoreEpoch config = .ok epoch →
      ∀ (next : Epoch) (first : Slot) (begin : UInt64), addChecked epoch 1 = .ok next →
      computeStartSlotAtEpoch preset next = .ok first →
      computeTimeAtSlotMs config genesisTimeMs first = .ok begin →
      UpAtSlotStarts x u since begin.toNat)
    -- It is restarted long enough before its ticks at those slot starts.
    (callRestartsAt : ∀ i n fcr after,
      CallAt x u optimistic events (getFastConfirmationStore anchor) i n fcr after →
      ∀ l, (x.cfg n).nodes u = some l →
      ∀ epoch, l.st.state.getCurrentStoreEpoch config = .ok epoch →
      ∀ (next : Epoch) (first : Slot) (begin : UInt64), addChecked epoch 1 = .ok next →
      computeStartSlotAtEpoch preset next = .ok first →
      computeTimeAtSlotMs config genesisTimeMs first = .ok begin →
      RestartsFromSlots x 0 ΔW u since begin.toNat)
    -- A validator up and honest from a call epoch's first slot is up at its duties there.
    (callDutiesUp : ∀ i n fcr after,
      CallAt x u optimistic events (getFastConfirmationStore anchor) i n fcr after →
      ∀ l, (x.cfg n).nodes u = some l →
      ∀ epoch, l.st.state.getCurrentStoreEpoch config = .ok epoch →
      ∀ (epochStart : Slot) (epochBegin : UInt64),
      computeStartSlotAtEpoch preset epoch = .ok epochStart →
      computeTimeAtSlotMs config genesisTimeMs epochStart = .ok epochBegin →
      ∀ v ∈ UpHonest x (epochBegin.toNat - ΔW) limit, ∀ slot index deadline,
      assignment.committee v slot = some index →
      IsAttestationDeadline fork config genesisTimeMs slot deadline →
      computeEpochAtSlot preset slot = epoch →
      ∃ i, (x.cfg i).clock v = some deadline ∧ (x.cfg i).nodes v ≠ none ∧
        v ∉ (x.cfg i).crashed)
    -- Each counted validator is up where its clock reads each of its deadlines in a call's window.
    --
    -- The window ends at the slot before the current slot of a store read at or after `limit`.
    (dutiesUp : ∀ i n fcr after,
      CallAt x u optimistic events (getFastConfirmationStore anchor) i n fcr after →
      ∀ l (slot : Slot), (x.cfg n).nodes u = some l →
      l.st.state.getCurrentSlot config = .ok slot →
      ∀ w m lw tw (referenceSlot finish : Slot), (x.cfg m).nodes w = some lw →
      (x.cfg m).clock w = some tw → limit ≤ tw →
      UpToDate config checks sources tw lw.st.view lw.st.state →
      lw.st.state.getCurrentSlot config = .ok referenceSlot →
      subChecked referenceSlot 1 = .ok finish →
      ∀ v ∈ UpHonest x (since - ΔW) limit, UpAtSlotStarts x v since limit →
      ∀ s committeeIndex, slot ≤ s → s ≤ finish →
      assignment.committee v s = some committeeIndex →
      ∀ deadline, IsAttestationDeadline fork config genesisTimeMs s deadline →
        ∃ i, (x.cfg i).clock v = some deadline ∧ (x.cfg i).nodes v ≠ none ∧
          v ∉ (x.cfg i).crashed)
    -- The caller is up at each step of the list.
    (callsUp : ∀ k ∈ events, ∃ l, (x.cfg k).nodes u = some l ∧ u ∉ (x.cfg k).crashed)
    {last : FastConfirmationStore}
    (folded : (events.map fun n => (stateOf (fun _ => anchor) (x.cfg n) u, optimistic n)).foldlM
      (fun fcr call => call.1.onFastConfirmation config call.2 fcr)
        (getFastConfirmationStore anchor) =
        .ok last)
    {n : ℕ} {ln : Local _ _ _} {slot next : Slot} {following : UInt64}
    (lastEvent : events.getLast? = some n) (lastKnown : (x.cfg n).nodes u = some ln)
    (slotOk : ln.st.state.getCurrentSlot config = .ok slot)
    (nextOk : addChecked slot 1 = .ok next)
    (followingOk : computeTimeAtSlotMs config genesisTimeMs next = .ok following)
    (followingLe : following.toNat ≤ limit) :
    HonestHeadsCover x 0 ΔW last.confirmedRoot since following.toNat (limit + 1) ∨
      HonestCollision x limit ∨ HistoricalDirectSafetyEvidence x pre limit ∨
      CrossStoreDirectSafetyEvidence x pre limit ∨ CrossStoreJustifiedEvidence x pre limit ∨
        HeldStateFinalityEvidence x pre limit := by
  -- The last call is the last step of the run of calls.
  obtain ⟨ys, rfl⟩ := List.getLast?_eq_some_iff.mp lastEvent
  rw [List.map_append, List.foldlM_append] at folded
  cases prefixOk : (ys.map fun n => (stateOf (fun _ => anchor) (x.cfg n) u, optimistic n)).foldlM
      (fun fcr call => call.1.onFastConfirmation config call.2 fcr)
        (getFastConfirmationStore anchor) with
  | error fault => simp [prefixOk, bind, Except.bind] at folded
  | ok fcr =>
    simp only [prefixOk, bind, Except.bind, List.map_cons, List.map_nil, List.foldlM_cons,
      List.foldlM_nil] at folded
    have callOk : (stateOf (fun _ => anchor) (x.cfg n) u).onFastConfirmation config
        (optimistic n) fcr = .ok last := by
      cases called : (stateOf (fun _ => anchor) (x.cfg n) u).onFastConfirmation config
          (optimistic n) fcr with
      | error fault => simp [called] at folded
      | ok after => simpa [called, pure, Except.pure] using folded
    have calls : CallAt x u optimistic (ys ++ [n]) (getFastConfirmationStore anchor)
        ys.length n fcr last := ⟨callsUp, by simp, by simpa using prefixOk, callOk⟩
    -- The last call is at the start of its slot, so no later than the following slot's start.
    obtain ⟨slot', begin, slotOk', -, beginOk, clock⟩ := atSlots _ n ln calls.2.1 lastKnown
    obtain rfl : slot' = slot := Except.ok.inj (slotOk'.symm.trans slotOk)
    have bound : begin.toNat ≤ limit := by
      have nextEq := (addChecked_ok_iff.mp nextOk).2
      have le : slot' ≤ next := UInt64.le_iff_toNat_le.mpr (by simp at nextEq; omega)
      obtain ⟨start, startOk, -, startLe⟩ := exists_timeAtSlotMs_of_le le followingOk
      rw [beginOk] at startOk
      cases startOk
      exact (UInt64.le_iff_toNat_le.mp startLe).trans followingLe
    -- The cover of the last root is the first clause of the call invariant at the last call.
    rcases callInvariant_of_run_direct pre bls anchorGenesis pos delivery hclock hacts relays
      unforgeable noCut slots minLookahead exitWindow ring room weights supply admitted half long
      maxAligned votes fits prompt windows fit anchored anchorSlot anchorBoundary anchorEpochOk
      increment bounded roots unslashed ceiling scoreFits parameters genesis enough terminal absent
      pinned pinOrGuard anchorHeader anchorZero delay anchorTimeOk sinceAnchor signLoAnchor
      signLoSince signRoom byzantine beforeAltair band withdrawDelay caps activation forkWindow
      included stale reference confirmationEpoch anchorEpochBefore upToDate atSlots obligations
      callTicks callerRestarts callerUpAtCall callerRestartsAtCall rolloverReads rolloverUp
      rolloverRestarts callOnline callStarted callUp callRestartsAt callDutiesUp dutiesUp
      calls lastKnown clock bound with holds | bad
    · exact .inl ((holds ln lastKnown).1 slot' next following slotOk nextOk followingOk)
    · exact .inr bad

end

section

variable {x : Framework.RealStsMulticastMultisetLog.Exec
    (honestNode config .bls sources anchorState anchorBlock assignment genesisTimeMs anchor)}
  {u : ValidatorIndex} {events : List ℕ} {firstSlot : Slot}
  {optimistic : ℕ → OptimisticStore preset fork}

/-! ## The fast confirmation result -/

open Framework.RealStsMulticastMultisetLog in
/-- Before Gloas, the root stored by an honest call lies on each up-to-date honest head.

It covers heads from the start of the call's following slot through the inclusive time limit.

Each head is that of a store whose validator meets the receiver condition since `since`.

Before Altair it assumes the quorum drift bound, which also accepts a collision of honest stores.
-/
theorem confirmedWalk_end_on_honest_heads_direct
    {Δ ΔW ΔR limit since : ℕ} {horizon : Epoch} {g : ForkedBeaconState preset}
    -- Every fork before Gloas, Phase 0 included.
    (before : fork < .glamsterdam)
    -- An assumption on the run: before Altair its quorum drift is within each call's reserve.
    --
    -- No theorem derives it before Altair.
    (drift : fork < .altair → QuorumDriftWithin x horizon limit)
    -- The run starts from genesis, verifies signatures with BLS and reaches the anchor state.
    (pre : Run config .bls g ⟨fork, anchorState⟩) (genesis : Genesis config .bls g)
    (anchorGenesis : secondsToMilliseconds anchorState.genesisTime = genesisTimeMs)
    (anchored : getForkchoiceStore config anchorState anchorBlock = .ok anchor)
    (anchorSlot : anchorBlock.slot = anchorState.slot)
    (anchorBoundary : isStartSlotAtEpoch preset anchorBlock.slot = .ok true)
    -- The anchor's latest header is the anchor block's, and its state root is zero.
    (anchorHeader : anchorState.latestBlockHeader.slot = anchorBlock.slot ∧
      anchorState.latestBlockHeader.proposerIndex = anchorBlock.proposerIndex ∧
      anchorState.latestBlockHeader.parentRoot = anchorBlock.parentRoot ∧
      SszType.hashTreeRoot anchorBlock.body = .ok anchorState.latestBlockHeader.bodyRoot)
    (anchorZero : anchorState.latestBlockHeader.stateRoot = Vector.replicate 32 0)
    -- The network delivers within `Δ` and relays blocks within `ΔR`.
    --
    -- Clocks read real time, and steps act within no skew.
    (pos : 0 < Δ) (delivery : Delivery x 0 Δ ΔW) (hclock : ClockAtTime x.toObservedRun)
    (hacts : ActsWithinSkew 0 x.toObservedRun) (relays : RelaysWithin IsBlockOrEnvelope ΔR x)
    -- No message carries a forged honest statement, and no crash cuts a step short.
    (unforgeable : UnforgeableOnRun x) (noCut : NoCrashDuring x.toObservedRun)
    (slots : 0 < config.SLOT_DURATION_MS)
    (fits : DelayFits fork config genesisTimeMs (ΔR + Δ))
    (admitted : BlocksAdmitted x 0 (ΔR + Δ) limit)
    (votes : ValidatedDutyVotes x limit) (prompt : Prompt x limit)
    (windows : AssignmentWindowAgreement x limit) (fit : config.CommitteeWindowsFit preset)
    (minLookahead : 1 ≤ preset.MIN_SEED_LOOKAHEAD.toNat)
    (exitWindow : preset.SeedLookaheadAtLeastThree)
    (ring : preset.MIN_SEED_LOOKAHEAD.toNat + 3 < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    (long : 1 < preset.SLOTS_PER_EPOCH) (parameters : DirectSafety.Parameters preset)
    (half : 2 * config.CONFIRMATION_BYZANTINE_THRESHOLD.toNat ≤ 100)
    (maxAligned : MaxEffectiveBalancesAligned preset)
    (increment : preset.EFFECTIVE_BALANCE_INCREMENT.toNat % 100 = 0)
    (band : preset.IncrementWithinUpwardBand) (delay : preset.InclusionDelayPositive)
    (withdrawDelay : 1 ≤ config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    (caps : CapOrder preset) (activation : ActivationWithinMaxEffective preset)
    -- The horizon precedes the next scheduled fork.
    (forkWindow : ∀ next ∈ config.nextFork fork, horizon.toNat < next.2.toNat)
    (bounded : HonestStoreEpochsBounded x horizon limit)
    (roots : HeldBlockStateRootsNonzero x limit) (absent : AnchorParentAbsent x limit)
    (unslashed : HonestCountedStatesUnslashed x limit)
    (ceiling : CheckpointStakeCeiling x (2 * 10 ^ 17) limit)
    (scoreFits : config.ProposerScoreFits preset (2 * 10 ^ 17))
    (enough : HeldRunStakeFloor x pre horizon limit)
    (terminal : HeldTerminalStakeFloor x horizon limit)
    -- An assumption on the run before Electra: the justification of each call's epoch is pinned.
    --
    -- From Electra the pin may instead follow from the guard, the preset facts and other premises.
    (pinned : fork < .pectra → JustifiedPinned x anchor.justifiedCheckpoint.epoch 0 0 limit)
    -- An assumption on the run from Electra: the pin, or the guard and the preset facts.
    --
    -- The preset facts hold on mainnet and minimal.
    (pinOrGuard : .pectra ≤ fork →
      JustifiedPinned x anchor.justifiedCheckpoint.epoch 0 0 limit ∨
        (PinGuarded x limit ∧ PinPresetFacts preset))
    -- The covers read receivers since `since`, at most the anchor block's slot start.
    {anchorTime : UInt64}
    (anchorTimeOk : computeTimeAtSlotMs config genesisTimeMs anchorBlock.slot = .ok anchorTime)
    (sinceAnchor : since ≤ anchorTime.toNat)
    -- An assumption on the run: Byzantine stake is under two thirds in each vote-counting state.
    --
    -- Its honest validators are up and honest from `ΔW` before `signLo` to the limit.
    --
    -- They are up at each slot start after `since`, up to the limit.
    {signLo : ℕ} (signLoAnchor : signLo ≤ anchorTime.toNat) (signLoSince : signLo ≤ since)
    (signRoom : ΔW ≤ signLo)
    (byzantine : ByzantineCountedStake x anchor.justifiedCheckpoint.epoch (signLo - ΔW) since 0
      limit)
    (included : TargetIncluded x 0 ΔW since limit) (stale : StaleHeadVotersInWindow x limit)
    -- An honest store is up to date at or after the limit, and its slot has a checked predecessor.
    (reference : ∃ w m lw tw, ∃ referenceSlot finish : Slot, (x.cfg m).nodes w = some lw ∧
      (x.cfg m).clock w = some tw ∧ limit ≤ tw ∧
      UpToDate config .bls sources tw lw.st.view lw.st.state ∧
      lw.st.state.getCurrentSlot config = .ok referenceSlot ∧
      subChecked referenceSlot 1 = .ok finish)
    -- An assumption on the run: the first slot's epoch is at least two.
    --
    -- It is also after the epoch of the anchor state.
    (confirmationEpoch : 2 ≤ computeEpochAtSlot preset firstSlot)
    (anchorEpochBefore : getCurrentEpoch anchorState < computeEpochAtSlot preset firstSlot)
    -- The caller's store is up to date at each call, at its own clock there.
    (upToDate : ∀ n ∈ events, ∀ l t, (x.cfg n).nodes u = some l → (x.cfg n).clock u = some t →
      UpToDate config .bls sources t l.st.view l.st.state)
    -- The calls are at the starts of consecutive slots from the first slot.
    (atSlots : ∀ i n l, events[i]? = some n → (x.cfg n).nodes u = some l → ∃ slot begin,
      l.st.state.getCurrentSlot config = .ok slot ∧
      slot.toNat = firstSlot.toNat + i ∧
      computeTimeAtSlotMs config genesisTimeMs slot = .ok begin ∧
      (x.cfg n).clock u = some begin.toNat)
    -- Each call of the list is a tick of the caller, read right before the tick.
    (callTicks : ∀ (j : ℕ) m, events[j]? = some m → x.lbl m = .tick u)
    -- At each call the caller is after its restarts by the catch-up bound.
    (callerRestarts : ∀ i n fcr after,
      CallAt x u optimistic events (getFastConfirmationStore anchor) i n fcr after →
      RestartsBefore x 0 ΔW n u)
    -- It is up at each slot start after `since`, up to each call.
    (callerUpAtCall : ∀ i n fcr after,
      CallAt x u optimistic events (getFastConfirmationStore anchor) i n fcr after →
      ∀ tn, (x.cfg n).clock u = some tn → UpAtSlotStarts x u since tn)
    -- It is restarted long enough before its ticks at those slot starts.
    (callerRestartsAtCall : ∀ i n fcr after,
      CallAt x u optimistic events (getFastConfirmationStore anchor) i n fcr after →
      ∀ tn, (x.cfg n).clock u = some tn → RestartsFromSlots x 0 ΔW u since tn)
    -- At each rollover after a call the caller is read right after a tick.
    --
    -- There it meets the receiver condition and is up after its justified slots.
    --
    -- It is restarted long enough before its ticks there.
    (rolloverReads : ∀ i n fcr after,
      CallAt x u optimistic events (getFastConfirmationStore anchor) i n fcr after →
      ∀ l (head : ForkChoiceNode), (x.cfg n).nodes u = some l →
      l.st.state.getHead config = .ok head →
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
    -- At each call the caller is up where its clock reads the start of the epoch after the call's.
    (rolloverUp : ∀ i n fcr after,
      CallAt x u optimistic events (getFastConfirmationStore anchor) i n fcr after →
      ∀ l, (x.cfg n).nodes u = some l →
      ∀ epoch, l.st.state.getCurrentStoreEpoch config = .ok epoch →
      ∀ (next : Epoch) (first : Slot) (begin : UInt64), addChecked epoch 1 = .ok next →
      computeStartSlotAtEpoch preset next = .ok first →
      computeTimeAtSlotMs config genesisTimeMs first = .ok begin →
      ∃ i, (x.cfg i).clock u = some begin.toNat ∧ (x.cfg i).nodes u ≠ none ∧
        u ∉ (x.cfg i).crashed)
    -- The caller restarted long enough before each of its ticks reading that start.
    (rolloverRestarts : ∀ i n fcr after,
      CallAt x u optimistic events (getFastConfirmationStore anchor) i n fcr after →
      ∀ l, (x.cfg n).nodes u = some l →
      ∀ epoch, l.st.state.getCurrentStoreEpoch config = .ok epoch →
      ∀ (next : Epoch) (first : Slot) (begin : UInt64), addChecked epoch 1 = .ok next →
      computeStartSlotAtEpoch preset next = .ok first →
      computeTimeAtSlotMs config genesisTimeMs first = .ok begin →
      ∀ m, x.lbl m = .tick u → (x.cfg (m + 1)).clock u = some begin.toNat →
        RestartsBefore x 0 ΔW m u)
    -- The caller came online by `since`, and is up at each slot start after it, up to that start.
    {oc tc : ℕ} (callOnline : ComesOnlineAt x u oc tc) (callStarted : tc ≤ since)
    (callUp : ∀ i n fcr after,
      CallAt x u optimistic events (getFastConfirmationStore anchor) i n fcr after →
      ∀ l, (x.cfg n).nodes u = some l →
      ∀ epoch, l.st.state.getCurrentStoreEpoch config = .ok epoch →
      ∀ (next : Epoch) (first : Slot) (begin : UInt64), addChecked epoch 1 = .ok next →
      computeStartSlotAtEpoch preset next = .ok first →
      computeTimeAtSlotMs config genesisTimeMs first = .ok begin →
      UpAtSlotStarts x u since begin.toNat)
    -- It is restarted long enough before its ticks at those slot starts.
    (callRestartsAt : ∀ i n fcr after,
      CallAt x u optimistic events (getFastConfirmationStore anchor) i n fcr after →
      ∀ l, (x.cfg n).nodes u = some l →
      ∀ epoch, l.st.state.getCurrentStoreEpoch config = .ok epoch →
      ∀ (next : Epoch) (first : Slot) (begin : UInt64), addChecked epoch 1 = .ok next →
      computeStartSlotAtEpoch preset next = .ok first →
      computeTimeAtSlotMs config genesisTimeMs first = .ok begin →
      RestartsFromSlots x 0 ΔW u since begin.toNat)
    -- A validator up and honest from a call epoch's first slot is up at its duties there.
    (callDutiesUp : ∀ i n fcr after,
      CallAt x u optimistic events (getFastConfirmationStore anchor) i n fcr after →
      ∀ l, (x.cfg n).nodes u = some l →
      ∀ epoch, l.st.state.getCurrentStoreEpoch config = .ok epoch →
      ∀ (epochStart : Slot) (epochBegin : UInt64),
      computeStartSlotAtEpoch preset epoch = .ok epochStart →
      computeTimeAtSlotMs config genesisTimeMs epochStart = .ok epochBegin →
      ∀ v ∈ UpHonest x (epochBegin.toNat - ΔW) limit, ∀ slot index deadline,
      assignment.committee v slot = some index →
      IsAttestationDeadline fork config genesisTimeMs slot deadline →
      computeEpochAtSlot preset slot = epoch →
      ∃ i, (x.cfg i).clock v = some deadline ∧ (x.cfg i).nodes v ≠ none ∧
        v ∉ (x.cfg i).crashed)
    -- Each counted validator is up where its clock reads each of its deadlines in a call's window.
    --
    -- The window ends at the slot before the current slot of a store read at or after `limit`.
    (dutiesUp : ∀ i n fcr after,
      CallAt x u optimistic events (getFastConfirmationStore anchor) i n fcr after →
      ∀ l (slot : Slot), (x.cfg n).nodes u = some l →
      l.st.state.getCurrentSlot config = .ok slot →
      ∀ w m lw tw (referenceSlot finish : Slot), (x.cfg m).nodes w = some lw →
      (x.cfg m).clock w = some tw → limit ≤ tw →
      UpToDate config .bls sources tw lw.st.view lw.st.state →
      lw.st.state.getCurrentSlot config = .ok referenceSlot →
      subChecked referenceSlot 1 = .ok finish →
      ∀ v ∈ UpHonest x (since - ΔW) limit, UpAtSlotStarts x v since limit →
      ∀ s committeeIndex, slot ≤ s → s ≤ finish →
      assignment.committee v s = some committeeIndex →
      ∀ deadline, IsAttestationDeadline fork config genesisTimeMs s deadline →
        ∃ i, (x.cfg i).clock v = some deadline ∧ (x.cfg i).nodes v ≠ none ∧
          v ∉ (x.cfg i).crashed)
    {i n : ℕ} {fcr after : FastConfirmationStore}
    (calls : CallAt x u optimistic events (getFastConfirmationStore anchor) i n fcr after)
    -- Each call assumes its obligations, which no theorem derives.
    --
    -- Only the calls up to this one are read, so the run may end at this call.
    (obligations : ∀ j m input out,
      CallAt x u optimistic events (getFastConfirmationStore anchor) j m input out →
      CallObligations x ΔW since 0 limit u optimistic m input out)
    -- The call's slot has a checked successor, whose start time is representable.
    {ln : Local _ _ _} {slot next : Slot} {following : UInt64}
    (known : (x.cfg n).nodes u = some ln) (slotOk : ln.st.state.getCurrentSlot config = .ok slot)
    (nextOk : addChecked slot 1 = .ok next)
    (followingOk : computeTimeAtSlotMs config genesisTimeMs next = .ok following) :
    HonestHeadsCover x 0 ΔW after.confirmedRoot since following.toNat (limit + 1) ∨
      HonestCollision x limit ∨ HistoricalDirectSafetyEvidence x pre limit ∨
      CrossStoreDirectSafetyEvidence x pre limit ∨ CrossStoreJustifiedEvidence x pre limit ∨
        HeldStateFinalityEvidence x pre limit := by
  -- A receiver after the limit is not asked about, so a late following slot is vacuous.
  by_cases late : limit < following.toNat
  · exact .inl fun earlier low high => absurd (show following.toNat ≤ limit by omega)
      (Nat.not_le_of_lt late)
  -- Otherwise the following slot starts by the limit.
  have followingLe : following.toNat ≤ limit := Nat.le_of_not_lt late
  obtain ⟨atSlot, begin, atSlotOk, -, beginOk, clock⟩ := atSlots i n ln calls.2.1 known
  rw [slotOk] at atSlotOk
  cases atSlotOk
  have nextEq := (addChecked_ok_iff.mp nextOk).2
  have le : slot ≤ next := UInt64.le_iff_toNat_le.mpr (by simp at nextEq; omega)
  obtain ⟨start, startOk, -, startLe⟩ := exists_timeAtSlotMs_of_le le followingOk
  rw [beginOk] at startOk
  cases startOk
  -- The call is at the start of its slot, so it is no later than the following slot.
  have bound : begin.toNat ≤ limit := (UInt64.le_iff_toNat_le.mp startLe).trans followingLe
  -- Before Gloas the three assumptions from Gloas say nothing.
  have early : ¬ .glamsterdam ≤ fork := Nat.not_le_of_lt before
  rcases callInvariant_of_run_direct pre rfl anchorGenesis pos delivery hclock hacts relays
      unforgeable noCut slots minLookahead exitWindow ring (fun gloas => absurd gloas early)
      (fun gloas => absurd gloas early) (fun gloas => absurd gloas early) admitted half long
      maxAligned votes fits prompt windows fit anchored anchorSlot anchorBoundary rfl increment
      bounded roots unslashed ceiling scoreFits parameters genesis enough terminal absent
      (fun window => pinned (Nat.lt_of_not_le fun electra => window ⟨electra, before⟩))
      (fun electra _ => pinOrGuard electra) anchorHeader anchorZero delay anchorTimeOk
      sinceAnchor signLoAnchor signLoSince signRoom byzantine drift band withdrawDelay caps
      activation forkWindow included stale reference confirmationEpoch anchorEpochBefore upToDate
      atSlots obligations callTicks callerRestarts callerUpAtCall callerRestartsAtCall
      rolloverReads rolloverUp rolloverRestarts callOnline callStarted callUp callRestartsAt
      callDutiesUp dutiesUp calls known clock bound with
    holds | bad
  · -- The first clause of the call invariant at the call covers the heads.
    exact .inl ((holds ln known).1 slot next following slotOk nextOk followingOk)
  · exact .inr bad

end

end EthLib.Consensus.Models.Network.Direct
