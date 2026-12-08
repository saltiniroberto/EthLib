module

public import EthLib.Consensus.Proofs.ForkChoice.RstsDirectObligations
public import EthLib.Consensus.Proofs.ForkChoice.RstsDirectTransport
public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.HistoricalTransport
public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.ReceiverExits
import EthLib.Consensus.Proofs.Transition.FfgStake
import all EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.HistoricalTransport
import all EthLib.Consensus.Proofs.ForkChoice.RstsDirectTransport
import EthLib.Consensus.Proofs.ForkChoice.RstsDirectQuorum
import all EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.MarginDrift

/-!
# Proofs: the reads of receivers after a call, directly on the runs of the rsts framework

A receiver after a call is read where its own clock reads at least the caller's at the call.

The time of a store is the reading of its validator's own clock at the step where it is read.

A counted validator is honest at a step when not corrupted there, or throughout a window.

The drift bound's receivers, and a head's receiver above a confirmed block, are read after ticks.

Each theorem holds on every run, with crashes, crashes during a reaction, restarts and corruptions.
-/

@[expose] public section

namespace EthLib.Consensus.Models.Network.Direct

open Base Uint64 Models Serialization.Ssz

variable {preset : Preset} {fork : Fork}

variable {config : Config} {checks : SignatureChecks} {sources : BlockSources preset fork}
  {anchorState : BeaconState preset fork} {anchorBlock : BeaconBlock preset fork}
  {assignment : Assignment preset} {genesisTimeMs : UInt64} {anchor : Store preset fork}

/-! ## The source's window weights -/

/-- A call's source on the parent's chain reads each later window weight above the parent.

The receivers are read from the reading of the caller's own clock at the call to the horizon.

The alternative is a block collision between two honest stores by the horizon. -/
theorem sourceWindowReadsAbove_of_sourceOnParentChain_direct
    (x : Framework.RealStsMulticastMultisetLog.Exec
      (honestNode config checks sources anchorState anchorBlock assignment genesisTimeMs anchor))
    (anchored : getForkchoiceStore config anchorState anchorBlock = .ok anchor)
    (anchorSlot : anchorBlock.slot = anchorState.slot)
    -- The members' activity needs a seed lookahead of at least three.
    (positive : 0 < preset.SLOTS_PER_EPOCH.toNat) (fixedWindow : preset.SeedLookaheadAtLeastThree)
    {time : ℕ} {u : ValidatorIndex} {n : ℕ} {lu : Framework.RealStsMulticastMultisetLog.Local _ _ _}
    (callerKnown : (x.cfg n).nodes u = some lu) {tu : ℕ}
    (callerClock : (x.cfg n).clock u = some tu) (callerTime : tu ≤ time)
    {checkpoint : Checkpoint}
    {source : BeaconState preset fork} {parentRoot : Root} {parent : BeaconBlock preset fork}
    (sourceOk : lu.st.state.checkpointState checkpoint = .ok source)
    -- The source state's registry is within the limit.
    (within : source.RegistryWithinLimit)
    (parentOk : lu.st.state.block parentRoot = .ok parent)
    (onChain : SourceOnParentChain lu.st.state checkpoint parentRoot parent)
    (ceiling : CheckpointStakeCeiling x (2 * 10 ^ 17) time)
    -- From Gloas, honest registries must stay within the limit through `time`.
    (registries : .glamsterdam ≤ fork → HonestRegistriesWithinLimit x time) :
    SourceWindowReadsAbove x parentRoot parent u n time source ∨ HonestCollision x time := by
  -- The honest stores by the horizon agree on their blocks, or two of them collide.
  rcases blocksAgree_or_collision_direct x time with agree | collision
  swap
  · exact .inr collision
  left
  intro _ _ w k lw tw head state current first finish maximum receiverKnown receiverClock _ highK
    headOk descends currentOk firstOk finishOk stateOk read
  obtain ⟨headState, headStateFound, run, sourceEpoch⟩ :=
    headRun_of_sourceOnParentChain_direct x anchored anchorSlot positive callerKnown receiverKnown
      (agree u w n k lu lw tu tw callerKnown callerClock callerTime receiverKnown receiverClock
        highK) sourceOk parentOk onChain descends
  -- A window that covers a whole epoch weighs the source's total active stake.
  --
  -- The stake ceiling keeps that total within 64 bits.
  have stakeBound := ceiling u n lu tu callerKnown callerClock callerTime checkpoint source
    sourceOk
  obtain ⟨total, totalOk⟩ := getTotalActiveBalance_exists within
    (by change _ ≤ _ at stakeBound; omega)
  refine Store.computeCommitteeWeightBetweenSlots_exists_of_read read totalOk ?_
  -- A shorter window reads each member in the source.
  --
  -- Each member is active in the head state at the epoch of one of the window's slots.
  intro uncovered participants windowOk v member
  obtain ⟨heldWithin, -⟩ := honestRegistries_of_gated_direct registries w k lw tw receiverKnown
    receiverClock highK
  obtain ⟨slot, -, slotLe, active⟩ := active_at_slot_of_committeeWindow
    (heldWithin _ _ headStateFound) (Store.blockState_ok_iff.mpr headStateFound) windowOk v
    member
  -- That epoch is at most the epoch after the parent's, at most three epochs after the source.
  --
  -- The head state keeps the source's activity there, so the source holds the member.
  have fixed : computeEpochAtSlot preset slot ≤ activityFixedEpoch source := by
    simp only [isFullValidatorSetCovered, bind_ok_iff, mapError_ok_iff] at uncovered
    obtain ⟨afterFirst, afterFirstOk, lastOfFirst, lastOfFirstOk, afterEnd, afterEndOk, later⟩ :=
      uncovered
    -- The window ends no later than the epoch of the slot before the epoch after its start.
    have notLater : (afterEnd / preset.SLOTS_PER_EPOCH).toNat ≤
        (lastOfFirst / preset.SLOTS_PER_EPOCH).toNat := by
      simpa [pure, Except.pure, computeEpochAtSlot, UInt64.lt_iff_toNat_lt] using later
    rw [UInt64.toNat_div, UInt64.toNat_div] at notLater
    have afterFirstNat := (addChecked_ok_iff.mp afterFirstOk).2
    have lastOfFirstNat := (subChecked_ok_iff.mp lastOfFirstOk).2
    have afterEndNat := (addChecked_ok_iff.mp afterEndOk).2
    have firstNat := (addChecked_ok_iff.mp firstOk).2
    simp only [UInt64.toNat_one] at lastOfFirstNat afterEndNat firstNat
    -- That epoch is the one after the parent's.
    have lastOfFirstEq : lastOfFirst.toNat = parent.slot.toNat + preset.SLOTS_PER_EPOCH.toNat := by
      omega
    rw [lastOfFirstEq, Nat.add_div_right _ positive] at notLater
    have slotEpoch : slot.toNat / preset.SLOTS_PER_EPOCH.toNat ≤
        afterEnd.toNat / preset.SLOTS_PER_EPOCH.toNat :=
      Nat.div_le_div_right (by have := UInt64.le_iff_toNat_le.mp slotLe; omega)
    have parentHigh := onChain.2.1
    have epochBound := (computeEpochAtSlot preset slot).toNat_lt
    rw [UInt64.le_iff_toNat_le, activityFixedEpoch_toNat, sourceEpoch]
    simp only [computeEpochAtSlot, UInt64.toNat_div] at parentHigh epochBound ⊢
    have : 3 ≤ preset.MAX_SEED_LOOKAHEAD.toNat := fixedWindow
    omega
  rw [run.active _ fixed] at active
  obtain ⟨validator, held, -⟩ := isActiveAt_eq_true_iff.mp active
  exact ⟨validator, validatorAt_ok_iff.mpr held⟩

/-! ## The head of a receiver above a confirmed block -/

open Classical in
/-- A source margin and approved drift give head ancestry or a collision at the caller's parent.

The receiver is read right after a tick, its clock at least the caller's at the call, up to `last`.

The margin counts supporters and parent voters up and honest in the window, up at its slot starts.

From Gloas, honest justified states' registries must stay within the limit through `last`. -/
theorem ancestor_head_of_window_margin_direct
    (x : Framework.RealStsMulticastMultisetLog.Exec
      (honestNode config checks sources anchorState anchorBlock assignment genesisTimeMs anchor))
    (anchorStore : getForkchoiceStore config anchorState anchorBlock = .ok anchor)
    (_hclock : Framework.RealStsMulticastMultisetLog.ClockAtTime x.toObservedRun)
    (_hacts : Framework.RealStsMulticastMultisetLog.ActsWithinSkew 0 x.toObservedRun)
    {ΔW since last n call windowFirst windowSince windowLast : ℕ} {u : ValidatorIndex} {root : Root}
    {block parent : BeaconBlock preset fork}
    {caller : ValidatorIndex} {lc : Framework.RealStsMulticastMultisetLog.Local _ _ _}
    (callerKnown : (x.cfg call).nodes caller = some lc) {tc : ℕ}
    (callerClock : (x.cfg call).clock caller = some tc) (callerTime : tc ≤ last)
    (membership : VotersInHeadWindow x block.parentRoot tc last)
    (receiverTick : x.lbl n = .tick u) {lu : Framework.RealStsMulticastMultisetLog.Local _ _ _}
    (receiverKnown : (x.cfg (n + 1)).nodes u = some lu) {tu : ℕ}
    (receiverClock : (x.cfg (n + 1)).clock u = some tu) (time : tu ≤ last)
    -- The receiver's tick is long enough after its restarts.
    (receiverRestarts : RestartsBefore x 0 ΔW n u)
    -- It came online by `since`, and is up at each slot start after it, up to its reading.
    {o t₀ : ℕ} (receiverOnline : ComesOnlineAt x u o t₀) (receiverStarted : t₀ ≤ since)
    (receiverUp : UpAtSlotStarts x u since tu)
    -- It is restarted long enough before its ticks at those slot starts.
    (receiverRestartsAt : RestartsFromSlots x 0 ΔW u since tu)
    (anchorSlot : anchorBlock.slot ≤ anchorState.slot)
    (absent : AnchorParentAbsent x last)
    {head : ForkChoiceNode} {state : BeaconState preset fork}
    {current first finish shortLast : Slot} {epoch : Epoch}
    {members participants : Std.TreeSet ValidatorIndex} {nodes : List ForkChoiceNode}
    (headRead : lu.st.state.getHead config = .ok head)
    (stateRead : lu.st.state.checkpointState lu.st.state.justifiedCheckpoint = .ok state)
    (tree : lu.st.state.getFilteredNodeTree config = .ok nodes)
    (found : lu.st.state.blocks[root]? = some block)
    (later : tc ≤ tu)
    {checkpoint : Checkpoint} {source : BeaconState preset fork} {shift : ℕ}
    -- The drift's window of honest stakes starts at `windowFirst` and ends at `windowLast`.
    --
    -- Its validators are up at each slot start after `windowSince`.
    (drift : WindowMarginDriftNear x block.parentRoot parent caller call windowFirst windowSince
      windowLast last
      checkpoint source shift) (_windowOrdered : windowFirst ≤ last)
    {bound : Epoch}
    (reads : NearJustifiedReadsSource x ΔW block.parentRoot parent caller since call last checkpoint
      bound)
    (upToDate : UpToDate config checks sources tu lu.st.view lu.st.state)
    (callerParentFound : lc.st.state.blocks[block.parentRoot]? = some parent)
    (slotRead : lu.st.state.getCurrentSlot config = .ok current)
    (epochRead : lu.st.state.getCurrentStoreEpoch config = .ok epoch)
    (horizon : epoch.toNat ≤ (computeEpochAtSlot preset parent.slot).toNat + 2)
    (firstOk : addChecked parent.slot 1 = .ok first)
    (lastOk : subChecked current 1 = .ok finish)
    (window : lu.st.state.getCommitteesBetweenSlots head.root first finish = .ok members)
    (shortWindow : lu.st.state.getCommitteesBetweenSlots head.root first shortLast =
      .ok participants)
    (shortLastOk : subChecked block.slot 1 = .ok shortLast)
    (route : (lu.st.state.isAncestor
        ⟨lu.st.state.justifiedCheckpoint.root, .pending⟩ ⟨root, .pending⟩ = .ok true) ∨
      ((⟨root, .pending⟩ : ForkChoiceNode) ∈ nodes ∧
        lu.st.state.isAncestor head ⟨block.parentRoot, .pending⟩ = .ok true ∧
        lu.st.state.justifiedCheckpoint.epoch ≤ bound ∧
        ∃ maximum sourceMaximum sourceScore,
      lu.st.state.computeCommitteeWeightBetweenSlots head.root state first finish =
        .ok maximum ∧
      lu.st.state.computeCommitteeWeightBetweenSlots head.root source first finish =
        .ok sourceMaximum ∧
      computeProposerScore config source = .ok sourceScore ∧
      sourceMaximum.toNat + sourceScore.toNat + shift <
      2 * Models.stake (fun v =>
        if v ∈ ((unslashedActiveBalances source).map (·.1)).toFinset
        then balanceAt source v.toNat else 0)
        {v ∈ lu.st.state.supportersOf source ⟨root, .pending⟩ |
          v ∈ UpHonest x windowFirst windowLast ∧ UpAtSlotStarts x v windowSince windowLast} +
      Models.stake (fun v =>
        if v ∈ ((unslashedActiveBalances source).map (·.1)).toFinset
        then balanceAt source v.toNat else 0)
        {v ∈ lu.st.state.parentVotersOf source participants block parent |
          v ∈ UpHonest x windowFirst windowLast ∧ UpAtSlotStarts x v windowSince windowLast}))
    {score : Gwei} (scoreOk : computeProposerScore config state = .ok score)
    (registries : .glamsterdam ≤ fork → ∀ w k l t, (x.cfg k).nodes w = some l →
      (x.cfg k).clock w = some t → t ≤ last →
      ∀ state : BeaconState preset fork, l.st.state.checkpointState
        l.st.state.justifiedCheckpoint = .ok state → state.RegistryWithinLimit) :
    lu.st.state.isAncestor head ⟨root, .pending⟩ = .ok true ∨ HonestCollision x last := by
  rcases route with justifiedAbove |
    ⟨viable, descends, boundLe, maximum, sourceMaximum, sourceScore, maximumOk, sourceMaximumOk,
      sourceScoreOk, sourceMargin⟩
  · obtain ⟨justified, justifiedKnown⟩ := Store.filterNodeTree_known tree
    exact .inl (Store.isAncestor_trans justifiedKnown found
      (Store.isAncestor_getHead headRead) justifiedAbove)
  let store := lu.st.state
  have reached := (forwardReachableWith_direct x
    (fun _ => Store.ForwardReachableWith.anchor anchorStore) (n + 1) u lu receiverKnown).1
  have callerReached := (reachable_direct x
    (fun _ => Store.Reachable.anchor anchorStore) call caller lc callerKnown).1
  rcases parent_read_or_collision callerReached reached.reachable callerParentFound descends with
    parentFound | collision
  swap
  · obtain ⟨leftBlock, rightBlock, searched, _, _, _⟩ := collision
    exact .inr ⟨caller, u, call, n + 1, lc, lu, tc, tu, callerKnown, callerClock, callerTime,
      receiverKnown, receiverClock, time, block.parentRoot,
      (block.parentRoot, leftBlock, rightBlock), searched⟩
  -- The receiver's justified block reads the source checkpoint, or two honest stores collide.
  rcases reads tc callerClock u (n + 1) lu tu head epoch receiverKnown receiverClock later time
      (ReceiverCondition.after_tick receiverTick ⟨receiverRestarts, receiverRestartsAt,
        ⟨o, t₀, receiverOnline, receiverStarted⟩, receiverUp⟩)
      upToDate headRead parentFound descends epochRead horizon boundLe with
    ⟨ordered, read⟩ | collision
  swap
  · exact .inr collision
  left
  have transported := drift tc callerClock u n lu tu head state score sourceScore current epoch
    first finish maximum sourceMaximum receiverTick receiverKnown receiverClock later time upToDate
    headRead
    parentFound descends slotRead epochRead horizon ordered read firstOk lastOk stateRead scoreOk
    sourceScoreOk maximumOk sourceMaximumOk
    {v ∈ store.supportersOf source ⟨root, .pending⟩ |
      v ∈ UpHonest x windowFirst windowLast ∧ UpAtSlotStarts x v windowSince windowLast}
    {v ∈ store.parentVotersOf source participants block parent |
      v ∈ UpHonest x windowFirst windowLast ∧ UpAtSlotStarts x v windowSince windowLast}
    (fun _ member => (Finset.mem_filter.mp member).2)
    (fun _ member => (Finset.mem_filter.mp member).2)
  -- The justified state's registry is within the limit: by its type before Gloas.
  have within : state.RegistryWithinLimit := by
    by_cases gloas : .glamsterdam ≤ fork
    · exact registries gloas u (n + 1) lu tu receiverKnown receiverClock time state stateRead
    · exact BeaconState.registryWithinLimit_of_lt (Nat.lt_of_not_le gloas) state
  -- The counts are of the validators up and honest throughout the drift's window.
  have supportTransport := guarded_supporters_le
    (J := {v | v ∈ UpHonest x windowFirst windowLast ∧ UpAtSlotStarts x v windowSince windowLast})
    (store := store)
    (state := state) (source := source) (node := ⟨root, .pending⟩)
  have parentTransport := guarded_parentVoters_le
    (J := {v | v ∈ UpHonest x windowFirst windowLast ∧ UpAtSlotStarts x v windowSince windowLast})
    (store := store) (source := source) (participants := participants) (block := block)
    (parent := parent) within
  have windowBound := Store.stake_le_computeCommitteeWeightBetweenSlots window maximumOk
    (fun _ member => Store.mem_activeMembers.mp member)
  have margin : Models.stake (fun v => balanceAt state v.toNat)
        (Store.activeMembers state members) + score.toNat <
      2 * Models.stake (fun v =>
        if v ∈ ((unslashedActiveBalances state).map (·.1)).toFinset
        then balanceAt state v.toNat else 0)
        {v ∈ store.supportersOf state ⟨root, .pending⟩ |
          v ∈ UpHonest x windowFirst windowLast ∧ UpAtSlotStarts x v windowSince windowLast} +
      Models.stake (fun v =>
        if v ∈ ((unslashedActiveBalances state).map (·.1)).toFinset
        then balanceAt state v.toNat else 0)
        {v ∈ store.parentVotersOf state participants block parent |
          v ∈ UpHonest x windowFirst windowLast ∧ UpAtSlotStarts x v windowSince windowLast} := by
    dsimp only at transported
    simp only [store, Set.mem_ofPred_eq] at transported supportTransport parentTransport ⊢
    omega
  have lower := reached.reachable.parentsBelow anchorSlot
    (absent u (n + 1) lu tu receiverKnown receiverClock time)
  have shortBefore := reached.previousBlockSlot_le_previousCurrentSlot anchorSlot
    found slotRead shortLastOk lastOk
  have boostBound : store.boostScore config ≤ score.toNat := by
    dsimp only [store]
    simp only [Store.boostScore]
    split
    · exact Nat.zero_le _
    · simp [Store.getProposerScore, stateRead, scoreOk, bind, Except.bind]
  by_cases gloas : .glamsterdam ≤ fork
  · -- From Gloas the head's walk passes the parent's pending node, where the path bound applies.
    have headDescends : store.isAncestor ⟨head.root, .pending⟩ ⟨block.parentRoot, .pending⟩ =
        .ok true := by
      rw [← Store.isAncestor_getHead_root headRead]
      exact descends
    obtain ⟨positiveS, bound⟩ := sibling_bound_of_window_margin
      (J := {v | v ∈ UpHonest x windowFirst windowLast ∧ UpAtSlotStarts x v windowSince windowLast})
      lower gloas within (nodes := nodes) found parentFound
      (fun c low ne i member => mem_window_of_mem_nodeSupporters_direct membership receiverKnown
        receiverClock later time reached lower gloas headRead parentFound headDescends slotRead
        epochRead horizon firstOk lastOk window low ne member)
      (fun v member => Store.mem_getCommitteesBetweenSlots_of_le shortWindow window shortBefore
        member)
      ((Store.boostScoreOfGloas_le_boostScore gloas).trans boostBound) margin
    -- A supporter's counted vote puts the block before the current slot.
    obtain ⟨supporter, supporterIn, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero
      (Nat.pos_iff_ne_zero.mp positiveS)
    have rootEarly := reached.forwardReachable.votesHaveOrigins.slot_lt_of_voteCountsFor
      slotRead found (Store.voteCountsFor_of_mem_supportersOf
        (Finset.mem_filter.mp supporterIn).1)
    have parentEarly := lower _ block parent found parentFound
    have currentFits := UInt64.toNat_lt current
    have rootNat := UInt64.lt_iff_toNat_lt.mp rootEarly
    have parentNat := UInt64.lt_iff_toNat_lt.mp parentEarly
    -- The three nodes of the path, from the parent's pending node to the block's.
    set start : Option Root × Models.ForkChoice.Status := (some block.parentRoot, none)
    set mid : Option Root × Models.ForkChoice.Status :=
      (some block.parentRoot, some (Store.parentPayloadStatus block parent == .full))
    set target : Option Root × Models.ForkChoice.Status := (some root, none)
    have toMid : (Store.nodeTree lower).parent target = mid :=
      Store.nodeTree_parent_of found parentFound
    have toStart : (Store.nodeTree lower).parent mid = start :=
      Models.ForkChoice.BlockTree.payloadTree_parent_some _ _
    have onPath : (Store.nodeTree lower).Ancestor start target := ⟨2, by simp [toMid, toStart]⟩
    have noDecision : ∀ y ∈ nodes, (Store.nodeTree lower).Ancestor start y.toModel →
        (Store.nodeTree lower).Ancestor y.toModel target →
        store.isPreviousSlotPayloadDecision config y = .ok false := by
      intro y _ low high
      obtain ⟨yRoot, yStatus⟩ := y
      rcases eq_of_path_two toMid toStart low high with same | same | same <;>
        simp only [ForkChoiceNode.toModel, start, mid, target, Prod.mk.injEq,
          Option.some.injEq] at same <;> obtain ⟨rfl, statusEq⟩ := same
      · exact Store.isPreviousSlotPayloadDecision_eq_false parentFound slotRead (by omega)
          (.inl (PayloadStatus.toStatus_injective statusEq))
      · exact Store.isPreviousSlotPayloadDecision_eq_false parentFound slotRead (by omega)
          (.inr (by omega))
      · exact Store.isPreviousSlotPayloadDecision_eq_false found slotRead (by omega)
          (.inl (PayloadStatus.toStatus_injective statusEq))
    -- The block descends from the justified node; when they coincide, the head descends from it.
    have closed := Store.filterNodeTree_closed (T := Store.nodeTree lower) (·.toModel) tree
      fun _ _ _ ok _ mem => Store.isChild_of_mem_getNodeChildren gloas ok mem
    have rootBelow : (Store.nodeTree lower).Ancestor (some store.justifiedCheckpoint.root, none)
        target := (closed _ viable).1
    by_cases atJustified : store.justifiedCheckpoint.root = root
    · have up := Store.isAncestor_getHead headRead
      rw [atJustified] at up
      exact up
    have justifiedAbove : (Store.nodeTree lower).Ancestor
        (some store.justifiedCheckpoint.root, none) start := by
      rcases rootBelow.eq_or_parent with same | up
      · exact absurd (Option.some.inj (Prod.mk.inj same).1) atJustified
      rw [toMid] at up
      rcases up.eq_or_parent with same | up
      · simp [mid] at same
      rwa [toStart] at up
    have nonempty : nodes.isEmpty = false := by
      cases nodes with
      | nil => cases viable
      | cons _ _ => rfl
    have walk : store.getHeadFrom config store.justifiedTally nodes
        ⟨store.justifiedCheckpoint.root, .pending⟩ = .ok head := by
      simpa [Store.getHead, tree, nonempty, bind, Except.bind] using headRead
    have parentBelowHead : (Store.nodeTree lower).Ancestor start head.toModel :=
      (Store.isAncestor_iff_of_gloas (lower := lower) gloas parentFound descends).mp rfl
    have cut := Store.getHeadFrom_of_visited (middle := ⟨block.parentRoot, .pending⟩) lower gloas
      parentBelowHead walk justifiedAbove
    exact Store.isAncestor_getHeadFrom_of_sibling_bound (start := ⟨block.parentRoot, .pending⟩)
      lower gloas tree stateRead viable
      justifiedAbove onPath noDecision
      (fun _ _ _ _ _ _ low isChild siblingIsChild path distinct =>
        ⟨fun _ => (bound _ _ _ low isChild siblingIsChild path distinct).1,
          (bound _ _ _ low isChild siblingIsChild path distinct).2⟩) cut
  have before : fork < .glamsterdam := Nat.lt_of_not_le gloas
  have pending := Store.getHead_pending before headRead
  have pendingHead : (⟨head.root, .pending⟩ : ForkChoiceNode) = head := by
    cases head
    simp_all only
  rw [← pendingHead] at descends
  -- The visited parent makes the head known.
  obtain ⟨headBlock, headKnown, _⟩ := Store.slot_le_of_isAncestor parentFound descends
  have supportBound := honest_supporters_le_weight
    (J := {v | v ∈ UpHonest x windowFirst windowLast ∧ UpAtSlotStarts x v windowSince windowLast})
    lower within found nodes
  have boostedBound := Models.ForkChoice.weight_withBoost
    (V := Store.voters state) (w := balanceAt state) (G := Store.view lower nodes)
    store.boostedRoot (store.boostScore config) (some root)
  have guarded (voters : Finset ValidatorIndex) :
      Models.stake (fun v =>
        if v ∈ ((unslashedActiveBalances state).map (·.1)).toFinset
        then balanceAt state v.toNat else 0) voters ≤
      Models.stake (fun v => balanceAt state v.toNat) voters := by
    apply Finset.sum_le_sum
    intro v _
    split
    · exact Nat.le_refl _
    · exact Nat.zero_le _
  have supportGuard := guarded
    {v ∈ store.supportersOf state ⟨root, .pending⟩ |
      v ∈ UpHonest x windowFirst windowLast ∧ UpAtSlotStarts x v windowSince windowLast}
  have parentGuard := guarded
    {v ∈ store.parentVotersOf state participants block parent |
      v ∈ UpHonest x windowFirst windowLast ∧ UpAtSlotStarts x v windowSince windowLast}
  have modelMargin : Models.stake (fun v => balanceAt state v.toNat)
        (Store.activeMembers state members) + store.boostScore config <
      2 * Models.ForkChoice.weight (Store.voters state).insertNone
        (Models.ForkChoice.boostStake (balanceAt state) (store.boostScore config))
        ((Store.view lower nodes).withBoost store.boostedRoot) (some root) +
      Models.stake (fun v => balanceAt state v.toNat)
        {v ∈ store.parentVotersOf state participants block parent |
          v ∈ UpHonest x windowFirst windowLast ∧ UpAtSlotStarts x v windowSince windowLast} := by
    simp only [store, Set.mem_ofPred_eq]
      at margin boostBound boostedBound supportGuard parentGuard supportBound ⊢
    omega
  have ghostEq := Store.getHead_eq_ghost_withBoost lower before stateRead tree headRead
  have ancestry := (Store.filterNodeTree_ancestor (lower := lower) before tree _ viable).1
  have child := (Store.blockTree_isChild_iff (lower := lower)).mpr ⟨block, found, rfl⟩
  have inView : some root ∈ (Store.view lower nodes).blocks := by
    simp only [Store.view, Models.ForkChoice.View.mem_ofBlocks, List.mem_toFinset, List.mem_map]
    exact ⟨_, ⟨_, viable, rfl⟩, .refl _⟩
  have result : (Store.blockTree lower).Ancestor (some root) (some head.root) := by
    rcases ancestry.eq_or_parent with same | above
    · rw [← same, ← ghostEq]
      exact Models.ForkChoice.ancestor_ghost _ _ _ _ _
    · rw [Store.blockTree_parent_of found] at above
      have visited := (Store.isAncestor_iff (lower := lower) parentFound rfl descends).mp rfl
      rw [← ghostEq]
      apply ancestor_ghost_of_visited_parent _ _
        ((Store.view lower nodes).withBoost store.boostedRoot) _
        (Models.ForkChoice.mem_children.mpr ⟨inView, child⟩) above
        (ghostEq ▸ visited)
      intro sibling member distinct
      exact sibling_weight_lt_of_window_margin_direct
        (J := {v | v ∈ UpHonest x windowFirst windowLast ∧
          UpAtSlotStarts x v windowSince windowLast})
        membership receiverKnown receiverClock
        later time reached lower within nodes store.boostedRoot
        (store.boostScore config) headRead found parentFound descends slotRead
        epochRead horizon firstOk lastOk window shortWindow shortBefore member distinct
        (by convert modelMargin)
  have answer := Store.isAncestor_of_blockTree_ancestor (lower := lower) headKnown
    found result
  obtain ⟨headRoot, status⟩ := head
  simp only at pending
  subst status
  exact answer

/-! ## The drift bound from a reserve over runs -/

/-- A reserve over the runs from a call's source gives the drift bound, or two stores collide.

The caller is read at the call; each receiver right after a tick of its own, up to `last`.

The reserve and the bound count validators up and honest from `windowFirst` to `last`.

The horizon bounds every honest store's epoch through `last`, and precedes the next fork. -/
theorem windowMarginDriftNear_of_runDriftReserve_direct
    (x : Framework.RealStsMulticastMultisetLog.Exec
      (honestNode config checks sources anchorState anchorBlock assignment genesisTimeMs anchor))
    (hclock : Framework.RealStsMulticastMultisetLog.ClockAtTime x.toObservedRun)
    (hacts : Framework.RealStsMulticastMultisetLog.ActsWithinSkew 0 x.toObservedRun)
    (anchored : getForkchoiceStore config anchorState anchorBlock = .ok anchor)
    (anchorSlot : anchorBlock.slot = anchorState.slot)
    (sound : Invariant anchorState) (slots : 0 < config.SLOT_DURATION_MS)
    (positive : 0 < preset.SLOTS_PER_EPOCH.toNat)
    (window : 2 * preset.SLOTS_PER_EPOCH.toNat ≤ preset.SLOTS_PER_HISTORICAL_ROOT.toNat)
    {last : ℕ} (nonzero : HeldBlockStateRootsNonzero x last)
    (unslashed : HonestCountedStatesUnslashed x last) {horizon : Epoch}
    (bounded : HonestStoreEpochsBounded x horizon last)
    (forkWindow : ∀ next ∈ config.nextFork fork, horizon.toNat < next.2.toNat)
    {u : ValidatorIndex} {n : ℕ} {lu : Framework.RealStsMulticastMultisetLog.Local _ _ _}
    (callerKnown : (x.cfg n).nodes u = some lu) {tu : ℕ}
    (callerClock : (x.cfg n).clock u = some tu) (callTime : tu ≤ last)
    -- The call's source is a checkpoint on the parent's chain, recent for the parent.
    {checkpoint : Checkpoint} {source : BeaconState preset fork} {parentRoot : Root}
    {parent : BeaconBlock preset fork}
    (sourceOk : lu.st.state.checkpointState checkpoint = .ok source)
    (onChain : SourceOnParentChain lu.st.state checkpoint parentRoot parent)
    -- The window of the honest stakes starts at `windowFirst` and ends at `last`.
    {windowFirst since : ℕ} (windowOrdered : windowFirst ≤ last) {shift : ℕ}
    (reserve : RunDriftReserve (config := config) (checks := checks)
      (J := UpHonest x windowFirst last) source shift) :
    WindowMarginDriftNear x parentRoot parent u n windowFirst since last last checkpoint
      source shift ∨ HonestCollision x last := by
  by_cases collision : HonestCollision x last
  · exact .inr collision
  left
  intro _ _ w k l t head state score sourceScore current epoch first finish maximum sourceMaximum
    tick known clock _ high _ headOk parentHeld descends currentOk epochOk near ordered read
    firstOk finishOk stateOk scoreOk sourceScoreOk maximumOk sourceMaximumOk p q inP inQ
  -- The justified epoch is within the horizon, so before the next fork.
  have justifiedLe := (justified_epoch_le_horizon_direct x anchored sound anchorSlot slots bounded
    w (k + 1) l t known clock high).1
  -- A run joins the source to the receiver's justified state, at most four epochs later.
  obtain ⟨-, -, gap, run⟩ := (justifiedRun_of_sourceOnParentChain_direct x anchored anchorSlot
    sound slots positive window nonzero callerKnown known callerClock clock callTime high sourceOk
    onChain stateOk read ordered epochOk near fun next mem =>
      Nat.lt_of_le_of_lt (UInt64.le_iff_toNat_le.mp justifiedLe)
        (forkWindow next mem)).resolve_right collision
  have honest : ∀ v ∈ p ∪ q, v ∈ UpHonest x windowFirst last := fun v mem =>
    (Finset.mem_union.mp mem).elim (fun h => (inP v h).1) (fun h => (inQ v h).1)
  -- The receiver's tick is at the real time of its reading, within the window.
  have clock₀ : (x.cfg k).clock w = some t :=
    ((x.step_at k).clock_eq (by rw [tick]; intro _; simp) (by rw [tick]; simp)).symm.trans clock
  have tickTime : x.stamp (k + 1) ≤ last := by
    rw [(tick_at_real_time x hclock hacts clock₀ tick).1]
    exact_mod_cast high
  -- No validator of the window is slashed there: the justified block's state is counted.
  have clean : ∀ v ∈ UpHonest x windowFirst last,
      (slashedFlagAt state v.toNat).getD false = false := by
    intro v hv
    obtain ⟨base, _, baseHeld, _, kept⟩ :=
      (reachable_direct x (fun _ => Store.Reachable.anchor anchored) (k + 1) w l
        known).1.checkpointStatesFromBlocks (Store.checkpointState_ok_iff.mp stateOk)
    have baseClean := unslashed w (k + 1) l t base known clock high
      ⟨_, base, baseHeld, .inl rfl⟩ v (UpHonest.not_adv hv windowOrdered tickTime)
    rcases kept with ⟨-, rfl⟩ | ⟨-, _, -, processed⟩
    · exact baseClean
    · exact (slashedFlagAt_processSlots processed v.toNat).trans baseClean
  have reserved := reserve state score sourceScore run gap clean scoreOk sourceScoreOk
    (p ∪ q) honest
  -- The window weighs at most its source weight plus the active rise.
  have windowLe := Store.computeCommitteeWeightBetweenSlots_le_add_activeRise maximumOk
    sourceMaximumOk
  -- Each honest set's unslashed stake falls by at most the fall of the two sets together.
  have fallP := stake_le_add_fall (unslashedActiveBalanceAt source)
    (unslashedActiveBalanceAt state) (s := p) (t := p ∪ q) Finset.subset_union_left
  have fallQ := stake_le_add_fall (unslashedActiveBalanceAt source)
    (unslashedActiveBalanceAt state) (s := q) (t := p ∪ q) Finset.subset_union_right
  show 2 * stake (unslashedActiveBalanceAt source) p + stake (unslashedActiveBalanceAt source) q +
      maximum.toNat + score.toNat ≤
    2 * stake (unslashedActiveBalanceAt state) p + stake (unslashedActiveBalanceAt state) q +
      sourceMaximum.toNat + sourceScore.toNat + shift
  omega



/-- A reserve over the runs from a call's source gives the drift bound, or two stores collide.

The caller is read at the call; each receiver right after a tick of its own, up to `last`.

The reserve and the bound count validators up and honest from `windowFirst` to `last`.

The horizon bounds every honest store's epoch through `last`, and precedes the next fork. -/
theorem windowMarginDriftNear_of_upRunDriftReserve_direct
    (x : Framework.RealStsMulticastMultisetLog.Exec
      (honestNode config checks sources anchorState anchorBlock assignment genesisTimeMs anchor))
    (hclock : Framework.RealStsMulticastMultisetLog.ClockAtTime x.toObservedRun)
    (hacts : Framework.RealStsMulticastMultisetLog.ActsWithinSkew 0 x.toObservedRun)
    (anchored : getForkchoiceStore config anchorState anchorBlock = .ok anchor)
    (anchorSlot : anchorBlock.slot = anchorState.slot)
    (sound : Invariant anchorState) (slots : 0 < config.SLOT_DURATION_MS)
    (positive : 0 < preset.SLOTS_PER_EPOCH.toNat)
    (window : 2 * preset.SLOTS_PER_EPOCH.toNat ≤ preset.SLOTS_PER_HISTORICAL_ROOT.toNat)
    {last : ℕ} (nonzero : HeldBlockStateRootsNonzero x last)
    (unslashed : HonestCountedStatesUnslashed x last) {horizon : Epoch}
    (bounded : HonestStoreEpochsBounded x horizon last)
    (forkWindow : ∀ next ∈ config.nextFork fork, horizon.toNat < next.2.toNat)
    {u : ValidatorIndex} {n : ℕ} {lu : Framework.RealStsMulticastMultisetLog.Local _ _ _}
    (callerKnown : (x.cfg n).nodes u = some lu) {tu : ℕ}
    (callerClock : (x.cfg n).clock u = some tu) (callTime : tu ≤ last)
    -- The call's source is a checkpoint on the parent's chain, recent for the parent.
    {checkpoint : Checkpoint} {source : BeaconState preset fork} {parentRoot : Root}
    {parent : BeaconBlock preset fork}
    (sourceOk : lu.st.state.checkpointState checkpoint = .ok source)
    (onChain : SourceOnParentChain lu.st.state checkpoint parentRoot parent)
    -- The window of the honest stakes starts at `windowFirst` and ends at `last`.
    --
    -- Its validators are up at each slot start after `since`.
    {windowFirst since : ℕ} (windowOrdered : windowFirst ≤ last) {shift : ℕ}
    (reserve : RunDriftReserve (config := config) (checks := checks)
      (J := {v | v ∈ UpHonest x windowFirst last ∧ UpAtSlotStarts x v since last}) source shift) :
    WindowMarginDriftNear x parentRoot parent u n windowFirst since last last checkpoint
      source shift ∨ HonestCollision x last := by
  by_cases collision : HonestCollision x last
  · exact .inr collision
  left
  intro _ _ w k l t head state score sourceScore current epoch first finish maximum sourceMaximum
    tick known clock _ high _ headOk parentHeld descends currentOk epochOk near ordered read
    firstOk finishOk stateOk scoreOk sourceScoreOk maximumOk sourceMaximumOk p q inP inQ
  -- The justified epoch is within the horizon, so before the next fork.
  have justifiedLe := (justified_epoch_le_horizon_direct x anchored sound anchorSlot slots bounded
    w (k + 1) l t known clock high).1
  -- A run joins the source to the receiver's justified state, at most four epochs later.
  obtain ⟨-, -, gap, run⟩ := (justifiedRun_of_sourceOnParentChain_direct x anchored anchorSlot
    sound slots positive window nonzero callerKnown known callerClock clock callTime high sourceOk
    onChain stateOk read ordered epochOk near fun next mem =>
      Nat.lt_of_le_of_lt (UInt64.le_iff_toNat_le.mp justifiedLe)
        (forkWindow next mem)).resolve_right collision
  have honest : ∀ v ∈ p ∪ q, v ∈ UpHonest x windowFirst last ∧ UpAtSlotStarts x v since last :=
    fun v mem =>
    (Finset.mem_union.mp mem).elim (inP v) (inQ v)
  -- The receiver's tick is at the real time of its reading, within the window.
  have clock₀ : (x.cfg k).clock w = some t :=
    ((x.step_at k).clock_eq (by rw [tick]; intro _; simp) (by rw [tick]; simp)).symm.trans clock
  have tickTime : x.stamp (k + 1) ≤ last := by
    rw [(tick_at_real_time x hclock hacts clock₀ tick).1]
    exact_mod_cast high
  -- No validator of the window is slashed there: the justified block's state is counted.
  have clean : ∀ v ∈ {v | v ∈ UpHonest x windowFirst last ∧ UpAtSlotStarts x v since last},
      (slashedFlagAt state v.toNat).getD false = false := by
    intro v hv
    obtain ⟨base, _, baseHeld, _, kept⟩ :=
      (reachable_direct x (fun _ => Store.Reachable.anchor anchored) (k + 1) w l
        known).1.checkpointStatesFromBlocks (Store.checkpointState_ok_iff.mp stateOk)
    have baseClean := unslashed w (k + 1) l t base known clock high
      ⟨_, base, baseHeld, .inl rfl⟩ v (UpHonest.not_adv hv.1 windowOrdered tickTime)
    rcases kept with ⟨-, rfl⟩ | ⟨-, _, -, processed⟩
    · exact baseClean
    · exact (slashedFlagAt_processSlots processed v.toNat).trans baseClean
  have reserved := reserve state score sourceScore run gap clean scoreOk sourceScoreOk
    (p ∪ q) honest
  -- The window weighs at most its source weight plus the active rise.
  have windowLe := Store.computeCommitteeWeightBetweenSlots_le_add_activeRise maximumOk
    sourceMaximumOk
  -- Each honest set's unslashed stake falls by at most the fall of the two sets together.
  have fallP := stake_le_add_fall (unslashedActiveBalanceAt source)
    (unslashedActiveBalanceAt state) (s := p) (t := p ∪ q) Finset.subset_union_left
  have fallQ := stake_le_add_fall (unslashedActiveBalanceAt source)
    (unslashedActiveBalanceAt state) (s := q) (t := p ∪ q) Finset.subset_union_right
  show 2 * stake (unslashedActiveBalanceAt source) p + stake (unslashedActiveBalanceAt source) q +
      maximum.toNat + score.toNat ≤
    2 * stake (unslashedActiveBalanceAt state) p + stake (unslashedActiveBalanceAt state) q +
      sourceMaximum.toNat + sourceScore.toNat + shift
  omega
end EthLib.Consensus.Models.Network.Direct
