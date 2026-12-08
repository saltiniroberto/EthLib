module

public import EthLib.Consensus.Proofs.ForkChoice.RstsDirectHistoricalAnchor
public import EthLib.Consensus.Proofs.ForkChoice.RstsDirectDutySupport
public import EthLib.Consensus.Proofs.ForkChoice.RstsDirectRootViable
public import EthLib.Consensus.Proofs.ForkChoice.RstsDirectTransport
public import EthLib.Consensus.Proofs.ForkChoice.RstsDirectClock
public import EthLib.Consensus.Proofs.ForkChoice.RstsDirectDutyVotes
import all EthLib.Consensus.Proofs.ForkChoice.RstsDirectWindows
import all EthLib.Consensus.Proofs.ForkChoice.RstsDirectViability

/-!
# Proofs: honest heads covered after a historical margin, on rsts runs

A caller confirms a block with a margin over its own window of committees.

Every up-to-date honest head from the call to a horizon then descends from the block.

Each head is that of a store whose validator meets the receiver condition since `since`.

Otherwise two honest stores collide, or direct-safety evidence holds from the anchor.
-/

@[expose] public section

namespace EthLib.Consensus.Models.Network.Direct

open Base Uint64 Models Serialization.Ssz

variable {preset : Preset} {fork : Fork}

variable {config : Config} {checks : SignatureChecks} {sources : BlockSources preset fork}
  {anchorState : BeaconState preset fork} {anchorBlock : BeaconBlock preset fork}
  {assignment : Assignment preset} {genesisTimeMs : UInt64} {anchor : Store preset fork}

/-! ## Alternatives up to a later time -/

/-- A collision of honest stores up to a time is one up to any later time. -/
private theorem honestCollision_of_le
    {x : Framework.RealStsMulticastMultisetLog.Exec
      (honestNode config checks sources anchorState anchorBlock assignment genesisTimeMs anchor)}
    {t time : ℕ} (le : t ≤ time) (collision : HonestCollision x t) : HonestCollision x time := by
  obtain ⟨a, b, i, j, la, lb, ta, tb, ka, ca, hta, kb, cb, htb, rest⟩ := collision
  exact ⟨a, b, i, j, la, lb, ta, tb, ka, ca, hta.trans le, kb, cb, htb.trans le, rest⟩

/-- Direct-safety evidence up to a time is evidence up to any later time. -/
private theorem historicalEvidence_of_le
    {x : Framework.RealStsMulticastMultisetLog.Exec
      (honestNode config checks sources anchorState anchorBlock assignment genesisTimeMs anchor)}
    {g : ForkedBeaconState preset} {pre : Run config checks g ⟨fork, anchorState⟩}
    {t time : ℕ} (le : t ≤ time) (evidence : HistoricalDirectSafetyEvidence x pre t) :
    HistoricalDirectSafetyEvidence x pre time := by
  obtain ⟨w, i, k, li, lk, tk, ik, ki, kk, ck, htk, rest⟩ := evidence
  exact ⟨w, i, k, li, lk, tk, ik, ki, kk, ck, htk.trans le, rest⟩

/-! ## The cover from the viability of the root -/

open Framework.RealStsMulticastMultisetLog Classical in
/-- The root is on every up-to-date honest head chain from the call up to the time.

Each head is that of a store whose validator meets the receiver condition since `since`.

The alternatives are a block collision of honest stores and historical direct-safety evidence. -/
theorem honestHeadsCover_of_viableAt_direct
    {x : Exec (honestNode config checks sources anchorState anchorBlock assignment genesisTimeMs
      anchor)} {Δ ΔW ΔR : ℕ} (pos : 0 < Δ) (delivery : Delivery x 0 Δ ΔW)
    (hclock : ClockAtTime x.toObservedRun) (hacts : ActsWithinSkew 0 x.toObservedRun)
    (relays : RelaysWithin IsBlockOrEnvelope ΔR x) (unforgeable : UnforgeableOnRun x)
    (noCut : NoCrashDuring x.toObservedRun) (slots : 0 < config.SLOT_DURATION_MS)
    (minLookahead : 1 ≤ preset.MIN_SEED_LOOKAHEAD.toNat)
    (maxLookahead : 1 ≤ preset.MAX_SEED_LOOKAHEAD.toNat)
    (ring : preset.MIN_SEED_LOOKAHEAD.toNat + 3 < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    {since time : ℕ} (admitted : BlocksAdmitted x 0 (ΔR + Δ) time)
    (half : 2 * config.CONFIRMATION_BYZANTINE_THRESHOLD.toNat ≤ 100)
    (votes : ValidatedDutyVotes x time) (fits : DelayFits fork config genesisTimeMs (ΔR + Δ))
    (prompt : Prompt x time) (windows : AssignmentWindowAgreement x time)
    (anchored : getForkchoiceStore config anchorState anchorBlock = .ok anchor)
    (sound : Invariant anchorState) (anchorSlot : anchorBlock.slot = anchorState.slot)
    (anchorBoundary : isStartSlotAtEpoch preset anchorBlock.slot = .ok true)
    (anchorGenesis : secondsToMilliseconds anchorState.genesisTime = genesisTimeMs)
    {u : ValidatorIndex}
    -- The caller is read right after a tick of its own, after its restarts by the catch-up bound.
    {n : ℕ} (callerTick : x.lbl n = .tick u) (callerRestarts : RestartsBefore x 0 ΔW n u)
    {lu₀ lu : Local _ _ _} (callerBefore : (x.cfg n).nodes u = some lu₀)
    (callerKnown : (x.cfg (n + 1)).nodes u = some lu) {tu : ℕ}
    (callerClock : (x.cfg (n + 1)).clock u = some tu)
    -- Its store right after the tick is up to date with its record right before it.
    (callerUpToDate : UpToDate config checks sources tu lu₀.st.view lu.st.state)
    {block : BeaconBlock preset fork}
    (membership : VotersInHeadWindow x block.parentRoot tu time)
    {head root : Root} {source : BeaconState preset fork}
    {slot first last beforeBlock : Slot} {parent : BeaconBlock preset fork}
    {parentParticipants : Std.TreeSet ValidatorIndex} {boost maximum : Gwei}
    (headNode : ∃ node, lu.st.state.getHead config = .ok node ∧ node.root = head)
    (slotOk : lu.st.state.getCurrentSlot config = .ok slot) {begin : UInt64}
    (beginOk : computeTimeAtSlotMs config genesisTimeMs slot = .ok begin)
    (timeEq : tu = begin.toNat)
    (blockOk : lu.st.state.block root = .ok block)
    (parentOk : lu.st.state.block block.parentRoot = .ok parent)
    {checkpoint : Checkpoint}
    (sourceOk : lu.st.state.checkpointState checkpoint = .ok source)
    (boostOk : computeProposerScore config source = .ok boost)
    (firstOk : addChecked parent.slot 1 = .ok first) (lastOk : subChecked slot 1 = .ok last)
    (beforeOk : subChecked block.slot 1 = .ok beforeBlock)
    (maximumOk : lu.st.state.computeCommitteeWeightBetweenSlots head source first last =
      .ok maximum)
    (parentParticipantsOk : lu.st.state.getCommitteesBetweenSlots head first beforeBlock =
      .ok parentParticipants)
    {shift : ℕ} {support discount adversary : Gwei} (registry : source.RegistryWithinLimit)
    (aligned : EffectiveBalancesAligned source)
    (increment : preset.EFFECTIVE_BALANCE_INCREMENT.toNat % 100 = 0)
    (supportOk : lu.st.state.scoreFromTally (lu.st.state.tallyVotes source)
      ⟨root, .pending⟩ = .ok support)
    (discountOk : lu.st.state.computeEmptySlotSupportDiscount config head source root =
      .ok discount)
    (adversaryOk : lu.st.state.getAdversarialWeight config head source root = .ok adversary)
    (margin : maximum.toNat + boost.toNat + 2 * adversary.toNat + shift <
      discount.toNat + 2 * support.toNat)
    (callerTime : tu ≤ time)
    (sourceReads : SourceWindowReadsAbove x block.parentRoot parent u (n + 1) time source)
    -- The windows start at the start of the slot after the parent's.
    {firstTime : UInt64}
    (firstTimeOk : computeTimeAtSlotMs config genesisTimeMs first = .ok firstTime)
    -- The parent's slot starts at or after `since`, the time from which the covers read receivers.
    {parentTime : UInt64}
    (parentTimeOk : computeTimeAtSlotMs config genesisTimeMs parent.slot = .ok parentTime)
    (sinceParent : since ≤ parentTime.toNat)
    -- The honest sets start `ΔW` before a time `lo` at or before the windows' start and `since`.
    {lo : ℕ} (loFirst : lo ≤ firstTime.toNat) (loSince : lo ≤ since) (loRoom : ΔW ≤ lo)
    -- The honest set ends at `windowLast`, at or after the time.
    {windowLast : ℕ} (windowEnd : time ≤ windowLast)
    {finish : Slot} {exitAllowance : ℕ}
    -- The caller's window reserve and the receivers' exits read one reserve value.
    --
    -- The reserve reads the validators up and honest from the windows' start to the window's end.
    --
    -- They are up at each slot start after `since`, up to the window's end.
    (reserve : SourceWindowReserveWith (J := {v | v ∈ UpHonest x (lo - ΔW) windowLast ∧
      UpAtSlotStarts x v since windowLast}) (config := config) lu.st.state head source first
      finish exitAllowance)
    -- A reference store read at or after the time bounds each receiver's window.
    {r : ValidatorIndex} {mr : ℕ} {lr : Local _ _ _} {tr : ℕ}
    (referenceKnown : (x.cfg mr).nodes r = some lr) (referenceClock : (x.cfg mr).clock r = some tr)
    (referenceTime : time ≤ tr)
    (referenceUpToDate : UpToDate config checks sources tr lr.st.view lr.st.state)
    {referenceSlot : Slot}
    (referenceSlotOk : lr.st.state.getCurrentSlot config = .ok referenceSlot)
    (finishOk : subChecked referenceSlot 1 = .ok finish)
    {horizon : Epoch}
    (bounded : HonestStoreEpochsBounded x horizon time)
    (roots : HeldBlockStateRootsNonzero x time)
    (unslashed : HonestCountedStatesUnslashed x time)
    (ceiling : CheckpointStakeCeiling x (2 * 10 ^ 17) time)
    (scoreFits : config.ProposerScoreFits preset (2 * 10 ^ 17))
    (parameters : DirectSafety.Parameters preset) {g : ForkedBeaconState preset}
    (genesis : Genesis config checks g) (pre : Run config checks g ⟨fork, anchorState⟩)
    (heldEarly : HeldStatesBeforeUpgrade x time)
    (enough : HeldRunStakeFloor x pre horizon time)
    (terminal : HeldTerminalStakeFloor x horizon time)
    (headDescends : lu.st.state.isAncestor ⟨head, .pending⟩ ⟨root, .pending⟩ = .ok true)
    {historical : Root} {callerEpoch historicalEpoch : Epoch} {epochStart : Slot}
    {epochStartTime : UInt64}
    (historicalBelow : lu.st.state.isAncestor ⟨block.parentRoot, .pending⟩
      ⟨historical, .pending⟩ = .ok true)
    (callerEpochOk : lu.st.state.getCurrentStoreEpoch config = .ok callerEpoch)
    (historicalEpochOk : lu.st.state.getBlockEpoch historical = .ok historicalEpoch)
    (near : callerEpoch.toNat ≤ historicalEpoch.toNat + 1)
    (epochStartOk : computeStartSlotAtEpoch preset callerEpoch = .ok epochStart)
    (epochStartTimeOk : computeTimeAtSlotMs config genesisTimeMs epochStart = .ok epochStartTime)
    (loEpoch : lo ≤ epochStartTime.toNat)
    (historyCovers : HonestHeadsCover x 0 ΔW historical since epochStartTime.toNat tu)
    -- The caller came online by its epoch's start, and is up at each later slot start.
    {o t₀ : ℕ} (callerOnline : ComesOnlineAt x u o t₀) (callerStarted : t₀ ≤ epochStartTime.toNat)
    (callerUp : UpAtSlotStarts x u epochStartTime.toNat tu)
    -- It is restarted long enough before its ticks at those slot starts.
    (callerRestartsAt : RestartsFromSlots x 0 ΔW u epochStartTime.toNat tu)
    (absent : AnchorParentAbsent x time)
    (parentCovers : HonestHeadsCover x 0 ΔW block.parentRoot since tu (time + 1))
    (fit : config.CommitteeWindowsFit preset)
    -- The viability of the root at a time may read its coverage at every earlier time.
    {bound : Epoch}
    (viableAt : ∀ T, tu ≤ T → T ≤ time → HonestHeadsCover x 0 ΔW root since tu T →
      RootViableAt x 0 ΔW root since T bound)
    -- Near receivers justified by that bound read the source checkpoint.
    --
    -- The reads take the receivers since the deadline of the parent's slot.
    {readsSince : ℕ}
    (readsSinceOk : IsAttestationDeadline fork config genesisTimeMs parent.slot readsSince)
    (reads : NearJustifiedReadsSource x ΔW block.parentRoot parent u readsSince (n + 1) time
      checkpoint bound)
    (exits : ReceiverWindowExitsNearWith x ΔW (computeEpochAtSlot preset parent.slot) source
      first since tu time exitAllowance)
    (late : LateDutyMajority x ΔW (computeEpochAtSlot preset parent.slot) lo since tu time)
    -- The drift bound and the duties read the honest set that ends at `windowLast`.
    (drift : WindowMarginDriftNear x block.parentRoot parent u (n + 1) (lo - ΔW) since windowLast
      time checkpoint source shift)
    (dutiesUp : ∀ v ∈ UpHonest x (lo - ΔW) windowLast,
      UpAtSlotStarts x v since windowLast → ∀ s committeeIndex, slot ≤ s → s ≤ finish →
      assignment.committee v s = some committeeIndex →
      ∀ deadline, IsAttestationDeadline fork config genesisTimeMs s deadline →
        ∃ i, (x.cfg i).clock v = some deadline ∧ (x.cfg i).nodes v ≠ none ∧
          v ∉ (x.cfg i).crashed)
    -- From Gloas, the anchor's registry must leave room up to the horizon.
    (room : .glamsterdam ≤ fork → AnchorRegistryRoom preset anchorState horizon) :
    HonestHeadsCover x 0 ΔW root since tu (time + 1) ∨
      HonestCollision x time ∨
      HistoricalDirectSafetyEvidence x pre time := by
  have positive := fit.positive
  by_cases clear : HonestCollision x time
  · exact .inr (.inl clear)
  -- The same-store finalized family, or the evidence alternative, once for the horizon.
  rcases finalizedFamily_or_historical_evidence_direct x anchored sound anchorSlot anchorBoundary
      slots bounded roots absent parameters genesis pre heldEarly enough terminal callerKnown
      callerClock callerTime with family | evidence
  swap
  · exact .inr (.inr evidence)
  have callerHeld : lu.st.state.blocks[root]? = some block := Store.block_ok_iff.mp blockOk
  -- The parent sits below the block, so the block's slot is positive.
  have callerReached := (reachable_direct x (fun _ => Store.Reachable.anchor anchored) (n + 1) u
    lu callerKnown).1
  have callerLower := callerReached.parentsBelow (UInt64.le_of_eq anchorSlot)
    (absent u (n + 1) lu tu callerKnown callerClock callerTime)
  have parentHeld := Store.block_ok_iff.mp parentOk
  have parentBelow := callerLower root block parent callerHeld parentHeld
  have blockPositive : 0 < block.slot.toNat := by
    have := UInt64.lt_iff_toNat_lt.mp parentBelow
    omega
  -- Honest registries stay within the limit, from the anchor's room from Gloas.
  have registries := honestRegistries_of_gated_direct fun gloas =>
    honestRegistries_of_room_direct x slots gloas anchored (UInt64.le_of_eq anchorSlot) sound
      bounded (room gloas)
  -- The caller's margin puts the block before the caller's slot: some supporter's vote counts.
  have callerForward := (forwardReachable_direct x
    (fun _ => Store.ForwardReachable.anchor anchored) (n + 1) u lu callerKnown).1
  obtain ⟨callerSlot, callerSlotOk, callerBlocks, -⟩ :=
    callerForward.slots_le_current slots (UInt64.le_of_eq anchorSlot)
  rw [slotOk, Except.ok.injEq] at callerSlotOk
  subst callerSlotOk
  have notFuture := callerBlocks root block callerHeld
  have rootEarly : block.slot < slot := by
    refine UInt64.lt_of_le_of_ne notFuture fun atSlot => ?_
    have zero : support.toNat = 0 := by
      rw [lu.st.state.getAttestationScore_toNat_eq_sum supportOk]
      have uncounted : ∀ index, lu.st.state.voteCountsFor ⟨root, .pending⟩ index =
          false := fun index => Bool.eq_false_iff.mpr fun counts => UInt64.lt_irrefl _
        (atSlot ▸ callerForward.votesHaveOrigins.slot_lt_of_voteCountsFor slotOk callerHeld counts)
      simp [uncounted]
    have discountLe := UInt64.le_iff_toNat_le.mp
      (Store.computeEmptySlotSupportDiscount_le blockOk parentOk firstOk lastOk maximumOk
        discountOk notFuture)
    omega
  -- The parent's slot starts by the caller's reading: `lo ≤ since ≤ parentTime ≤ tu`.
  have parentLe : parent.slot ≤ slot :=
    UInt64.le_of_lt (UInt64.lt_trans parentBelow rootEarly)
  have parentTimeLe : parentTime.toNat ≤ tu := timeEq ▸ slot_start_le parentTimeOk beginOk parentLe
  -- Every honest store runs on the genesis time of the anchor state.
  have storeGenesis : ∀ v j (l : Local _ _ _), (x.cfg j).nodes v = some l →
      l.st.state.genesisTimeMs = genesisTimeMs := fun v j _ known =>
    (clock_bounds_direct x v j known).choose_spec.2.1.trans
      ((getForkchoiceStore_timeMs anchored).1.trans anchorGenesis)
  -- The anchor's time is before the caller's reading.
  have afterStart : anchor.timeMs.toNat < tu := by
    have anchorLe := callerReached.anchorSlot_le (UInt64.le_of_eq anchorSlot) parentHeld
    have before : anchorState.slot < slot :=
      anchorSlot ▸ UInt64.lt_of_le_of_lt anchorLe (UInt64.lt_trans parentBelow rootEarly)
    have genesisEq' : lu.st.state.genesisTimeMs = anchor.genesisTimeMs :=
      (clock_bounds_direct x u (n + 1) callerKnown).choose_spec.2.1
    obtain ⟨nextOk, following, followingOk, followingLe⟩ :=
      Store.nextSlotStart_le_clock genesisEq' slotOk before
    have nextNat := (addChecked_ok_iff.mp nextOk).2
    simp only [UInt64.toNat_one] at nextNat
    obtain ⟨-, anchorTimeOk⟩ := getForkchoiceStore_timeMs anchored
    obtain ⟨start, startOk, startNat, -⟩ :=
      exists_timeAtSlotMs_of_le (UInt64.le_refl _) anchorTimeOk
    obtain rfl : start = anchor.timeMs := Except.ok.inj (startOk.symm.trans anchorTimeOk)
    obtain ⟨next, nextTimeOk, nextTimeNat, -⟩ :=
      exists_timeAtSlotMs_of_le (UInt64.le_refl _) followingOk
    obtain rfl : next = following := Except.ok.inj (nextTimeOk.symm.trans followingOk)
    have duration := UInt64.lt_iff_toNat_lt.mp slots
    simp only [UInt64.toNat_zero] at duration
    rw [nextNat, Nat.succ_mul] at nextTimeNat
    have nowEq := callerUpToDate.1
    omega
  -- The time induction; each step is the historical-anchor step or the duty-epoch step.
  have result := cover_of_steps_direct (x := x) (GST := 0) (ΔW := ΔW) (root := root)
    (since := since) (first := tu) (last := time)
    (P := HonestCollision x time ∨ HistoricalDirectSafetyEvidence x pre time)
    (fun T low high covers a i l t hd known clock atTime antecedent upToDate headOk => by
      subst atTime
      -- The receiver's last tick left its store, and meets the receiver condition.
      obtain ⟨m, mi, tick, lastTick, lm, knownM, clockM, sameState, sub, ready⟩ :=
        upToDate_at_last_tick_direct x known clock (show anchor.timeMs.toNat < t by omega)
          upToDate
      have cond := antecedent m mi tick lastTick lm knownM clockM sameState sub
      rw [← sameState] at headOk ⊢
      obtain ⟨o', t₁, receiverOnline, onlineSince⟩ := cond.2.2.1
      obtain ⟨nodes, _, tree, _⟩ := Store.getHead_leaf headOk
      have routeBound := viableAt t low high covers a m lm nodes hd tick knownM clockM cond ready
        headOk tree
      have route := routeBound.imp_right And.left
      rcases known_or_collision_of_viable_direct x anchored callerKnown knownM callerHeld tree
          route with known' | ⟨r, evidence, searched⟩
      swap
      · exact .inr (.inl ⟨u, a, n + 1, m + 1, lu, lm, tu, t, callerKnown, callerClock, callerTime,
          knownM, clockM, high, r, evidence, searched⟩)
      -- A root below the justified block is below the head, with no read.
      obtain ⟨justifiedBlock, justifiedFound⟩ := Store.filterNodeTree_known tree
      by_cases settled : lm.st.state.isAncestor
          ⟨lm.st.state.justifiedCheckpoint.root, .pending⟩ ⟨root, .pending⟩ = .ok true
      · exact .inl (Store.isAncestor_trans justifiedFound known' (Store.isAncestor_getHead headOk)
          settled)
      obtain ⟨current, receiverEpoch, receiverLast, currentOk, receiverEpochOk, receiverLastOk,
        blockLe⟩ := receiver_clock_reads_direct x anchored anchorSlot slots (m + 1) knownM known'
          blockPositive
      -- The receiver's clock is at or past the caller's, so the block is before its slot.
      have slotLe := currentSlot_le_of_time_le_direct x callerKnown knownM callerClock clockM low
        ready slotOk currentOk
      -- Otherwise the root is a viable strict descendant of the justified block.

      -- So the head read the justified state.

      -- From Gloas the justified block is then older than the previous slot.
      have viable := route.resolve_left settled
      have notJustified : (⟨root, .pending⟩ : ForkChoiceNode) ≠
          ⟨lm.st.state.justifiedCheckpoint.root, .pending⟩ := fun same => settled (by
        rw [same]
        exact Store.isAncestor_self (node := ⟨_, .pending⟩) justifiedFound)
      have receiverReached := (reachable_direct x (fun _ => Store.Reachable.anchor anchored)
        (m + 1) a lm knownM).1
      have justifiedEarly : .glamsterdam ≤ fork → ∃ current justifiedBlock,
          lm.st.state.getCurrentSlot config = .ok current ∧
          lm.st.state.blocks[lm.st.state.justifiedCheckpoint.root]? = some justifiedBlock ∧
            justifiedBlock.slot.toNat + 1 < current.toNat := by
        intro gloas
        have closed := Store.filterNodeTree_closed (T := Store.nodeTree (store := lm.st.state)
            (receiverReached.parentsBelow (UInt64.le_of_eq anchorSlot)
            (absent a (m + 1) lm t knownM clockM high))) (·.toModel) tree
          fun _ _ _ ok _ mem => Store.isChild_of_mem_getNodeChildren gloas ok mem
        have above := Models.ForkChoice.BlockTree.payloadTree_ancestor_fst (closed _ viable).1
        have strict := above.height_lt fun same => notJustified (by
          simp only [ForkChoiceNode.toModel] at same
          rw [Option.some.inj same])
        change (Store.blockTree _).height (some _) < (Store.blockTree _).height (some root)
          at strict
        rw [Store.blockTree_height_of justifiedFound, Store.blockTree_height_of known'] at strict
        have := UInt64.lt_iff_toNat_lt.mp (UInt64.lt_of_lt_of_le rootEarly slotLe)
        exact ⟨current, justifiedBlock, currentOk, justifiedFound, by omega⟩
      obtain ⟨state, stateOk⟩ := Store.checkpointState_justified_of_getHead tree
        headOk viable notJustified justifiedEarly
      -- The receiver's head holds its state, so each window before the current slot reads.
      obtain ⟨headBlock, headFound, -⟩ := Store.slot_le_of_isAncestor justifiedFound
        (Store.isAncestor_getHead headOk)
      obtain ⟨headState, headStateFound, -, -⟩ := receiverReached.blockStatesFromParents headFound
      have windowsOk : ∀ current high, lm.st.state.getCurrentSlot config = .ok current →
          high < current → ∃ participants,
            lm.st.state.getCommitteesBetweenSlots hd.root first high = .ok participants :=
        fun _ _ currentOk before => Store.getCommitteesBetweenSlots_exists fit
          (Store.blockState_ok_iff.mpr headStateFound)
          ((registries a (m + 1) lm t knownM clockM high).1 _ headState headStateFound) currentOk
          before
      -- The ceiling and the parameter bound give the receiver's proposer score.
      obtain ⟨score, scoreOk⟩ := computeProposerScore_exists scoreFits positive
        ((registries a (m + 1) lm t knownM clockM high).2 state stateOk)
        (ceiling a (m + 1) lm t knownM clockM high _ state stateOk)
      -- The receiver's head is above the parent, by the parent's cover at its last tick.
      have receiverParent : lm.st.state.isAncestor hd ⟨block.parentRoot, .pending⟩ = .ok true :=
        parentCovers t low (by omega) a (m + 1) lm t hd knownM clockM rfl
          (ReceiverCondition.after_tick tick cond) ready headOk
      -- Both steps conclude at the reading `t`; their alternatives also hold at the horizon.
      suffices atStep : (lm.st.state.isAncestor hd ⟨root, .pending⟩ = .ok true ∨
          HonestCollision x t) ∨ HistoricalDirectSafetyEvidence x pre t by
        rcases atStep with (ancestor | collision) | historical
        · exact .inl ancestor
        · exact .inr (.inl (honestCollision_of_le high collision))
        · exact .inr (.inr (historicalEvidence_of_le high historical))
      by_cases nearParent : receiverEpoch.toNat ≤ (computeEpochAtSlot preset parent.slot).toNat + 2
      · -- Historical-anchor step at the reading `t`.
        have lastLt : receiverLast < current := by
          have h1 := (subChecked_ok_iff.mp receiverLastOk).2
          have := UInt64.le_iff_toNat_le.mp blockLe
          simp only [UInt64.toNat_one] at h1
          exact UInt64.lt_iff_toNat_lt.mpr (by omega)
        have beforeLt : beforeBlock < current := by
          have h1 := (subChecked_ok_iff.mp beforeOk).2
          have := UInt64.le_iff_toNat_le.mp blockLe
          simp only [UInt64.toNat_one] at h1
          exact UInt64.lt_iff_toNat_lt.mpr (by omega)
        obtain ⟨window, windowOk⟩ := windowsOk current receiverLast currentOk lastLt
        obtain ⟨participants, participantsOk⟩ :=
          windowsOk current beforeBlock currentOk beforeLt
        have lastLe : receiverLast ≤ finish :=
          previousSlot_le_of_time_le_direct x knownM referenceKnown clockM referenceClock
            (high.trans referenceTime) referenceUpToDate currentOk referenceSlotOk receiverLastOk
            finishOk
        have finality := receiverFinality_of_viable_direct x anchored anchorSlot absent family
          knownM clockM high known' tree route
        -- The reserve up to the window's end, read up to the receiver's last slot.
        have reserveAt : SourceWindowReserveWith (J := {v | v ∈ UpHonest x (lo - ΔW) windowLast ∧
            UpAtSlotStarts x v since windowLast}) (config := config) lu.st.state head source first
            receiverLast exitAllowance :=
          fun low' high' ps lowLe ordered highLe participantsOk' =>
            reserve low' high' ps lowLe ordered (UInt64.le_trans highLe lastLe) participantsOk'
        -- The receiver came online by `since`, so by each deadline from the parent's slot on.
        have receiverStarted : ∀ s d, parent.slot ≤ s →
            IsAttestationDeadline fork config genesisTimeMs s d → t₁ ≤ d := by
          intro s d le deadline
          obtain ⟨sStart, due, sStartOk, -, dEq⟩ := deadline
          have := slot_start_le parentTimeOk sStartOk le
          omega
        -- It is up at the slot starts after `since`, so at those after the parent's slot.
        have receiverUp : ∀ s next (start : UInt64), parent.slot ≤ s → s < current →
            addChecked s 1 = .ok next → computeTimeAtSlotMs config genesisTimeMs next = .ok start →
            ∃ i, (x.cfg i).clock a = some start.toNat ∧ (x.cfg i).nodes a ≠ none ∧
              a ∉ (x.cfg i).crashed := by
          intro s next start le lt nextOk startOk
          obtain ⟨nextOk', following, followingOk, followingLe⟩ :=
            Store.nextSlotStart_le_clock (storeGenesis a (m + 1) lm knownM) currentOk lt
          obtain rfl : next = s + 1 := Except.ok.inj (nextOk.symm.trans nextOk')
          obtain rfl : start = following := Except.ok.inj (startOk.symm.trans followingOk)
          have after := slot_start_lt_next slots parentTimeOk le nextOk startOk
          have nowEq := ready.1
          exact cond.2.2.2 (s + 1) start startOk (by omega) (by omega)
        have step := isAncestor_getHead_of_historical_anchor_with_direct pos delivery hclock hacts
          relays unforgeable noCut slots positive minLookahead maxLookahead ring (time := t)
          (fun v w' i j lv lw' tw a' b' c' d' =>
            admitted v w' i j lv lw' tw a' b' c' (d'.trans high))
          half
          (fun v s c d a' b' m' t' o'' st le => votes v s c d a' b' m' t' o'' st (le.trans high))
          fits (Prompt.of_le_direct prompt high)
          (fun w' k l' t' a' b' c' => windows w' k l' t' a' b' (c'.trans high))
          anchored sound anchorSlot anchorBoundary callerTick callerRestarts callerBefore
          callerKnown callerClock callerUpToDate headNode slotOk beginOk timeEq blockOk parentOk
          sourceOk boostOk firstOk lastOk beforeOk maximumOk parentParticipantsOk registry aligned
          increment supportOk discountOk adversaryOk margin low (sourceReads.of_le_direct high)
          firstTimeOk loFirst loSince loRoom (high.trans windowEnd) reserveAt
          (fun w' k l' t' a' b' c' => bounded w' k l' t' a' b' (c'.trans high))
          (fun w' k l' t' a' b' c' => roots w' k l' t' a' b' (c'.trans high))
          (fun w' k l' t' st a' b' c' => unslashed w' k l' t' st a' b' (c'.trans high))
          (fun w' k l' t' a' b' c' => ceiling w' k l' t' a' b' (c'.trans high))
          parameters genesis pre
          (fun w' k l' t' a' b' c' => heldEarly w' k l' t' a' b' (c'.trans high))
          (fun w' k l' t' a' b' c' => enough w' k l' t' a' b' (c'.trans high))
          (fun w' k l' t' a' b' c' => terminal w' k l' t' a' b' (c'.trans high))
          covers headDescends historicalBelow callerEpochOk historicalEpochOk near epochStartOk
          epochStartTimeOk loEpoch historyCovers callerOnline callerStarted callerUp
          callerRestartsAt tick cond.1 knownM clockM ready known' finality headOk receiverParent
          stateOk currentOk receiverEpochOk nearParent receiverLastOk windowOk participantsOk
          (exits a (m + 1) lm t hd current receiverLast receiverEpoch knownM clockM low high
            (ReceiverCondition.after_tick tick cond) ready headOk currentOk receiverLastOk
            receiverEpochOk nearParent)
          receiverOnline receiverStarted receiverUp parentTimeOk
          (cond.2.1.mono sinceParent le_rfl)
          (fun v member up s c le le' a' d dl =>
            dutiesUp v member up s c le (UInt64.le_trans le' lastLe) a' d dl)
          (fun a' i l' t' b' c' d' => absent a' i l' t' b' c' (d'.trans high))
          (fun _ w' k l' t' a' b' c' => registries w' k l' t' a' b' (c'.trans high))
          (fun w' k l' t' a' b' c' d' => membership w' k l' t' a' b' c' (d'.trans high))
          (drift.of_le_direct high) readsSinceOk (reads.of_le_direct high clear) scoreOk tree
          routeBound
        exact step
      · -- Duty-epoch step at the reading `t`, with the late majority's complete epoch.
        obtain ⟨epoch, epochBegin, epochNext, beginTime, endTime, beginOk', nextOk, beginTimeOk,
          endTimeOk, fresh, complete, majority⟩ :=
          late a (m + 1) lm t receiverEpoch state knownM clockM low high ready receiverEpochOk
            (by omega) stateOk
        -- The late majority's members came online by the caller's reading.
        have counted : ∀ v ∈ ((unslashedActiveBalances state).map (·.1)).toFinset,
            (v ∈ UpHonest x (lo - ΔW) time ∧ UpAtSlotStarts x v since t ∧
              ∃ slot committeeIndex, epochBegin ≤ slot ∧ slot < epochNext ∧
                assignment.committee v slot = some committeeIndex ∧
                ∀ deadline, IsAttestationDeadline fork config genesisTimeMs slot deadline →
                  ∃ i, (x.cfg i).clock v = some deadline ∧ (x.cfg i).nodes v ≠ none ∧
                    v ∉ (x.cfg i).crashed) →
            v ∈ UpHonest x (lo - ΔW) t ∧ UpAtSlotStarts x v since t ∧
              ((∃ o t₁, ComesOnlineAt x v o t₁ ∧ t₁ ≤ tu) ∧
              ∃ slot committeeIndex, epochBegin ≤ slot ∧ slot < epochNext ∧
                assignment.committee v slot = some committeeIndex ∧
                ∀ deadline, IsAttestationDeadline fork config genesisTimeMs slot deadline →
                  ∃ i, (x.cfg i).clock v = some deadline ∧ (x.cfg i).nodes v ≠ none ∧
                    v ∉ (x.cfg i).crashed) := by
          intro v _ ⟨honest, up, duty⟩
          obtain ⟨o'', t₂, online, onlineLe⟩ :=
            comesOnline_of_upHonest_direct x hclock honest (by omega)
          exact ⟨UpHonest.mono honest le_rfl high, up, ⟨o'', t₂, online, by omega⟩, duty⟩
        have widened := stake_mono (w := fun v => balanceAt state v.toNat)
          (Finset.monotone_filter_right _ counted)
        have upAt : ∀ slot following (start : UInt64), epochBegin ≤ slot → slot < epochNext →
            addChecked slot 1 = .ok following →
            computeTimeAtSlotMs config genesisTimeMs following = .ok start →
            ∃ i, (x.cfg i).clock a = some start.toNat ∧ (x.cfg i).nodes a ≠ none ∧
              a ∉ (x.cfg i).crashed := by
          intro s following start le lt nextOk' startOk
          have after := slot_start_lt_next slots beginTimeOk le nextOk' startOk
          have within := next_slot_start_le lt nextOk' startOk endTimeOk
          exact cond.2.2.2 following start startOk (by omega) (by omega)
        have step := isAncestor_getHead_of_duty_epoch_or_accountable_direct pos delivery hclock
          hacts relays unforgeable noCut slots (since := since) (first := tu) (time := t)
          (fun v w' i j lv lw' tw a' b' c' d' =>
            admitted v w' i j lv lw' tw a' b' c' (d'.trans high))
          fits (Prompt.of_le_direct prompt high) anchored sound anchorSlot anchorBoundary
          parameters genesis pre
          (fun w' k l' t' a' b' c' => heldEarly w' k l' t' a' b' (c'.trans high))
          (fun w' k l' t' a' b' c' => enough w' k l' t' a' b' (c'.trans high))
          (fun w' k l' t' a' b' c' => terminal w' k l' t' a' b' (c'.trans high))
          (fun w' k l' t' a' b' c' => bounded w' k l' t' a' b' (c'.trans high))
          room
          (fun w' k l' t' a' b' c' => roots w' k l' t' a' b' (c'.trans high))
          (fun a' i l' t' b' c' d' => absent a' i l' t' b' c' (d'.trans high))
          covers (by omega) loSince loRoom receiverOnline (by omega) tick cond.1 knownM clockM
          ready known' stateOk tree route
          ⟨epoch, epochBegin, epochNext, beginTime, endTime, beginOk', nextOk, beginTimeOk,
            endTimeOk, fresh, complete,
            votes.votesInSlots_direct fits endTimeOk (complete.trans high), upAt,
            cond.2.1.mono (by omega) complete, by omega⟩
          headOk receiverParent
        exact step)
  rcases result with cover | alternative
  · exact .inl cover
  · exact .inr alternative

/-! ## The cover from the root's viability, and from its signed justification -/

/-- Every epoch is at most the largest 64-bit value. -/
private theorem epoch_le_max_direct (epoch : Epoch) : epoch ≤ UInt64.ofNat (2 ^ 64 - 1) :=
  UInt64.le_iff_toNat_le.mpr (by
    have := epoch.toNat_lt_size
    have largest : (UInt64.ofNat (2 ^ 64 - 1)).toNat = 2 ^ 64 - 1 := rfl
    rw [largest]
    simp only [UInt64.size] at this
    omega)

open Framework.RealStsMulticastMultisetLog Classical in
/-- A historical margin keeps the block on every honest head chain until the horizon.

Each head is that of a store whose validator meets the receiver condition since `since`.

Otherwise two honest stores hold different blocks at one root, or direct-safety evidence exists. -/
theorem honestHeadsCover_of_historical_anchor_direct
    {x : Exec (honestNode config checks sources anchorState anchorBlock assignment genesisTimeMs
      anchor)} {Δ ΔW ΔR : ℕ} (pos : 0 < Δ) (delivery : Delivery x 0 Δ ΔW)
    (hclock : ClockAtTime x.toObservedRun) (hacts : ActsWithinSkew 0 x.toObservedRun)
    (relays : RelaysWithin IsBlockOrEnvelope ΔR x) (unforgeable : UnforgeableOnRun x)
    (noCut : NoCrashDuring x.toObservedRun) (slots : 0 < config.SLOT_DURATION_MS)
    (minLookahead : 1 ≤ preset.MIN_SEED_LOOKAHEAD.toNat)
    (maxLookahead : 1 ≤ preset.MAX_SEED_LOOKAHEAD.toNat)
    (ring : preset.MIN_SEED_LOOKAHEAD.toNat + 3 < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    (preGloas : fork < .glamsterdam)
    {since time : ℕ} (admitted : BlocksAdmitted x 0 (ΔR + Δ) time)
    (half : 2 * config.CONFIRMATION_BYZANTINE_THRESHOLD.toNat ≤ 100)
    (votes : ValidatedDutyVotes x time) (fits : DelayFits fork config genesisTimeMs (ΔR + Δ))
    (prompt : Prompt x time) (windows : AssignmentWindowAgreement x time)
    (anchored : getForkchoiceStore config anchorState anchorBlock = .ok anchor)
    (sound : Invariant anchorState) (anchorSlot : anchorBlock.slot = anchorState.slot)
    (anchorBoundary : isStartSlotAtEpoch preset anchorBlock.slot = .ok true)
    (anchorGenesis : secondsToMilliseconds anchorState.genesisTime = genesisTimeMs)
    {u : ValidatorIndex}
    -- The caller is read right after a tick of its own, after its restarts by the catch-up bound.
    {n : ℕ} (callerTick : x.lbl n = .tick u) (callerRestarts : RestartsBefore x 0 ΔW n u)
    {lu₀ lu : Local _ _ _} (callerBefore : (x.cfg n).nodes u = some lu₀)
    (callerKnown : (x.cfg (n + 1)).nodes u = some lu) {tu : ℕ}
    (callerClock : (x.cfg (n + 1)).clock u = some tu)
    -- Its store right after the tick is up to date with its record right before it.
    (callerUpToDate : UpToDate config checks sources tu lu₀.st.view lu.st.state)
    {block : BeaconBlock preset fork}
    -- A voter activated at its vote's target two epochs after the parent is assumed in the window.
    (newVoters : NewlyActiveVotersInHeadWindow x block.parentRoot tu time)
    {head root : Root} {source : BeaconState preset fork}
    {slot first last beforeBlock : Slot} {parent : BeaconBlock preset fork}
    {parentParticipants : Std.TreeSet ValidatorIndex} {boost maximum : Gwei}
    (headNode : ∃ node, lu.st.state.getHead config = .ok node ∧ node.root = head)
    (slotOk : lu.st.state.getCurrentSlot config = .ok slot) {begin : UInt64}
    (beginOk : computeTimeAtSlotMs config genesisTimeMs slot = .ok begin)
    (timeEq : tu = begin.toNat)
    (blockOk : lu.st.state.block root = .ok block)
    (parentOk : lu.st.state.block block.parentRoot = .ok parent)
    {checkpoint : Checkpoint}
    (sourceOk : lu.st.state.checkpointState checkpoint = .ok source)
    (boostOk : computeProposerScore config source = .ok boost)
    (firstOk : addChecked parent.slot 1 = .ok first) (lastOk : subChecked slot 1 = .ok last)
    (beforeOk : subChecked block.slot 1 = .ok beforeBlock)
    (maximumOk : lu.st.state.computeCommitteeWeightBetweenSlots head source first last =
      .ok maximum)
    (parentParticipantsOk : lu.st.state.getCommitteesBetweenSlots head first beforeBlock =
      .ok parentParticipants)
    {shift : ℕ} {support discount adversary : Gwei} (registry : source.RegistryWithinLimit)
    (aligned : EffectiveBalancesAligned source)
    (increment : preset.EFFECTIVE_BALANCE_INCREMENT.toNat % 100 = 0)
    (supportOk : lu.st.state.scoreFromTally (lu.st.state.tallyVotes source)
      ⟨root, .pending⟩ = .ok support)
    (discountOk : lu.st.state.computeEmptySlotSupportDiscount config head source root =
      .ok discount)
    (adversaryOk : lu.st.state.getAdversarialWeight config head source root = .ok adversary)
    (margin : maximum.toNat + boost.toNat + 2 * adversary.toNat + shift <
      discount.toNat + 2 * support.toNat)
    (callerTime : tu ≤ time)
    (sourceReads : SourceWindowReadsAbove x block.parentRoot parent u (n + 1) time source)
    -- The windows start at the start of the slot after the parent's.
    {firstTime : UInt64}
    (firstTimeOk : computeTimeAtSlotMs config genesisTimeMs first = .ok firstTime)
    -- The parent's slot starts at or after `since`, the time from which the covers read receivers.
    {parentTime : UInt64}
    (parentTimeOk : computeTimeAtSlotMs config genesisTimeMs parent.slot = .ok parentTime)
    (sinceParent : since ≤ parentTime.toNat)
    -- The honest sets start `ΔW` before a time `lo` at or before the windows' start and `since`.
    {lo : ℕ} (loFirst : lo ≤ firstTime.toNat) (loSince : lo ≤ since) (loRoom : ΔW ≤ lo)
    {finish : Slot}
    -- The reserve is read up to the slot before the current slot of an honest reference store.
    --
    -- It reads the validators up and honest from the windows' start to the time.
    --
    -- They are up at each slot start after `since`, up to the time.
    (reserve : SourceWindowReserve (J := {v | v ∈ UpHonest x (lo - ΔW) time ∧
      UpAtSlotStarts x v since time}) (config := config) lu.st.state head source first finish)
    -- A reference store read at or after the time bounds each receiver's window.
    {r : ValidatorIndex} {mr : ℕ} {lr : Local _ _ _} {tr : ℕ}
    (referenceKnown : (x.cfg mr).nodes r = some lr) (referenceClock : (x.cfg mr).clock r = some tr)
    (referenceTime : time ≤ tr)
    (referenceUpToDate : UpToDate config checks sources tr lr.st.view lr.st.state)
    {referenceSlot : Slot}
    (referenceSlotOk : lr.st.state.getCurrentSlot config = .ok referenceSlot)
    (finishOk : subChecked referenceSlot 1 = .ok finish)
    {horizon : Epoch}
    (bounded : HonestStoreEpochsBounded x horizon time)
    (roots : HeldBlockStateRootsNonzero x time)
    (unslashed : HonestCountedStatesUnslashed x time)
    (ceiling : CheckpointStakeCeiling x (2 * 10 ^ 17) time)
    (scoreFits : config.ProposerScoreFits preset (2 * 10 ^ 17))
    (parameters : DirectSafety.Parameters preset) {g : ForkedBeaconState preset}
    (genesis : Genesis config checks g) (pre : Run config checks g ⟨fork, anchorState⟩)
    (heldEarly : HeldStatesBeforeUpgrade x time)
    (enough : HeldRunStakeFloor x pre horizon time)
    (terminal : HeldTerminalStakeFloor x horizon time)
    (headDescends : lu.st.state.isAncestor ⟨head, .pending⟩ ⟨root, .pending⟩ = .ok true)
    {historical : Root} {callerEpoch historicalEpoch : Epoch} {epochStart : Slot}
    {epochStartTime : UInt64}
    (historicalBelow : lu.st.state.isAncestor ⟨block.parentRoot, .pending⟩
      ⟨historical, .pending⟩ = .ok true)
    (callerEpochOk : lu.st.state.getCurrentStoreEpoch config = .ok callerEpoch)
    (historicalEpochOk : lu.st.state.getBlockEpoch historical = .ok historicalEpoch)
    (near : callerEpoch.toNat ≤ historicalEpoch.toNat + 1)
    (epochStartOk : computeStartSlotAtEpoch preset callerEpoch = .ok epochStart)
    (epochStartTimeOk : computeTimeAtSlotMs config genesisTimeMs epochStart = .ok epochStartTime)
    (loEpoch : lo ≤ epochStartTime.toNat)
    (historyCovers : HonestHeadsCover x 0 ΔW historical since epochStartTime.toNat tu)
    -- The caller came online by its epoch's start, and is up at each later slot start.
    {o t₀ : ℕ} (callerOnline : ComesOnlineAt x u o t₀) (callerStarted : t₀ ≤ epochStartTime.toNat)
    (callerUp : UpAtSlotStarts x u epochStartTime.toNat tu)
    -- It is restarted long enough before its ticks at those slot starts.
    (callerRestartsAt : RestartsFromSlots x 0 ΔW u epochStartTime.toNat tu)
    (absent : AnchorParentAbsent x time)
    (parentCovers : HonestHeadsCover x 0 ΔW block.parentRoot since tu (time + 1))
    (fit : config.CommitteeWindowsFit preset)
    -- The root's viability is assumed too.
    --
    -- It says that no honest justified checkpoint over the interval conflicts with the root.
    (viable : RootViableFrom x 0 ΔW root since tu time)
    -- An assumption on the run: every near receiver reads the source checkpoint.
    --
    -- The viability gives no epoch bound, so the bound is the largest epoch.
    --
    -- The reads take the receivers since the deadline of the parent's slot.
    {readsSince : ℕ}
    (readsSinceOk : IsAttestationDeadline fork config genesisTimeMs parent.slot readsSince)
    (reads : NearJustifiedReadsSource x ΔW block.parentRoot parent u readsSince (n + 1) time
      checkpoint (UInt64.ofNat (2 ^ 64 - 1)))
    -- The exits of each receiver within two epochs of the parent are assumed.
    (exits : ReceiverWindowExitsNear x ΔW (computeEpochAtSlot preset parent.slot) source first
      since tu time)
    (late : LateDutyMajority x ΔW (computeEpochAtSlot preset parent.slot) lo since tu time)
    -- The drift bound and the duties read the honest set that ends at the time.
    (drift : WindowMarginDriftNear x block.parentRoot parent u (n + 1) (lo - ΔW) since time time
      checkpoint source shift)
    (dutiesUp : ∀ v ∈ UpHonest x (lo - ΔW) time,
      UpAtSlotStarts x v since time → ∀ s committeeIndex, slot ≤ s → s ≤ finish →
      assignment.committee v s = some committeeIndex →
      ∀ deadline, IsAttestationDeadline fork config genesisTimeMs s deadline →
        ∃ i, (x.cfg i).clock v = some deadline ∧ (x.cfg i).nodes v ≠ none ∧
          v ∉ (x.cfg i).crashed) :
    HonestHeadsCover x 0 ΔW root since tu (time + 1) ∨
      HonestCollision x time ∨
      HistoricalDirectSafetyEvidence x pre time :=
  honestHeadsCover_of_viableAt_direct pos delivery hclock hacts relays unforgeable noCut slots
    minLookahead maxLookahead ring admitted half votes fits prompt windows anchored sound
    anchorSlot anchorBoundary anchorGenesis callerTick callerRestarts callerBefore callerKnown
    callerClock callerUpToDate
    (votersInHeadWindow_of_newlyActive_direct x anchored (UInt64.le_of_eq anchorSlot)
      fit.positive minLookahead maxLookahead ring newVoters)
    headNode slotOk beginOk timeEq blockOk parentOk sourceOk boostOk firstOk lastOk beforeOk
    maximumOk parentParticipantsOk registry aligned increment supportOk discountOk adversaryOk
    margin callerTime sourceReads firstTimeOk parentTimeOk sinceParent loFirst loSince loRoom
    le_rfl reserve referenceKnown referenceClock referenceTime referenceUpToDate referenceSlotOk
    finishOk bounded roots unslashed ceiling scoreFits parameters genesis pre heldEarly enough
    terminal headDescends historicalBelow callerEpochOk historicalEpochOk near epochStartOk
    epochStartTimeOk loEpoch historyCovers callerOnline callerStarted callerUp callerRestartsAt
    absent parentCovers fit
    -- The assumed viability gives no epoch, so the largest epoch is the bound.
    (bound := UInt64.ofNat (2 ^ 64 - 1))
    (fun T low high _ w k l nodes hd tick known clock cond upToDate headOk tree =>
      (viable w k l T nodes hd tick known clock low high cond upToDate headOk tree).imp_right
        fun inTree => ⟨inTree, epoch_le_max_direct _⟩)
    readsSinceOk reads exits late drift dutiesUp
    (fun gloas => absurd gloas (Nat.not_le_of_lt preGloas))

/-- A comparable justified block and a kept leaf give the root's viability at one store. -/
private theorem route_of_split_direct {store : Store preset fork} {root : Root}
    {nodes : List ForkChoiceNode}
    (consistent : store.isAncestor ⟨store.justifiedCheckpoint.root, .pending⟩
        ⟨root, .pending⟩ = .ok true ∨
      store.isAncestor ⟨root, .pending⟩ ⟨store.justifiedCheckpoint.root, .pending⟩ = .ok true)
    (leaf : store.isAncestor ⟨root, .pending⟩ ⟨store.justifiedCheckpoint.root, .pending⟩ =
        .ok true →
      root ≠ store.justifiedCheckpoint.root → (⟨root, .pending⟩ : ForkChoiceNode) ∈ nodes) :
    store.isAncestor ⟨store.justifiedCheckpoint.root, .pending⟩ ⟨root, .pending⟩ = .ok true ∨
      (⟨root, .pending⟩ : ForkChoiceNode) ∈ nodes := by
  rcases consistent with below | above
  · exact .inl below
  by_cases same : root = store.justifiedCheckpoint.root
  · -- The root is the justified block itself, which is its own ancestor.
    left
    have read := above
    unfold Store.isAncestor at read
    obtain ⟨b, found, _⟩ := bind_ok_iff.mp read
    rw [same]
    exact Store.isAncestor_self (node := ⟨store.justifiedCheckpoint.root, .pending⟩)
      (Store.block_ok_iff.mp found)
  · exact .inr (leaf above same)

open Framework.RealStsMulticastMultisetLog Classical in
/-- A historical margin keeps the block on every honest head chain until the horizon.

Early consistency, a kept leaf and honest signers of later justified checkpoints replace viability.

Each head is that of a store whose validator meets the receiver condition since `since`. -/
theorem honestHeadsCover_of_signed_justification_direct
    {x : Exec (honestNode config checks sources anchorState anchorBlock assignment genesisTimeMs
      anchor)} {Δ ΔW ΔR : ℕ} (pos : 0 < Δ) (delivery : Delivery x 0 Δ ΔW)
    (hclock : ClockAtTime x.toObservedRun) (hacts : ActsWithinSkew 0 x.toObservedRun)
    (relays : RelaysWithin IsBlockOrEnvelope ΔR x) (unforgeable : UnforgeableOnRun x)
    (noCut : NoCrashDuring x.toObservedRun) (slots : 0 < config.SLOT_DURATION_MS)
    (minLookahead : 1 ≤ preset.MIN_SEED_LOOKAHEAD.toNat)
    (maxLookahead : 1 ≤ preset.MAX_SEED_LOOKAHEAD.toNat)
    (ring : preset.MIN_SEED_LOOKAHEAD.toNat + 3 < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    (preGloas : fork < .glamsterdam)
    {since time : ℕ} (admitted : BlocksAdmitted x 0 (ΔR + Δ) time)
    (half : 2 * config.CONFIRMATION_BYZANTINE_THRESHOLD.toNat ≤ 100)
    (votes : ValidatedDutyVotes x time) (fits : DelayFits fork config genesisTimeMs (ΔR + Δ))
    (prompt : Prompt x time) (windows : AssignmentWindowAgreement x time)
    (anchored : getForkchoiceStore config anchorState anchorBlock = .ok anchor)
    (sound : Invariant anchorState) (anchorSlot : anchorBlock.slot = anchorState.slot)
    (anchorBoundary : isStartSlotAtEpoch preset anchorBlock.slot = .ok true)
    (anchorGenesis : secondsToMilliseconds anchorState.genesisTime = genesisTimeMs)
    {u : ValidatorIndex}
    -- The caller is read right after a tick of its own, after its restarts by the catch-up bound.
    {n : ℕ} (callerTick : x.lbl n = .tick u) (callerRestarts : RestartsBefore x 0 ΔW n u)
    {lu₀ lu : Local _ _ _} (callerBefore : (x.cfg n).nodes u = some lu₀)
    (callerKnown : (x.cfg (n + 1)).nodes u = some lu) {tu : ℕ}
    (callerClock : (x.cfg (n + 1)).clock u = some tu)
    -- Its store right after the tick is up to date with its record right before it.
    (callerUpToDate : UpToDate config checks sources tu lu₀.st.view lu.st.state)
    {block : BeaconBlock preset fork}
    -- A voter activated at its vote's target two epochs after the parent is assumed in the window.
    (newVoters : NewlyActiveVotersInHeadWindow x block.parentRoot tu time)
    {head root : Root} {source : BeaconState preset fork}
    {slot first last beforeBlock : Slot} {parent : BeaconBlock preset fork}
    {parentParticipants : Std.TreeSet ValidatorIndex} {boost maximum : Gwei}
    (headNode : ∃ node, lu.st.state.getHead config = .ok node ∧ node.root = head)
    (slotOk : lu.st.state.getCurrentSlot config = .ok slot) {begin : UInt64}
    (beginOk : computeTimeAtSlotMs config genesisTimeMs slot = .ok begin)
    (timeEq : tu = begin.toNat)
    (blockOk : lu.st.state.block root = .ok block)
    (parentOk : lu.st.state.block block.parentRoot = .ok parent)
    {checkpoint : Checkpoint}
    (sourceOk : lu.st.state.checkpointState checkpoint = .ok source)
    (boostOk : computeProposerScore config source = .ok boost)
    (firstOk : addChecked parent.slot 1 = .ok first) (lastOk : subChecked slot 1 = .ok last)
    (beforeOk : subChecked block.slot 1 = .ok beforeBlock)
    (maximumOk : lu.st.state.computeCommitteeWeightBetweenSlots head source first last =
      .ok maximum)
    (parentParticipantsOk : lu.st.state.getCommitteesBetweenSlots head first beforeBlock =
      .ok parentParticipants)
    {shift : ℕ} {support discount adversary : Gwei} (registry : source.RegistryWithinLimit)
    (aligned : EffectiveBalancesAligned source)
    (increment : preset.EFFECTIVE_BALANCE_INCREMENT.toNat % 100 = 0)
    (supportOk : lu.st.state.scoreFromTally (lu.st.state.tallyVotes source)
      ⟨root, .pending⟩ = .ok support)
    (discountOk : lu.st.state.computeEmptySlotSupportDiscount config head source root =
      .ok discount)
    (adversaryOk : lu.st.state.getAdversarialWeight config head source root = .ok adversary)
    (margin : maximum.toNat + boost.toNat + 2 * adversary.toNat + shift <
      discount.toNat + 2 * support.toNat)
    (callerTime : tu ≤ time)
    (sourceReads : SourceWindowReadsAbove x block.parentRoot parent u (n + 1) time source)
    -- The windows start at the start of the slot after the parent's.
    {firstTime : UInt64}
    (firstTimeOk : computeTimeAtSlotMs config genesisTimeMs first = .ok firstTime)
    -- The parent's slot starts at or after `since`, the time from which the covers read receivers.
    {parentTime : UInt64}
    (parentTimeOk : computeTimeAtSlotMs config genesisTimeMs parent.slot = .ok parentTime)
    (sinceParent : since ≤ parentTime.toNat)
    -- The honest sets start `ΔW` before a time `lo` at or before the windows' start and `since`.
    {lo : ℕ} (loFirst : lo ≤ firstTime.toNat) (loSince : lo ≤ since) (loRoom : ΔW ≤ lo)
    {finish : Slot}
    -- The reserve is read up to the slot before the current slot of an honest reference store.
    --
    -- It reads the validators up and honest from the windows' start to the time.
    --
    -- They are up at each slot start after `since`, up to the time.
    (reserve : SourceWindowReserve (J := {v | v ∈ UpHonest x (lo - ΔW) time ∧
      UpAtSlotStarts x v since time}) (config := config) lu.st.state head source first finish)
    -- A reference store read at or after the time bounds each receiver's window.
    {r : ValidatorIndex} {mr : ℕ} {lr : Local _ _ _} {tr : ℕ}
    (referenceKnown : (x.cfg mr).nodes r = some lr) (referenceClock : (x.cfg mr).clock r = some tr)
    (referenceTime : time ≤ tr)
    (referenceUpToDate : UpToDate config checks sources tr lr.st.view lr.st.state)
    {referenceSlot : Slot}
    (referenceSlotOk : lr.st.state.getCurrentSlot config = .ok referenceSlot)
    (finishOk : subChecked referenceSlot 1 = .ok finish)
    {horizon : Epoch}
    (bounded : HonestStoreEpochsBounded x horizon time)
    (roots : HeldBlockStateRootsNonzero x time)
    (unslashed : HonestCountedStatesUnslashed x time)
    (ceiling : CheckpointStakeCeiling x (2 * 10 ^ 17) time)
    (scoreFits : config.ProposerScoreFits preset (2 * 10 ^ 17))
    (parameters : DirectSafety.Parameters preset) {g : ForkedBeaconState preset}
    (genesis : Genesis config checks g) (pre : Run config checks g ⟨fork, anchorState⟩)
    (heldEarly : HeldStatesBeforeUpgrade x time)
    (enough : HeldRunStakeFloor x pre horizon time)
    (terminal : HeldTerminalStakeFloor x horizon time)
    (headDescends : lu.st.state.isAncestor ⟨head, .pending⟩ ⟨root, .pending⟩ = .ok true)
    {historical : Root} {callerEpoch historicalEpoch : Epoch} {epochStart : Slot}
    {epochStartTime : UInt64}
    (historicalBelow : lu.st.state.isAncestor ⟨block.parentRoot, .pending⟩
      ⟨historical, .pending⟩ = .ok true)
    (callerEpochOk : lu.st.state.getCurrentStoreEpoch config = .ok callerEpoch)
    (historicalEpochOk : lu.st.state.getBlockEpoch historical = .ok historicalEpoch)
    (near : callerEpoch.toNat ≤ historicalEpoch.toNat + 1)
    (epochStartOk : computeStartSlotAtEpoch preset callerEpoch = .ok epochStart)
    (epochStartTimeOk : computeTimeAtSlotMs config genesisTimeMs epochStart = .ok epochStartTime)
    (loEpoch : lo ≤ epochStartTime.toNat)
    (historyCovers : HonestHeadsCover x 0 ΔW historical since epochStartTime.toNat tu)
    -- The caller came online by its epoch's start, and is up at each later slot start.
    {o t₀ : ℕ} (callerOnline : ComesOnlineAt x u o t₀) (callerStarted : t₀ ≤ epochStartTime.toNat)
    (callerUp : UpAtSlotStarts x u epochStartTime.toNat tu)
    -- It is restarted long enough before its ticks at those slot starts.
    (callerRestartsAt : RestartsFromSlots x 0 ΔW u epochStartTime.toNat tu)
    (absent : AnchorParentAbsent x time)
    (parentCovers : HonestHeadsCover x 0 ΔW block.parentRoot since tu (time + 1))
    (fit : config.CommitteeWindowsFit preset)
    -- Justified checkpoints of the call's epoch or before are comparable with the root.
    (consistent : EarlyJustifiedConsistent x 0 ΔW root callerEpoch since tu time)
    -- The root keeps a viable leaf when it strictly descends from the justified block.
    (leaf : RootKeepsViableLeaf x 0 ΔW root since tu time)
    -- Each later justified checkpoint has an honest signer.
    --
    -- The signer is up and honest from `ΔW` before `signLo`, at most the anchor's slot start.
    {anchorTime : UInt64}
    (anchorTimeOk : computeTimeAtSlotMs config genesisTimeMs anchorBlock.slot = .ok anchorTime)
    {signLo : ℕ} (signLoAnchor : signLo ≤ anchorTime.toNat) (signLoSince : signLo ≤ since)
    (signRoom : ΔW ≤ signLo)
    (signed : JustifiedHonestlySigned x callerEpoch (signLo - ΔW) since tu time)
    -- An assumption here: near receivers justified by the caller's epoch read the source.
    --
    -- The reads take the receivers since the deadline of the parent's slot.
    {readsSince : ℕ}
    (readsSinceOk : IsAttestationDeadline fork config genesisTimeMs parent.slot readsSince)
    (reads : NearJustifiedReadsSource x ΔW block.parentRoot parent u readsSince (n + 1) time
      checkpoint callerEpoch)
    -- The exits of each receiver within two epochs of the parent are assumed.
    (exits : ReceiverWindowExitsNear x ΔW (computeEpochAtSlot preset parent.slot) source first
      since tu time)
    (late : LateDutyMajority x ΔW (computeEpochAtSlot preset parent.slot) lo since tu time)
    -- The drift bound and the duties read the honest set that ends at the time.
    (drift : WindowMarginDriftNear x block.parentRoot parent u (n + 1) (lo - ΔW) since time time
      checkpoint source shift)
    (dutiesUp : ∀ v ∈ UpHonest x (lo - ΔW) time,
      UpAtSlotStarts x v since time → ∀ s committeeIndex, slot ≤ s → s ≤ finish →
      assignment.committee v s = some committeeIndex →
      ∀ deadline, IsAttestationDeadline fork config genesisTimeMs s deadline →
        ∃ i, (x.cfg i).clock v = some deadline ∧ (x.cfg i).nodes v ≠ none ∧
          v ∉ (x.cfg i).crashed) :
    HonestHeadsCover x 0 ΔW root since tu (time + 1) ∨
      HonestCollision x time ∨
      HistoricalDirectSafetyEvidence x pre time := by
  have positive := fit.positive
  -- Two honest stores up to the horizon collide, or no step below meets a collision.
  by_cases collide : HonestCollision x time
  · exact .inr (.inl collide)
  have callerHeld : lu.st.state.blocks[root]? = some block := Store.block_ok_iff.mp blockOk
  -- The block is at or before the call slot, and the call slot is in the caller's epoch.
  have blockLe : block.slot ≤ slot := by
    obtain ⟨current, currentOk, blocks, _⟩ := (forwardReachable_direct x
      (fun _ => Store.ForwardReachable.anchor anchored) (n + 1) u lu callerKnown).1.slots_le_current
        slots (UInt64.le_of_eq anchorSlot)
    rw [slotOk, Except.ok.injEq] at currentOk
    subst current
    exact blocks root block callerHeld
  have callEpochEq : computeEpochAtSlot preset slot = callerEpoch := by
    have read := callerEpochOk
    simp only [Store.getCurrentStoreEpoch, slotOk, bind, Except.bind, pure, Except.pure,
      Except.ok.injEq] at read
    exact read
  exact honestHeadsCover_of_viableAt_direct pos delivery hclock hacts relays unforgeable noCut
    slots minLookahead maxLookahead ring admitted half votes fits prompt windows anchored sound
    anchorSlot anchorBoundary anchorGenesis callerTick callerRestarts callerBefore callerKnown
    callerClock callerUpToDate
    (votersInHeadWindow_of_newlyActive_direct x anchored (UInt64.le_of_eq anchorSlot)
      positive minLookahead maxLookahead ring newVoters)
    headNode slotOk beginOk timeEq blockOk parentOk sourceOk boostOk firstOk lastOk beforeOk
    maximumOk parentParticipantsOk registry aligned increment supportOk discountOk adversaryOk
    margin callerTime sourceReads firstTimeOk parentTimeOk sinceParent loFirst loSince loRoom
    le_rfl reserve referenceKnown referenceClock referenceTime referenceUpToDate referenceSlotOk
    finishOk bounded roots unslashed ceiling scoreFits parameters genesis pre heldEarly enough
    terminal headDescends historicalBelow callerEpochOk historicalEpochOk near epochStartOk
    epochStartTimeOk loEpoch historyCovers callerOnline callerStarted callerUp callerRestartsAt
    absent parentCovers fit
    (fun T low high covers w k l nodes hd tick known clock cond upToDate headOk tree => by
      by_cases later : callerEpoch < l.st.state.justifiedCheckpoint.epoch
      · -- A later justified checkpoint descends from the root, through its honest signer.
        --
        -- That validator signed its vote after the call, from a head that the induction covers.
        obtain ⟨current, currentOk, _, _⟩ := (forwardReachable_direct x
          (fun _ => Store.ForwardReachable.anchor anchored) (k + 1) w l known).1.slots_le_current
            slots (UInt64.le_of_eq anchorSlot)
        exact .inl ((justified_descends_of_signer_direct x unforgeable hclock hacts anchored
          anchorSlot anchorBoundary positive fits roots callerKnown callerClock callerHeld
          callerTime beginOk timeEq blockLe callEpochEq covers high known clock rfl upToDate
          headOk currentOk later anchorTimeOk signLoAnchor signLoSince signRoom
          (signed w k l T current tick known clock low high upToDate currentOk
            later)).resolve_right collide)
      · -- An early justified checkpoint: the assumed consistency and the kept leaf.
        exact (route_of_split_direct
          (consistent w k l T tick known clock low high cond upToDate (UInt64.not_lt.mp later))
          (leaf w k l T nodes tick known clock low high cond upToDate tree)).imp_right
          fun inTree => ⟨inTree, UInt64.not_lt.mp later⟩)
    readsSinceOk reads exits late drift dutiesUp
    (fun gloas => absurd gloas (Nat.not_le_of_lt preGloas))

open Framework.RealStsMulticastMultisetLog Classical in
/-- A historical margin keeps the block on every honest head chain until the horizon.

Early consistency and a kept leaf replace viability, and Byzantine stake stays below two thirds.

So each later justified checkpoint has an honest signer, which is not a premise here.

Each head is that of a store whose validator meets the receiver condition since `since`. -/
theorem honestHeadsCover_of_byzantine_bound_direct
    {x : Exec (honestNode config checks sources anchorState anchorBlock assignment genesisTimeMs
      anchor)} {Δ ΔW ΔR : ℕ} (pos : 0 < Δ) (delivery : Delivery x 0 Δ ΔW)
    (hclock : ClockAtTime x.toObservedRun) (hacts : ActsWithinSkew 0 x.toObservedRun)
    (relays : RelaysWithin IsBlockOrEnvelope ΔR x) (unforgeable : UnforgeableOnRun x)
    (noCut : NoCrashDuring x.toObservedRun) (slots : 0 < config.SLOT_DURATION_MS)
    (minLookahead : 1 ≤ preset.MIN_SEED_LOOKAHEAD.toNat)
    (maxLookahead : 1 ≤ preset.MAX_SEED_LOOKAHEAD.toNat)
    (ring : preset.MIN_SEED_LOOKAHEAD.toNat + 3 < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    (preGloas : fork < .glamsterdam)
    {since time : ℕ} (admitted : BlocksAdmitted x 0 (ΔR + Δ) time)
    (half : 2 * config.CONFIRMATION_BYZANTINE_THRESHOLD.toNat ≤ 100)
    (votes : ValidatedDutyVotes x time) (fits : DelayFits fork config genesisTimeMs (ΔR + Δ))
    (prompt : Prompt x time) (windows : AssignmentWindowAgreement x time)
    (anchored : getForkchoiceStore config anchorState anchorBlock = .ok anchor)
    (sound : Invariant anchorState) (anchorSlot : anchorBlock.slot = anchorState.slot)
    (anchorBoundary : isStartSlotAtEpoch preset anchorBlock.slot = .ok true)
    (anchorGenesis : secondsToMilliseconds anchorState.genesisTime = genesisTimeMs)
    {u : ValidatorIndex}
    -- The caller is read right after a tick of its own, after its restarts by the catch-up bound.
    {n : ℕ} (callerTick : x.lbl n = .tick u) (callerRestarts : RestartsBefore x 0 ΔW n u)
    {lu₀ lu : Local _ _ _} (callerBefore : (x.cfg n).nodes u = some lu₀)
    (callerKnown : (x.cfg (n + 1)).nodes u = some lu) {tu : ℕ}
    (callerClock : (x.cfg (n + 1)).clock u = some tu)
    -- Its store right after the tick is up to date with its record right before it.
    (callerUpToDate : UpToDate config checks sources tu lu₀.st.view lu.st.state)
    {block : BeaconBlock preset fork}
    -- A voter activated at its vote's target two epochs after the parent is assumed in the window.
    (newVoters : NewlyActiveVotersInHeadWindow x block.parentRoot tu time)
    {head root : Root} {source : BeaconState preset fork}
    {slot first last beforeBlock : Slot} {parent : BeaconBlock preset fork}
    {parentParticipants : Std.TreeSet ValidatorIndex} {boost maximum : Gwei}
    (headNode : ∃ node, lu.st.state.getHead config = .ok node ∧ node.root = head)
    (slotOk : lu.st.state.getCurrentSlot config = .ok slot) {begin : UInt64}
    (beginOk : computeTimeAtSlotMs config genesisTimeMs slot = .ok begin)
    (timeEq : tu = begin.toNat)
    (blockOk : lu.st.state.block root = .ok block)
    (parentOk : lu.st.state.block block.parentRoot = .ok parent)
    {checkpoint : Checkpoint}
    (sourceOk : lu.st.state.checkpointState checkpoint = .ok source)
    (boostOk : computeProposerScore config source = .ok boost)
    (firstOk : addChecked parent.slot 1 = .ok first) (lastOk : subChecked slot 1 = .ok last)
    (beforeOk : subChecked block.slot 1 = .ok beforeBlock)
    (maximumOk : lu.st.state.computeCommitteeWeightBetweenSlots head source first last =
      .ok maximum)
    (parentParticipantsOk : lu.st.state.getCommitteesBetweenSlots head first beforeBlock =
      .ok parentParticipants)
    {shift : ℕ} {support discount adversary : Gwei} (registry : source.RegistryWithinLimit)
    (aligned : EffectiveBalancesAligned source)
    (increment : preset.EFFECTIVE_BALANCE_INCREMENT.toNat % 100 = 0)
    (supportOk : lu.st.state.scoreFromTally (lu.st.state.tallyVotes source)
      ⟨root, .pending⟩ = .ok support)
    (discountOk : lu.st.state.computeEmptySlotSupportDiscount config head source root =
      .ok discount)
    (adversaryOk : lu.st.state.getAdversarialWeight config head source root = .ok adversary)
    (margin : maximum.toNat + boost.toNat + 2 * adversary.toNat + shift <
      discount.toNat + 2 * support.toNat)
    (callerTime : tu ≤ time)
    (sourceReads : SourceWindowReadsAbove x block.parentRoot parent u (n + 1) time source)
    -- The windows start at the start of the slot after the parent's.
    {firstTime : UInt64}
    (firstTimeOk : computeTimeAtSlotMs config genesisTimeMs first = .ok firstTime)
    -- The parent's slot starts at or after `since`, the time from which the covers read receivers.
    {parentTime : UInt64}
    (parentTimeOk : computeTimeAtSlotMs config genesisTimeMs parent.slot = .ok parentTime)
    (sinceParent : since ≤ parentTime.toNat)
    -- The honest sets start `ΔW` before a time `lo` at or before the windows' start and `since`.
    {lo : ℕ} (loFirst : lo ≤ firstTime.toNat) (loSince : lo ≤ since) (loRoom : ΔW ≤ lo)
    {finish : Slot}
    -- The reserve is read up to the slot before the current slot of an honest reference store.
    --
    -- It reads the validators up and honest from the windows' start to the time.
    --
    -- They are up at each slot start after `since`, up to the time.
    (reserve : SourceWindowReserve (J := {v | v ∈ UpHonest x (lo - ΔW) time ∧
      UpAtSlotStarts x v since time}) (config := config) lu.st.state head source first finish)
    -- A reference store read at or after the time bounds each receiver's window.
    {r : ValidatorIndex} {mr : ℕ} {lr : Local _ _ _} {tr : ℕ}
    (referenceKnown : (x.cfg mr).nodes r = some lr) (referenceClock : (x.cfg mr).clock r = some tr)
    (referenceTime : time ≤ tr)
    (referenceUpToDate : UpToDate config checks sources tr lr.st.view lr.st.state)
    {referenceSlot : Slot}
    (referenceSlotOk : lr.st.state.getCurrentSlot config = .ok referenceSlot)
    (finishOk : subChecked referenceSlot 1 = .ok finish)
    {horizon : Epoch}
    (bounded : HonestStoreEpochsBounded x horizon time)
    (roots : HeldBlockStateRootsNonzero x time)
    (unslashed : HonestCountedStatesUnslashed x time)
    (ceiling : CheckpointStakeCeiling x (2 * 10 ^ 17) time)
    (scoreFits : config.ProposerScoreFits preset (2 * 10 ^ 17))
    (parameters : DirectSafety.Parameters preset) {g : ForkedBeaconState preset}
    (genesis : Genesis config checks g) (pre : Run config checks g ⟨fork, anchorState⟩)
    (heldEarly : HeldStatesBeforeUpgrade x time)
    (enough : HeldRunStakeFloor x pre horizon time)
    (terminal : HeldTerminalStakeFloor x horizon time)
    (headDescends : lu.st.state.isAncestor ⟨head, .pending⟩ ⟨root, .pending⟩ = .ok true)
    {historical : Root} {callerEpoch historicalEpoch : Epoch} {epochStart : Slot}
    {epochStartTime : UInt64}
    (historicalBelow : lu.st.state.isAncestor ⟨block.parentRoot, .pending⟩
      ⟨historical, .pending⟩ = .ok true)
    (callerEpochOk : lu.st.state.getCurrentStoreEpoch config = .ok callerEpoch)
    (historicalEpochOk : lu.st.state.getBlockEpoch historical = .ok historicalEpoch)
    (near : callerEpoch.toNat ≤ historicalEpoch.toNat + 1)
    (epochStartOk : computeStartSlotAtEpoch preset callerEpoch = .ok epochStart)
    (epochStartTimeOk : computeTimeAtSlotMs config genesisTimeMs epochStart = .ok epochStartTime)
    (loEpoch : lo ≤ epochStartTime.toNat)
    (historyCovers : HonestHeadsCover x 0 ΔW historical since epochStartTime.toNat tu)
    -- The caller came online by its epoch's start, and is up at each later slot start.
    {o t₀ : ℕ} (callerOnline : ComesOnlineAt x u o t₀) (callerStarted : t₀ ≤ epochStartTime.toNat)
    (callerUp : UpAtSlotStarts x u epochStartTime.toNat tu)
    -- It is restarted long enough before its ticks at those slot starts.
    (callerRestartsAt : RestartsFromSlots x 0 ΔW u epochStartTime.toNat tu)
    (absent : AnchorParentAbsent x time)
    (parentCovers : HonestHeadsCover x 0 ΔW block.parentRoot since tu (time + 1))
    (fit : config.CommitteeWindowsFit preset)
    -- Justified checkpoints of the call's epoch or before are comparable with the root.
    (consistent : EarlyJustifiedConsistent x 0 ΔW root callerEpoch since tu time)
    -- The root keeps a viable leaf when it strictly descends from the justified block.
    (leaf : RootKeepsViableLeaf x 0 ΔW root since tu time)
    -- The Byzantine bound's window starts `ΔW` before `signLo`, at most the anchor's slot start.
    {anchorTime : UInt64}
    (anchorTimeOk : computeTimeAtSlotMs config genesisTimeMs anchorBlock.slot = .ok anchorTime)
    {signLo : ℕ} (signLoAnchor : signLo ≤ anchorTime.toNat) (signLoSince : signLo ≤ since)
    (signRoom : ΔW ≤ signLo)
    -- The anchor's latest header must be the anchor block's, with a zero state root.
    (anchorHeader : anchorState.latestBlockHeader.slot = anchorBlock.slot ∧
      anchorState.latestBlockHeader.proposerIndex = anchorBlock.proposerIndex ∧
      anchorState.latestBlockHeader.parentRoot = anchorBlock.parentRoot ∧
      SszType.hashTreeRoot anchorBlock.body = .ok anchorState.latestBlockHeader.bodyRoot)
    (anchorZero : anchorState.latestBlockHeader.stateRoot = Vector.replicate 32 0)
    (delay : preset.InclusionDelayPositive)
    -- Byzantine stake is below two thirds in each state counting later votes.
    --
    -- The Byzantine validators are those not up and honest from `ΔW` before `signLo` to the time.
    --
    -- With them are those up and honest that are not up at a slot start after `since`.
    (byzantine : ByzantineCountedStake x callerEpoch (signLo - ΔW) since tu time)
    -- An assumption here: near receivers justified by the caller's epoch read the source.
    --
    -- The reads take the receivers since the deadline of the parent's slot.
    {readsSince : ℕ}
    (readsSinceOk : IsAttestationDeadline fork config genesisTimeMs parent.slot readsSince)
    (reads : NearJustifiedReadsSource x ΔW block.parentRoot parent u readsSince (n + 1) time
      checkpoint callerEpoch)
    -- The exits of each receiver within two epochs of the parent are assumed.
    (exits : ReceiverWindowExitsNear x ΔW (computeEpochAtSlot preset parent.slot) source first
      since tu time)
    (late : LateDutyMajority x ΔW (computeEpochAtSlot preset parent.slot) lo since tu time)
    -- The drift bound and the duties read the honest set that ends at the time.
    (drift : WindowMarginDriftNear x block.parentRoot parent u (n + 1) (lo - ΔW) since time time
      checkpoint source shift)
    (dutiesUp : ∀ v ∈ UpHonest x (lo - ΔW) time,
      UpAtSlotStarts x v since time → ∀ s committeeIndex, slot ≤ s → s ≤ finish →
      assignment.committee v s = some committeeIndex →
      ∀ deadline, IsAttestationDeadline fork config genesisTimeMs s deadline →
        ∃ i, (x.cfg i).clock v = some deadline ∧ (x.cfg i).nodes v ≠ none ∧
          v ∉ (x.cfg i).crashed) :
    HonestHeadsCover x 0 ΔW root since tu (time + 1) ∨
      HonestCollision x time ∨
      HistoricalDirectSafetyEvidence x pre time := by
  -- The anchor state is held at the caller, so the caller's epoch is not before the anchor's.
  have forward := (forwardReachable_direct x
    (fun _ => Store.ForwardReachable.anchor anchored) (n + 1) u lu callerKnown).1
  obtain ⟨anchorRoot, -, anchorHeld⟩ := forward.reachable.anchor_known
  obtain ⟨anchorKept, stateHeld, isAnchor, -⟩ :=
    forward.reachable.blockStatesFromParents anchorHeld
  rw [isAnchor rfl] at stateHeld
  have afterAnchor := forward.blockState_epoch_le_current slots
    (UInt64.le_of_eq anchorSlot) callerEpochOk anchorRoot anchorState stateHeld
  -- The anchor block is at or before the caller's root, so its slot starts by the call.
  have anchorOrdered : anchorTime.toNat ≤ time := by
    have rootFound := Store.block_ok_iff.mp blockOk
    have anchorLe := forward.reachable.anchorSlot_le (UInt64.le_of_eq anchorSlot) rootFound
    obtain ⟨current, currentOk, blocksLe, -⟩ :=
      forward.slots_le_current slots (UInt64.le_of_eq anchorSlot)
    obtain rfl := Except.ok.inj (slotOk.symm.trans currentOk)
    obtain ⟨anchorTime', anchorTimeOk', -, anchorLeBegin⟩ := exists_timeAtSlotMs_of_le
      (UInt64.le_trans anchorLe (blocksLe root block rootFound)) beginOk
    rw [anchorTimeOk, Except.ok.injEq] at anchorTimeOk'
    subst anchorTime'
    have := UInt64.le_iff_toNat_le.mp anchorLeBegin
    omega
  -- Each later justified checkpoint has an honest signer, from the Byzantine bound.
  exact honestHeadsCover_of_signed_justification_direct pos delivery hclock hacts relays
    unforgeable noCut slots minLookahead maxLookahead ring preGloas admitted half votes fits
    prompt windows anchored sound anchorSlot anchorBoundary anchorGenesis callerTick
    callerRestarts callerBefore callerKnown callerClock callerUpToDate newVoters headNode slotOk
    beginOk timeEq blockOk parentOk sourceOk boostOk firstOk lastOk beforeOk maximumOk
    parentParticipantsOk registry aligned increment supportOk discountOk adversaryOk margin
    callerTime sourceReads firstTimeOk parentTimeOk sinceParent loFirst loSince loRoom reserve
    referenceKnown referenceClock referenceTime referenceUpToDate referenceSlotOk finishOk
    bounded roots unslashed ceiling scoreFits parameters genesis pre heldEarly enough terminal
    headDescends historicalBelow callerEpochOk historicalEpochOk near epochStartOk
    epochStartTimeOk loEpoch historyCovers callerOnline callerStarted callerUp callerRestartsAt
    absent parentCovers fit consistent leaf anchorTimeOk signLoAnchor signLoSince signRoom
    (justifiedHonestlySigned_direct x hclock hacts anchored anchorSlot anchorHeader anchorZero
      slots parameters delay genesis pre roots absent heldEarly bounded enough terminal
      afterAnchor (by omega) byzantine)
    readsSinceOk reads exits late drift dutiesUp

/-! ## The cover from a checked call -/

open Framework.RealStsMulticastMultisetLog in
/-- A caller up to date right before its tick keeps its store and its clock right after it.

Its record of its view right after the tick holds its record right before. -/
private theorem caller_after_tick_direct
    (x : Exec (honestNode config checks sources anchorState anchorBlock assignment genesisTimeMs
      anchor))
    {u : ValidatorIndex} {n : ℕ} (callTick : x.lbl n = .tick u) {lu : Local _ _ _}
    (callerKnown : (x.cfg n).nodes u = some lu) {tu : ℕ}
    (callerClock : (x.cfg n).clock u = some tu)
    (callerUpToDate : UpToDate config checks sources tu lu.st.view lu.st.state) :
    ∃ l', (x.cfg (n + 1)).nodes u = some l' ∧ (x.cfg (n + 1)).clock u = some tu ∧
      l'.st.state = lu.st.state ∧ lu.st.view ⊆ l'.st.view := by
  have hstep := x.step n
  rw [callTick] at hstep
  obtain ⟨notAdv, -, -⟩ := hstep.up_honest (v := u) (.inl rfl)
  -- A tick corrupts no one, so the caller is still known right after it.
  have knownAfter : (x.cfg (n + 1)).nodes u ≠ none := by
    rcases step_nodes_ne_none (x.step n) (q := u) (by simp [callerKnown]) with known | corrupted
    · exact known
    · rw [hstep.adv_eq (by intro _; simp)] at corrupted
      exact absurd corrupted notAdv
  obtain ⟨l', hl'⟩ := Option.ne_none_iff_exists'.mp knownAfter
  -- A tick leaves the clock of its validator as it was.
  have clockAfter : (x.cfg (n + 1)).clock u = some tu := by
    rw [hstep.clock_eq (by intro _; simp) (by simp)]
    exact callerClock
  refine ⟨l', hl', clockAfter, ?_, view_mono_of_nodes x (Nat.le_succ n) callerKnown hl'⟩
  -- A move at the tick is a move of an up-to-date store at its reading, which keeps it.
  rcases state_eq_or_ticks_at_clock x callerKnown hl' with same | ⟨-, t, clock, moved⟩
  · exact same
  · rw [callerClock, Option.some.injEq] at clock
    subst clock
    exact callerUpToDate.2 _ moved

open Framework.RealStsMulticastMultisetLog Classical in
/-- Every up-to-date honest head descends from a checked call's confirmed root, up to the time.

Each head is that of a store whose validator meets the receiver condition since `since`.

Otherwise two honest stores collide, or historical, cross-store or held-state evidence holds. -/
theorem honestHeadsCover_of_checked_call_direct
    {x : Exec (honestNode config checks sources anchorState anchorBlock assignment genesisTimeMs
      anchor)} {Δ ΔW ΔR : ℕ} (pos : 0 < Δ) (delivery : Delivery x 0 Δ ΔW)
    (hclock : ClockAtTime x.toObservedRun) (hacts : ActsWithinSkew 0 x.toObservedRun)
    (relays : RelaysWithin IsBlockOrEnvelope ΔR x) (unforgeable : UnforgeableOnRun x)
    (noCut : NoCrashDuring x.toObservedRun) (slots : 0 < config.SLOT_DURATION_MS)
    (minLookahead : 1 ≤ preset.MIN_SEED_LOOKAHEAD.toNat)
    (maxLookahead : 1 ≤ preset.MAX_SEED_LOOKAHEAD.toNat)
    (ring : preset.MIN_SEED_LOOKAHEAD.toNat + 3 < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    {since time : ℕ} (admitted : BlocksAdmitted x 0 (ΔR + Δ) time)
    (half : 2 * config.CONFIRMATION_BYZANTINE_THRESHOLD.toNat ≤ 100)
    (votes : ValidatedDutyVotes x time) (fits : DelayFits fork config genesisTimeMs (ΔR + Δ))
    (prompt : Prompt x time) (windows : AssignmentWindowAgreement x time)
    (anchored : getForkchoiceStore config anchorState anchorBlock = .ok anchor)
    (sound : Invariant anchorState) (anchorSlot : anchorBlock.slot = anchorState.slot)
    (anchorBoundary : isStartSlotAtEpoch preset anchorBlock.slot = .ok true)
    (anchorGenesis : secondsToMilliseconds anchorState.genesisTime = genesisTimeMs)
    -- The caller is read right before its tick at the call.
    --
    -- It is after its restarts by the catch-up bound.
    {u : ValidatorIndex} {n : ℕ} (callTick : x.lbl n = .tick u)
    (callerRestarts : RestartsBefore x 0 ΔW n u) {lu : Local _ _ _}
    (callerKnown : (x.cfg n).nodes u = some lu) {tu : ℕ}
    (callerClock : (x.cfg n).clock u = some tu)
    (callerUpToDate : UpToDate config checks sources tu lu.st.view lu.st.state)
    -- The caller is up at each slot start after `since`, up to the call.
    (callerUpAtCall : UpAtSlotStarts x u since tu)
    -- It is restarted long enough before its ticks at those slot starts.
    (callerRestartsAtCall : RestartsFromSlots x 0 ΔW u since tu)
    {block : BeaconBlock preset fork}
    (newVoters : NewlyActiveVotersInHeadWindow x block.parentRoot tu time)
    {root : Root} {source : BeaconState preset fork}
    {slot first last beforeBlock : Slot} {parent : BeaconBlock preset fork}
    {parentParticipants : Std.TreeSet ValidatorIndex} {boost maximum : Gwei}
    (slotOk : lu.st.state.getCurrentSlot config = .ok slot) {begin : UInt64}
    (beginOk : computeTimeAtSlotMs config genesisTimeMs slot = .ok begin)
    (timeEq : tu = begin.toNat)
    (blockOk : lu.st.state.block root = .ok block)
    (parentOk : lu.st.state.block block.parentRoot = .ok parent)
    {checkpoint : Checkpoint}
    (sourceOk : lu.st.state.checkpointState checkpoint = .ok source)
    (boostOk : computeProposerScore config source = .ok boost)
    (firstOk : addChecked parent.slot 1 = .ok first) (lastOk : subChecked slot 1 = .ok last)
    (beforeOk : subChecked block.slot 1 = .ok beforeBlock)
    {headOfCall : ForkChoiceNode} (headOk : lu.st.state.getHead config = .ok headOfCall)
    (maximumOk : lu.st.state.computeCommitteeWeightBetweenSlots headOfCall.root source first last =
      .ok maximum)
    (parentParticipantsOk : lu.st.state.getCommitteesBetweenSlots headOfCall.root first
      beforeBlock = .ok parentParticipants)
    {shift : ℕ} {support discount adversary : Gwei} (registry : source.RegistryWithinLimit)
    (aligned : EffectiveBalancesAligned source)
    (increment : preset.EFFECTIVE_BALANCE_INCREMENT.toNat % 100 = 0)
    (supportOk : lu.st.state.scoreFromTally (lu.st.state.tallyVotes source)
      ⟨root, .pending⟩ = .ok support)
    (discountOk : lu.st.state.computeEmptySlotSupportDiscount config headOfCall.root source root =
      .ok discount)
    (adversaryOk : lu.st.state.getAdversarialWeight config headOfCall.root source root =
      .ok adversary)
    (marginLt : maximum.toNat + boost.toNat + 2 * adversary.toNat + shift <
      discount.toNat + 2 * support.toNat)
    (callerTime : tu ≤ time)
    (sourceReads : SourceWindowReadsAbove x block.parentRoot parent u (n + 1) time source)
    -- The windows start at the start of the slot after the parent's.
    {firstTime : UInt64}
    (firstTimeOk : computeTimeAtSlotMs config genesisTimeMs first = .ok firstTime)
    -- The parent's slot starts at or after `since`, the time from which the covers read receivers.
    {parentTime : UInt64}
    (parentTimeOk : computeTimeAtSlotMs config genesisTimeMs parent.slot = .ok parentTime)
    (sinceParent : since ≤ parentTime.toNat)
    -- The honest sets start `ΔW` before a time `lo` at or before the windows' start and `since`.
    {lo : ℕ} (loFirst : lo ≤ firstTime.toNat) (loSince : lo ≤ since) (loRoom : ΔW ≤ lo)
    {finish : Slot}
    -- The reserve reads the validators up and honest from the windows' start to the time.
    --
    -- They are up at each slot start after `since`, up to the time.
    (reserve : SourceWindowReserve (J := {v | v ∈ UpHonest x (lo - ΔW) time ∧
      UpAtSlotStarts x v since time}) (config := config) lu.st.state headOfCall.root source first
      finish)
    -- A reference store read at or after the time bounds each receiver's window.
    {r : ValidatorIndex} {mr : ℕ} {lr : Local _ _ _} {tr : ℕ}
    (referenceKnown : (x.cfg mr).nodes r = some lr) (referenceClock : (x.cfg mr).clock r = some tr)
    (referenceTime : time ≤ tr)
    (referenceUpToDate : UpToDate config checks sources tr lr.st.view lr.st.state)
    {referenceSlot : Slot}
    (referenceSlotOk : lr.st.state.getCurrentSlot config = .ok referenceSlot)
    (finishOk : subChecked referenceSlot 1 = .ok finish)
    {horizon : Epoch}
    (bounded : HonestStoreEpochsBounded x horizon time)
    (roots : HeldBlockStateRootsNonzero x time)
    (unslashed : HonestCountedStatesUnslashed x time)
    (ceiling : CheckpointStakeCeiling x (2 * 10 ^ 17) time)
    (scoreFits : config.ProposerScoreFits preset (2 * 10 ^ 17))
    (parameters : DirectSafety.Parameters preset) {g : ForkedBeaconState preset}
    (genesis : Genesis config checks g) (pre : Run config checks g ⟨fork, anchorState⟩)
    (heldEarly : HeldStatesBeforeUpgrade x time)
    (enough : HeldRunStakeFloor x pre horizon time)
    (terminal : HeldTerminalStakeFloor x horizon time)
    (headDescends : lu.st.state.isAncestor ⟨headOfCall.root, .pending⟩ ⟨root, .pending⟩ =
      .ok true)
    {historical : Root} {callerEpoch historicalEpoch : Epoch} {epochStart : Slot}
    {epochStartTime : UInt64}
    (historicalBelow : lu.st.state.isAncestor ⟨block.parentRoot, .pending⟩
      ⟨historical, .pending⟩ = .ok true)
    (callerEpochOk : lu.st.state.getCurrentStoreEpoch config = .ok callerEpoch)
    (historicalEpochOk : lu.st.state.getBlockEpoch historical = .ok historicalEpoch)
    (near : callerEpoch.toNat ≤ historicalEpoch.toNat + 1)
    (epochStartOk : computeStartSlotAtEpoch preset callerEpoch = .ok epochStart)
    (epochStartTimeOk : computeTimeAtSlotMs config genesisTimeMs epochStart = .ok epochStartTime)
    (loEpoch : lo ≤ epochStartTime.toNat)
    (historyCovers : HonestHeadsCover x 0 ΔW historical since epochStartTime.toNat tu)
    -- The caller came online by its epoch's start, and is up at each later slot start.
    {o t₀ : ℕ} (callerOnline : ComesOnlineAt x u o t₀) (callerStarted : t₀ ≤ epochStartTime.toNat)
    (callerUp : UpAtSlotStarts x u epochStartTime.toNat tu)
    -- It is restarted long enough before its ticks at those slot starts.
    (callerRestartsAt : RestartsFromSlots x 0 ΔW u epochStartTime.toNat tu)
    (absent : AnchorParentAbsent x time)
    (parentCovers : HonestHeadsCover x 0 ΔW block.parentRoot since tu (time + 1))
    (fit : config.CommitteeWindowsFit preset)
    {anchorEpoch : Epoch} {margin : ℕ}
    (anchorEpochOk : anchor.justifiedCheckpoint.epoch = anchorEpoch)
    (pinned : JustifiedPinned x anchorEpoch margin 0 time)
    (anchorHeader : anchorState.latestBlockHeader.slot = anchorBlock.slot ∧
      anchorState.latestBlockHeader.proposerIndex = anchorBlock.proposerIndex ∧
      anchorState.latestBlockHeader.parentRoot = anchorBlock.parentRoot ∧
      SszType.hashTreeRoot anchorBlock.body = .ok anchorState.latestBlockHeader.bodyRoot)
    (anchorZero : anchorState.latestBlockHeader.stateRoot = Vector.replicate 32 0)
    (delay : preset.InclusionDelayPositive)
    -- The Byzantine bound's window starts at the anchor epoch's first slot, the anchor block's.
    {anchorTime : UInt64}
    (anchorTimeOk : computeTimeAtSlotMs config genesisTimeMs anchorBlock.slot = .ok anchorTime)
    {signLo : ℕ} (signLoAnchor : signLo ≤ anchorTime.toNat) (signLoSince : signLo ≤ since)
    (signRoom : ΔW ≤ signLo)
    (byzantine : ByzantineCountedStake x anchorEpoch (signLo - ΔW) since 0 time)
    (included : TargetIncluded x 0 ΔW since time)
    (quorumDrift : QuorumDriftWithin x horizon time)
    (incrementPositive : 0 < preset.EFFECTIVE_BALANCE_INCREMENT.toNat)
    {fcr : FastConfirmationStore} {startRoot : Root} {chain later : List Root}
    (inputs : CallCheckpointInputs x 0 ΔW since margin anchor.finalizedCheckpoint.root u n fcr
      headOfCall startRoot root time)
    (walked : lu.st.state.getAncestorRoots headOfCall.root startRoot =
      .ok (chain ++ root :: later))
    (realized : AcceptedRealizedRecent lu.st.state (chain ++ [root]))
    (realizedHead : AcceptedRealizedHead lu.st.state config headOfCall.root (chain ++ [root]))
    (startCovers : HonestHeadsCover x 0 ΔW startRoot since tu (time + 1))
    -- Near receivers justified by the call's epoch read the source checkpoint.
    --
    -- The reads take the receivers since the deadline of the parent's slot.
    {readsSince : ℕ}
    (readsSinceOk : IsAttestationDeadline fork config genesisTimeMs parent.slot readsSince)
    (reads : NearJustifiedReadsSource x ΔW block.parentRoot parent u readsSince (n + 1) time
      checkpoint (computeEpochAtSlot preset slot))
    (exits : ReceiverWindowExitsNear x ΔW (computeEpochAtSlot preset parent.slot) source first
      since tu time)
    (late : LateDutyMajority x ΔW (computeEpochAtSlot preset parent.slot) lo since tu time)
    -- The drift bound and the duties read the honest set that ends at the time.
    (drift : WindowMarginDriftNear x block.parentRoot parent u (n + 1) (lo - ΔW) since time time
      checkpoint source shift)
    (dutiesUp : ∀ v ∈ UpHonest x (lo - ΔW) time,
      UpAtSlotStarts x v since time → ∀ s committeeIndex, slot ≤ s → s ≤ finish →
      assignment.committee v s = some committeeIndex →
      ∀ deadline, IsAttestationDeadline fork config genesisTimeMs s deadline →
        ∃ i, (x.cfg i).clock v = some deadline ∧ (x.cfg i).nodes v ≠ none ∧
          v ∉ (x.cfg i).crashed)
    -- From Gloas, the anchor's registry must leave room up to the horizon.
    (room : .glamsterdam ≤ fork → AnchorRegistryRoom preset anchorState horizon)
    -- From Gloas, the head-weight bundle must fit.
    (weights : .glamsterdam ≤ fork → config.HeadWeightsFit preset (2 * 10 ^ 17))
    -- From Gloas, each honest justified state must bound weak-head weights by `2 * 10^17` Gwei.
    (supply : .glamsterdam ≤ fork → CheckpointHeadWeightCeiling x (2 * 10 ^ 17) time)
    -- At each rollover the caller is read right after a tick, meeting the receiver condition.
    --
    -- It is up after its justified slots, and restarted long enough before its ticks there.
    (rolloverReads : ∀ l, (x.cfg n).nodes u = some l →
      ∀ (target : Checkpoint) (nextEpoch : Epoch) (first : Slot) (begin : UInt64),
      l.st.state.getCurrentTarget config headOfCall.root = .ok target →
      addChecked target.epoch 1 = .ok nextEpoch →
      computeStartSlotAtEpoch preset nextEpoch = .ok first →
      computeTimeAtSlotMs config genesisTimeMs first = .ok begin → begin.toNat ≤ time →
      ∀ k lk, x.lbl k = .tick u → (x.cfg (k + 1)).nodes u = some lk →
      (x.cfg (k + 1)).clock u = some begin.toNat →
      ReceiverCondition x 0 ΔW u since k begin.toNat ∧
        UpAfterJustifiedSlots x u lk.st.state begin.toNat ∧
        RestartsAfterJustifiedSlots x 0 ΔW u lk.st.state begin.toNat)
    -- The caller is up at a step where its clock reads the start of the epoch after the call's.
    (rolloverUp : ∀ epoch, lu.st.state.getCurrentStoreEpoch config = .ok epoch →
      ∀ (next : Epoch) (first : Slot) (begin : UInt64), addChecked epoch 1 = .ok next →
      computeStartSlotAtEpoch preset next = .ok first →
      computeTimeAtSlotMs config genesisTimeMs first = .ok begin →
      ∃ i, (x.cfg i).clock u = some begin.toNat ∧ (x.cfg i).nodes u ≠ none ∧
        u ∉ (x.cfg i).crashed)
    -- The caller restarted long enough before each of its ticks reading that start.
    (rolloverRestarts : ∀ epoch, lu.st.state.getCurrentStoreEpoch config = .ok epoch →
      ∀ (next : Epoch) (first : Slot) (begin : UInt64), addChecked epoch 1 = .ok next →
      computeStartSlotAtEpoch preset next = .ok first →
      computeTimeAtSlotMs config genesisTimeMs first = .ok begin →
      ∀ m, x.lbl m = .tick u → (x.cfg (m + 1)).clock u = some begin.toNat →
        RestartsBefore x 0 ΔW m u)
    -- The caller came online by `since`, and is up at each slot start after it, up to that start.
    {oc tc : ℕ} (callOnline : ComesOnlineAt x u oc tc) (callStarted : tc ≤ since)
    (callUp : ∀ epoch, lu.st.state.getCurrentStoreEpoch config = .ok epoch →
      ∀ (next : Epoch) (first : Slot) (begin : UInt64), addChecked epoch 1 = .ok next →
      computeStartSlotAtEpoch preset next = .ok first →
      computeTimeAtSlotMs config genesisTimeMs first = .ok begin →
      UpAtSlotStarts x u since begin.toNat)
    -- It is restarted long enough before its ticks at those slot starts.
    (callRestartsAt : ∀ epoch, lu.st.state.getCurrentStoreEpoch config = .ok epoch →
      ∀ (next : Epoch) (first : Slot) (begin : UInt64), addChecked epoch 1 = .ok next →
      computeStartSlotAtEpoch preset next = .ok first →
      computeTimeAtSlotMs config genesisTimeMs first = .ok begin →
      RestartsFromSlots x 0 ΔW u since begin.toNat)
    -- A validator up and honest from the call epoch's first slot is up at its duties there.
    (callDutiesUp : ∀ epoch, lu.st.state.getCurrentStoreEpoch config = .ok epoch →
      ∀ (epochStart : Slot) (epochBegin : UInt64),
      computeStartSlotAtEpoch preset epoch = .ok epochStart →
      computeTimeAtSlotMs config genesisTimeMs epochStart = .ok epochBegin →
      ∀ v ∈ UpHonest x (epochBegin.toNat - ΔW) time, ∀ slot index deadline,
      assignment.committee v slot = some index →
      IsAttestationDeadline fork config genesisTimeMs slot deadline →
      computeEpochAtSlot preset slot = epoch →
      ∃ i, (x.cfg i).clock v = some deadline ∧ (x.cfg i).nodes v ≠ none ∧
        v ∉ (x.cfg i).crashed) :
    HonestHeadsCover x 0 ΔW root since tu (time + 1) ∨
      HonestCollision x time ∨ HistoricalDirectSafetyEvidence x pre time ∨
      CrossStoreJustifiedEvidence x pre time ∨ HeldStateFinalityEvidence x pre time := by
  -- The caller's record right after its tick: the same store at the same reading, up to date.
  obtain ⟨l', knownAfter, clockAfter, sameState, -⟩ :=
    caller_after_tick_direct x callTick callerKnown callerClock callerUpToDate
  have upToDateAfter := store_upToDate_with_record_before_of_before_direct x callTick callerKnown
    callerClock callerUpToDate knownAfter
  -- The parent's slot is before the caller's, so `since` is before the call.
  have callerReached := (reachable_direct x (fun _ => Store.Reachable.anchor anchored) n u lu
    callerKnown).1
  have callerHeld : lu.st.state.blocks[root]? = some block := Store.block_ok_iff.mp blockOk
  have parentBelow := callerReached.parentsBelow (UInt64.le_of_eq anchorSlot)
    (absent u n lu tu callerKnown callerClock callerTime) root block parent callerHeld
    (Store.block_ok_iff.mp parentOk)
  have callerForward := (forwardReachable_direct x
    (fun _ => Store.ForwardReachable.anchor anchored) n u lu callerKnown).1
  obtain ⟨callerSlot, callerSlotOk, callerBlocks, -⟩ :=
    callerForward.slots_le_current slots (UInt64.le_of_eq anchorSlot)
  rw [slotOk, Except.ok.injEq] at callerSlotOk
  subst callerSlotOk
  have notFuture := callerBlocks root block callerHeld
  have sinceBefore : since < tu := by
    have below := UInt64.lt_iff_toNat_lt.mp parentBelow
    have atMost := UInt64.le_iff_toNat_le.mp notFuture
    have := slot_start_lt slots parentTimeOk beginOk (by omega)
    omega
  -- The callee's reserve reads the larger set of validators up and honest from the window.
  have calleeReserve : SourceWindowReserve (J := UpHonest x firstTime.toNat time)
      (config := config) lu.st.state headOfCall.root source first finish := by
    intro low high ps lowLe ordered highLe participantsOk
    have base := reserve low high ps lowLe ordered highLe participantsOk
    have narrow : {v ∈ Store.activeMembers source ps | v ∉ UpHonest x firstTime.toNat time} ⊆
        {v ∈ Store.activeMembers source ps |
          v ∉ {v | v ∈ UpHonest x (lo - ΔW) time ∧ UpAtSlotStarts x v since time}} := by
      intro v member
      simp only [Finset.mem_filter, Set.mem_ofPred_eq] at member ⊢
      exact ⟨member.1, fun ⟨honest, _⟩ => member.2 (UpHonest.mono honest (by omega) le_rfl)⟩
    have := stake_mono (w := fun v => balanceAt source v.toNat) narrow
    omega
  rcases viableAt_or_alternative_of_checked_call_direct x unforgeable noCut hclock hacts pos
      delivery relays slots minLookahead maxLookahead ring admitted votes fits prompt windows fit
      anchored sound anchorSlot anchorBoundary callTick callerKnown callerClock callerRestarts
      callerUpAtCall callerRestartsAtCall sinceBefore callerUpToDate slotOk beginOk timeEq
      blockOk parentOk firstOk lastOk maximumOk registry aligned increment supportOk discountOk
      adversaryOk marginLt callerTime firstTimeOk calleeReserve referenceKnown referenceClock
      referenceTime referenceUpToDate referenceSlotOk finishOk bounded roots unslashed parameters
      genesis pre heldEarly enough terminal headDescends historicalBelow callerEpochOk
      historicalEpochOk near absent anchorEpochOk pinned anchorHeader anchorZero delay
      anchorTimeOk signLoAnchor signLoSince signRoom byzantine included quorumDrift anchorGenesis
      incrementPositive headOk inputs walked realized realizedHead startCovers ceiling scoreFits
      room weights supply rolloverReads rolloverUp rolloverRestarts callOnline callStarted callUp
      callRestartsAt callDutiesUp with
    ⟨viable, -⟩ | alternatives
  swap
  · exact .inr alternatives
  -- #4 reads the caller right after its tick, at the same store.
  rw [← sameState] at slotOk blockOk parentOk sourceOk maximumOk parentParticipantsOk
  rw [← sameState] at supportOk discountOk adversaryOk headDescends historicalBelow
  rw [← sameState] at callerEpochOk historicalEpochOk headOk reserve
  rcases honestHeadsCover_of_viableAt_direct pos delivery hclock hacts relays unforgeable noCut
      slots minLookahead maxLookahead ring admitted half votes fits prompt windows anchored sound
      anchorSlot anchorBoundary anchorGenesis callTick callerRestarts callerKnown knownAfter
      clockAfter upToDateAfter
      (votersInHeadWindow_of_newlyActive_direct x anchored (UInt64.le_of_eq anchorSlot)
        fit.positive minLookahead maxLookahead ring newVoters)
      ⟨_, headOk, rfl⟩ slotOk beginOk timeEq blockOk parentOk sourceOk boostOk firstOk lastOk
      beforeOk maximumOk parentParticipantsOk registry aligned increment supportOk discountOk
      adversaryOk marginLt callerTime sourceReads firstTimeOk parentTimeOk sinceParent loFirst
      loSince loRoom le_rfl reserve referenceKnown referenceClock referenceTime referenceUpToDate
      referenceSlotOk finishOk bounded roots unslashed ceiling scoreFits parameters genesis pre
      heldEarly enough terminal headDescends historicalBelow callerEpochOk historicalEpochOk near
      epochStartOk epochStartTimeOk loEpoch historyCovers callerOnline callerStarted callerUp
      callerRestartsAt absent parentCovers fit viable readsSinceOk reads exits late drift dutiesUp
      room with
    cover | collision | evidence
  · exact .inl cover
  · exact .inr (.inl collision)
  · exact .inr (.inr (.inl evidence))

open Framework.RealStsMulticastMultisetLog Classical in
/-- A checked call's confirmed root is viable at each time from the call up to the time.

Each store is read right after its own tick, where it meets the receiver condition since `since`.

Otherwise two honest stores collide, or historical, cross-store or held-state evidence holds. -/
theorem rootViable_of_checked_call_direct
    {x : Exec (honestNode config checks sources anchorState anchorBlock assignment genesisTimeMs
      anchor)} {Δ ΔW ΔR : ℕ} (pos : 0 < Δ) (delivery : Delivery x 0 Δ ΔW)
    (hclock : ClockAtTime x.toObservedRun) (hacts : ActsWithinSkew 0 x.toObservedRun)
    (relays : RelaysWithin IsBlockOrEnvelope ΔR x) (unforgeable : UnforgeableOnRun x)
    (noCut : NoCrashDuring x.toObservedRun) (slots : 0 < config.SLOT_DURATION_MS)
    (minLookahead : 1 ≤ preset.MIN_SEED_LOOKAHEAD.toNat)
    (maxLookahead : 1 ≤ preset.MAX_SEED_LOOKAHEAD.toNat)
    (ring : preset.MIN_SEED_LOOKAHEAD.toNat + 3 < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    {since time : ℕ} (admitted : BlocksAdmitted x 0 (ΔR + Δ) time)
    (half : 2 * config.CONFIRMATION_BYZANTINE_THRESHOLD.toNat ≤ 100)
    (votes : ValidatedDutyVotes x time) (fits : DelayFits fork config genesisTimeMs (ΔR + Δ))
    (prompt : Prompt x time) (windows : AssignmentWindowAgreement x time)
    (anchored : getForkchoiceStore config anchorState anchorBlock = .ok anchor)
    (sound : Invariant anchorState) (anchorSlot : anchorBlock.slot = anchorState.slot)
    (anchorBoundary : isStartSlotAtEpoch preset anchorBlock.slot = .ok true)
    (anchorGenesis : secondsToMilliseconds anchorState.genesisTime = genesisTimeMs)
    -- The caller is read right before its tick at the call.
    --
    -- It is after its restarts by the catch-up bound.
    {u : ValidatorIndex} {n : ℕ} (callTick : x.lbl n = .tick u)
    (callerRestarts : RestartsBefore x 0 ΔW n u) {lu : Local _ _ _}
    (callerKnown : (x.cfg n).nodes u = some lu) {tu : ℕ}
    (callerClock : (x.cfg n).clock u = some tu)
    (callerUpToDate : UpToDate config checks sources tu lu.st.view lu.st.state)
    -- The caller is up at each slot start after `since`, up to the call.
    (callerUpAtCall : UpAtSlotStarts x u since tu)
    -- It is restarted long enough before its ticks at those slot starts.
    (callerRestartsAtCall : RestartsFromSlots x 0 ΔW u since tu)
    {block : BeaconBlock preset fork}
    (newVoters : NewlyActiveVotersInHeadWindow x block.parentRoot tu time)
    {root : Root} {source : BeaconState preset fork}
    {slot first last beforeBlock : Slot} {parent : BeaconBlock preset fork}
    {parentParticipants : Std.TreeSet ValidatorIndex} {boost maximum : Gwei}
    (slotOk : lu.st.state.getCurrentSlot config = .ok slot) {begin : UInt64}
    (beginOk : computeTimeAtSlotMs config genesisTimeMs slot = .ok begin)
    (timeEq : tu = begin.toNat)
    (blockOk : lu.st.state.block root = .ok block)
    (parentOk : lu.st.state.block block.parentRoot = .ok parent)
    {checkpoint : Checkpoint}
    (sourceOk : lu.st.state.checkpointState checkpoint = .ok source)
    (boostOk : computeProposerScore config source = .ok boost)
    (firstOk : addChecked parent.slot 1 = .ok first) (lastOk : subChecked slot 1 = .ok last)
    (beforeOk : subChecked block.slot 1 = .ok beforeBlock)
    {headOfCall : ForkChoiceNode} (headOk : lu.st.state.getHead config = .ok headOfCall)
    (maximumOk : lu.st.state.computeCommitteeWeightBetweenSlots headOfCall.root source first last =
      .ok maximum)
    (parentParticipantsOk : lu.st.state.getCommitteesBetweenSlots headOfCall.root first
      beforeBlock = .ok parentParticipants)
    {shift : ℕ} {support discount adversary : Gwei} (registry : source.RegistryWithinLimit)
    (aligned : EffectiveBalancesAligned source)
    (increment : preset.EFFECTIVE_BALANCE_INCREMENT.toNat % 100 = 0)
    (supportOk : lu.st.state.scoreFromTally (lu.st.state.tallyVotes source)
      ⟨root, .pending⟩ = .ok support)
    (discountOk : lu.st.state.computeEmptySlotSupportDiscount config headOfCall.root source root =
      .ok discount)
    (adversaryOk : lu.st.state.getAdversarialWeight config headOfCall.root source root =
      .ok adversary)
    (marginLt : maximum.toNat + boost.toNat + 2 * adversary.toNat + shift <
      discount.toNat + 2 * support.toNat)
    (callerTime : tu ≤ time)
    (sourceReads : SourceWindowReadsAbove x block.parentRoot parent u (n + 1) time source)
    -- The windows start at the start of the slot after the parent's.
    {firstTime : UInt64}
    (firstTimeOk : computeTimeAtSlotMs config genesisTimeMs first = .ok firstTime)
    -- The parent's slot starts at or after `since`, the time from which the covers read receivers.
    {parentTime : UInt64}
    (parentTimeOk : computeTimeAtSlotMs config genesisTimeMs parent.slot = .ok parentTime)
    (sinceParent : since ≤ parentTime.toNat)
    -- The honest sets start `ΔW` before a time `lo` at or before the windows' start and `since`.
    {lo : ℕ} (loFirst : lo ≤ firstTime.toNat) (loSince : lo ≤ since) (loRoom : ΔW ≤ lo)
    {finish : Slot}
    -- The reserve reads the validators up and honest from the windows' start to the time.
    --
    -- They are up at each slot start after `since`, up to the time.
    (reserve : SourceWindowReserve (J := {v | v ∈ UpHonest x (lo - ΔW) time ∧
      UpAtSlotStarts x v since time}) (config := config) lu.st.state headOfCall.root source first
      finish)
    -- A reference store read at or after the time bounds each receiver's window.
    {r : ValidatorIndex} {mr : ℕ} {lr : Local _ _ _} {tr : ℕ}
    (referenceKnown : (x.cfg mr).nodes r = some lr) (referenceClock : (x.cfg mr).clock r = some tr)
    (referenceTime : time ≤ tr)
    (referenceUpToDate : UpToDate config checks sources tr lr.st.view lr.st.state)
    {referenceSlot : Slot}
    (referenceSlotOk : lr.st.state.getCurrentSlot config = .ok referenceSlot)
    (finishOk : subChecked referenceSlot 1 = .ok finish)
    {horizon : Epoch}
    (bounded : HonestStoreEpochsBounded x horizon time)
    (roots : HeldBlockStateRootsNonzero x time)
    (unslashed : HonestCountedStatesUnslashed x time)
    (ceiling : CheckpointStakeCeiling x (2 * 10 ^ 17) time)
    (scoreFits : config.ProposerScoreFits preset (2 * 10 ^ 17))
    (parameters : DirectSafety.Parameters preset) {g : ForkedBeaconState preset}
    (genesis : Genesis config checks g) (pre : Run config checks g ⟨fork, anchorState⟩)
    (heldEarly : HeldStatesBeforeUpgrade x time)
    (enough : HeldRunStakeFloor x pre horizon time)
    (terminal : HeldTerminalStakeFloor x horizon time)
    (headDescends : lu.st.state.isAncestor ⟨headOfCall.root, .pending⟩ ⟨root, .pending⟩ =
      .ok true)
    {historical : Root} {callerEpoch historicalEpoch : Epoch} {epochStart : Slot}
    {epochStartTime : UInt64}
    (historicalBelow : lu.st.state.isAncestor ⟨block.parentRoot, .pending⟩
      ⟨historical, .pending⟩ = .ok true)
    (callerEpochOk : lu.st.state.getCurrentStoreEpoch config = .ok callerEpoch)
    (historicalEpochOk : lu.st.state.getBlockEpoch historical = .ok historicalEpoch)
    (near : callerEpoch.toNat ≤ historicalEpoch.toNat + 1)
    (epochStartOk : computeStartSlotAtEpoch preset callerEpoch = .ok epochStart)
    (epochStartTimeOk : computeTimeAtSlotMs config genesisTimeMs epochStart = .ok epochStartTime)
    (loEpoch : lo ≤ epochStartTime.toNat)
    (historyCovers : HonestHeadsCover x 0 ΔW historical since epochStartTime.toNat tu)
    -- The caller came online by its epoch's start, and is up at each later slot start.
    {o t₀ : ℕ} (callerOnline : ComesOnlineAt x u o t₀) (callerStarted : t₀ ≤ epochStartTime.toNat)
    (callerUp : UpAtSlotStarts x u epochStartTime.toNat tu)
    -- It is restarted long enough before its ticks at those slot starts.
    (callerRestartsAt : RestartsFromSlots x 0 ΔW u epochStartTime.toNat tu)
    (absent : AnchorParentAbsent x time)
    (parentCovers : HonestHeadsCover x 0 ΔW block.parentRoot since tu (time + 1))
    (fit : config.CommitteeWindowsFit preset)
    {anchorEpoch : Epoch} {margin : ℕ}
    (anchorEpochOk : anchor.justifiedCheckpoint.epoch = anchorEpoch)
    (pinned : JustifiedPinned x anchorEpoch margin 0 time)
    (anchorHeader : anchorState.latestBlockHeader.slot = anchorBlock.slot ∧
      anchorState.latestBlockHeader.proposerIndex = anchorBlock.proposerIndex ∧
      anchorState.latestBlockHeader.parentRoot = anchorBlock.parentRoot ∧
      SszType.hashTreeRoot anchorBlock.body = .ok anchorState.latestBlockHeader.bodyRoot)
    (anchorZero : anchorState.latestBlockHeader.stateRoot = Vector.replicate 32 0)
    (delay : preset.InclusionDelayPositive)
    -- The Byzantine bound's window starts at the anchor epoch's first slot, the anchor block's.
    {anchorTime : UInt64}
    (anchorTimeOk : computeTimeAtSlotMs config genesisTimeMs anchorBlock.slot = .ok anchorTime)
    {signLo : ℕ} (signLoAnchor : signLo ≤ anchorTime.toNat) (signLoSince : signLo ≤ since)
    (signRoom : ΔW ≤ signLo)
    (byzantine : ByzantineCountedStake x anchorEpoch (signLo - ΔW) since 0 time)
    (included : TargetIncluded x 0 ΔW since time)
    (quorumDrift : QuorumDriftWithin x horizon time)
    (incrementPositive : 0 < preset.EFFECTIVE_BALANCE_INCREMENT.toNat)
    {fcr : FastConfirmationStore} {startRoot : Root} {chain later : List Root}
    (inputs : CallCheckpointInputs x 0 ΔW since margin anchor.finalizedCheckpoint.root u n fcr
      headOfCall startRoot root time)
    (walked : lu.st.state.getAncestorRoots headOfCall.root startRoot =
      .ok (chain ++ root :: later))
    (realized : AcceptedRealizedRecent lu.st.state (chain ++ [root]))
    (realizedHead : AcceptedRealizedHead lu.st.state config headOfCall.root (chain ++ [root]))
    (startCovers : HonestHeadsCover x 0 ΔW startRoot since tu (time + 1))
    -- Near receivers justified by the call's epoch read the source checkpoint.
    --
    -- The reads take the receivers since the deadline of the parent's slot.
    {readsSince : ℕ}
    (readsSinceOk : IsAttestationDeadline fork config genesisTimeMs parent.slot readsSince)
    (reads : NearJustifiedReadsSource x ΔW block.parentRoot parent u readsSince (n + 1) time
      checkpoint (computeEpochAtSlot preset slot))
    (exits : ReceiverWindowExitsNear x ΔW (computeEpochAtSlot preset parent.slot) source first
      since tu time)
    (late : LateDutyMajority x ΔW (computeEpochAtSlot preset parent.slot) lo since tu time)
    -- The drift bound and the duties read the honest set that ends at the time.
    (drift : WindowMarginDriftNear x block.parentRoot parent u (n + 1) (lo - ΔW) since time time
      checkpoint source shift)
    (dutiesUp : ∀ v ∈ UpHonest x (lo - ΔW) time,
      UpAtSlotStarts x v since time → ∀ s committeeIndex, slot ≤ s → s ≤ finish →
      assignment.committee v s = some committeeIndex →
      ∀ deadline, IsAttestationDeadline fork config genesisTimeMs s deadline →
        ∃ i, (x.cfg i).clock v = some deadline ∧ (x.cfg i).nodes v ≠ none ∧
          v ∉ (x.cfg i).crashed)
    -- From Gloas, the anchor's registry must leave room up to the horizon.
    (room : .glamsterdam ≤ fork → AnchorRegistryRoom preset anchorState horizon)
    -- From Gloas, the head-weight bundle must fit.
    (weights : .glamsterdam ≤ fork → config.HeadWeightsFit preset (2 * 10 ^ 17))
    -- From Gloas, each honest justified state must bound weak-head weights by `2 * 10^17` Gwei.
    (supply : .glamsterdam ≤ fork → CheckpointHeadWeightCeiling x (2 * 10 ^ 17) time)
    -- At each rollover the caller is read right after a tick, meeting the receiver condition.
    --
    -- It is up after its justified slots, and restarted long enough before its ticks there.
    (rolloverReads : ∀ l, (x.cfg n).nodes u = some l →
      ∀ (target : Checkpoint) (nextEpoch : Epoch) (first : Slot) (begin : UInt64),
      l.st.state.getCurrentTarget config headOfCall.root = .ok target →
      addChecked target.epoch 1 = .ok nextEpoch →
      computeStartSlotAtEpoch preset nextEpoch = .ok first →
      computeTimeAtSlotMs config genesisTimeMs first = .ok begin → begin.toNat ≤ time →
      ∀ k lk, x.lbl k = .tick u → (x.cfg (k + 1)).nodes u = some lk →
      (x.cfg (k + 1)).clock u = some begin.toNat →
      ReceiverCondition x 0 ΔW u since k begin.toNat ∧
        UpAfterJustifiedSlots x u lk.st.state begin.toNat ∧
        RestartsAfterJustifiedSlots x 0 ΔW u lk.st.state begin.toNat)
    -- The caller is up at a step where its clock reads the start of the epoch after the call's.
    (rolloverUp : ∀ epoch, lu.st.state.getCurrentStoreEpoch config = .ok epoch →
      ∀ (next : Epoch) (first : Slot) (begin : UInt64), addChecked epoch 1 = .ok next →
      computeStartSlotAtEpoch preset next = .ok first →
      computeTimeAtSlotMs config genesisTimeMs first = .ok begin →
      ∃ i, (x.cfg i).clock u = some begin.toNat ∧ (x.cfg i).nodes u ≠ none ∧
        u ∉ (x.cfg i).crashed)
    -- The caller restarted long enough before each of its ticks reading that start.
    (rolloverRestarts : ∀ epoch, lu.st.state.getCurrentStoreEpoch config = .ok epoch →
      ∀ (next : Epoch) (first : Slot) (begin : UInt64), addChecked epoch 1 = .ok next →
      computeStartSlotAtEpoch preset next = .ok first →
      computeTimeAtSlotMs config genesisTimeMs first = .ok begin →
      ∀ m, x.lbl m = .tick u → (x.cfg (m + 1)).clock u = some begin.toNat →
        RestartsBefore x 0 ΔW m u)
    -- The caller came online by `since`, and is up at each slot start after it, up to that start.
    {oc tc : ℕ} (callOnline : ComesOnlineAt x u oc tc) (callStarted : tc ≤ since)
    (callUp : ∀ epoch, lu.st.state.getCurrentStoreEpoch config = .ok epoch →
      ∀ (next : Epoch) (first : Slot) (begin : UInt64), addChecked epoch 1 = .ok next →
      computeStartSlotAtEpoch preset next = .ok first →
      computeTimeAtSlotMs config genesisTimeMs first = .ok begin →
      UpAtSlotStarts x u since begin.toNat)
    -- It is restarted long enough before its ticks at those slot starts.
    (callRestartsAt : ∀ epoch, lu.st.state.getCurrentStoreEpoch config = .ok epoch →
      ∀ (next : Epoch) (first : Slot) (begin : UInt64), addChecked epoch 1 = .ok next →
      computeStartSlotAtEpoch preset next = .ok first →
      computeTimeAtSlotMs config genesisTimeMs first = .ok begin →
      RestartsFromSlots x 0 ΔW u since begin.toNat)
    -- A validator up and honest from the call epoch's first slot is up at its duties there.
    (callDutiesUp : ∀ epoch, lu.st.state.getCurrentStoreEpoch config = .ok epoch →
      ∀ (epochStart : Slot) (epochBegin : UInt64),
      computeStartSlotAtEpoch preset epoch = .ok epochStart →
      computeTimeAtSlotMs config genesisTimeMs epochStart = .ok epochBegin →
      ∀ v ∈ UpHonest x (epochBegin.toNat - ΔW) time, ∀ slot index deadline,
      assignment.committee v slot = some index →
      IsAttestationDeadline fork config genesisTimeMs slot deadline →
      computeEpochAtSlot preset slot = epoch →
      ∃ i, (x.cfg i).clock v = some deadline ∧ (x.cfg i).nodes v ≠ none ∧
        v ∉ (x.cfg i).crashed) :
    RootViableFrom x 0 ΔW root since tu time ∨
      HonestCollision x time ∨ HistoricalDirectSafetyEvidence x pre time ∨
      CrossStoreJustifiedEvidence x pre time ∨ HeldStateFinalityEvidence x pre time := by
  -- The root covers the honest heads from the call to the time.
  rcases honestHeadsCover_of_checked_call_direct pos delivery hclock hacts relays unforgeable noCut
      slots minLookahead maxLookahead ring admitted half votes fits prompt windows anchored sound
      anchorSlot anchorBoundary anchorGenesis callTick callerRestarts callerKnown callerClock
      callerUpToDate callerUpAtCall callerRestartsAtCall newVoters slotOk beginOk timeEq blockOk
      parentOk sourceOk boostOk firstOk lastOk beforeOk headOk maximumOk parentParticipantsOk
      registry aligned increment supportOk discountOk adversaryOk marginLt callerTime sourceReads
      firstTimeOk parentTimeOk sinceParent loFirst loSince loRoom reserve referenceKnown
      referenceClock referenceTime referenceUpToDate referenceSlotOk finishOk bounded roots
      unslashed ceiling scoreFits parameters genesis pre heldEarly enough terminal headDescends
      historicalBelow callerEpochOk historicalEpochOk near epochStartOk epochStartTimeOk loEpoch
      historyCovers callerOnline callerStarted callerUp callerRestartsAt absent parentCovers fit
      anchorEpochOk pinned anchorHeader anchorZero delay anchorTimeOk signLoAnchor signLoSince
      signRoom byzantine included quorumDrift incrementPositive inputs walked realized realizedHead
      startCovers readsSinceOk reads exits late drift dutiesUp room weights supply rolloverReads
      rolloverUp rolloverRestarts callOnline callStarted callUp callRestartsAt callDutiesUp with
    cover | alternatives
  swap
  · exact .inr alternatives
  -- The parent's slot is before the caller's, so `since` is before the call.
  have callerReached := (reachable_direct x (fun _ => Store.Reachable.anchor anchored) n u lu
    callerKnown).1
  have callerHeld : lu.st.state.blocks[root]? = some block := Store.block_ok_iff.mp blockOk
  have parentBelow := callerReached.parentsBelow (UInt64.le_of_eq anchorSlot)
    (absent u n lu tu callerKnown callerClock callerTime) root block parent callerHeld
    (Store.block_ok_iff.mp parentOk)
  have callerForward := (forwardReachable_direct x
    (fun _ => Store.ForwardReachable.anchor anchored) n u lu callerKnown).1
  obtain ⟨callerSlot, callerSlotOk, callerBlocks, -⟩ :=
    callerForward.slots_le_current slots (UInt64.le_of_eq anchorSlot)
  rw [slotOk, Except.ok.injEq] at callerSlotOk
  subst callerSlotOk
  have notFuture := callerBlocks root block callerHeld
  have sinceBefore : since < tu := by
    have below := UInt64.lt_iff_toNat_lt.mp parentBelow
    have atMost := UInt64.le_iff_toNat_le.mp notFuture
    have := slot_start_lt slots parentTimeOk beginOk (by omega)
    omega
  -- The callee's reserve reads the larger set of validators up and honest from the window.
  have calleeReserve : SourceWindowReserve (J := UpHonest x firstTime.toNat time)
      (config := config) lu.st.state headOfCall.root source first finish := by
    intro low high ps lowLe ordered highLe participantsOk
    have base := reserve low high ps lowLe ordered highLe participantsOk
    have narrow : {v ∈ Store.activeMembers source ps | v ∉ UpHonest x firstTime.toNat time} ⊆
        {v ∈ Store.activeMembers source ps |
          v ∉ {v | v ∈ UpHonest x (lo - ΔW) time ∧ UpAtSlotStarts x v since time}} := by
      intro v member
      simp only [Finset.mem_filter, Set.mem_ofPred_eq] at member ⊢
      exact ⟨member.1, fun ⟨honest, _⟩ => member.2 (UpHonest.mono honest (by omega) le_rfl)⟩
    have := stake_mono (w := fun v => balanceAt source v.toNat) narrow
    omega
  rcases viableAt_or_alternative_of_checked_call_direct x unforgeable noCut hclock hacts pos
      delivery relays slots minLookahead maxLookahead ring admitted votes fits prompt windows fit
      anchored sound anchorSlot anchorBoundary callTick callerKnown callerClock callerRestarts
      callerUpAtCall callerRestartsAtCall sinceBefore callerUpToDate slotOk beginOk timeEq
      blockOk parentOk firstOk lastOk maximumOk registry aligned increment supportOk discountOk
      adversaryOk marginLt callerTime firstTimeOk calleeReserve referenceKnown referenceClock
      referenceTime referenceUpToDate referenceSlotOk finishOk bounded roots unslashed parameters
      genesis pre heldEarly enough terminal headDescends historicalBelow callerEpochOk
      historicalEpochOk near absent anchorEpochOk pinned anchorHeader anchorZero delay
      anchorTimeOk signLoAnchor signLoSince signRoom byzantine included quorumDrift anchorGenesis
      incrementPositive headOk inputs walked realized realizedHead startCovers ceiling scoreFits
      room weights supply rolloverReads rolloverUp rolloverRestarts callOnline callStarted callUp
      callRestartsAt callDutiesUp with
    ⟨viable, -⟩ | alternatives
  swap
  · exact .inr alternatives
  -- Each store read right after its tick, in the interval, sees the root as viable.
  refine .inl fun w k l T nodes hd tick known clock low high cond upToDate headOk tree => ?_
  exact (viable T low high (cover.mono le_rfl le_rfl (by omega)) w k l nodes hd tick known clock
    cond upToDate headOk tree).imp_right And.left

end EthLib.Consensus.Models.Network.Direct
