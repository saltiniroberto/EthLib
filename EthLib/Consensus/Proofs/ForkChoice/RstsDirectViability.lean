module

public import EthLib.Consensus.Proofs.ForkChoice.RstsDirectRootViable
public import EthLib.Consensus.Proofs.ForkChoice.RstsDirectHonestHeads
public import EthLib.Consensus.Proofs.ForkChoice.RstsDirectRootSources
public import EthLib.Consensus.Proofs.ForkChoice.RstsDirectCheckpoints
public import EthLib.Consensus.Proofs.ForkChoice.RstsDirectRootDuties
public import EthLib.Consensus.Proofs.ForkChoice.RstsDirectCallSteps
public import EthLib.Consensus.Proofs.ForkChoice.RstsDirectWindows
public import EthLib.Consensus.Proofs.ForkChoice.RstsDirectSigners
public import EthLib.Consensus.Proofs.ForkChoice.RstsDirectHistorical
import all EthLib.Consensus.Proofs.ForkChoice.RstsDirectRootSources
import all EthLib.Consensus.Proofs.ForkChoice.RstsDirectWindows
import all EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.HistoricalCoverage
import all EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.SourceWindowMargin

/-!
# Proofs: the caller's rollover reads and the viability of a confirmed root, on rsts runs

A checked call's caller reads a head at each rollover, and its confirmed root stays viable.

The call is a tick of the caller, read at the state it acts on, and one clock is shared by all.

A receiver is read right after a tick of its own, restarted long enough before it and slot starts.

It is up at a step where its clock reads the call's slot start.
-/

@[expose] public section

namespace EthLib.Consensus.Models.Network.Direct

open Base Uint64 Models Serialization.Ssz

variable {preset : Preset} {fork : Fork}

variable {config : Config} {checks : SignatureChecks} {sources : BlockSources preset fork}
  {anchorState : BeaconState preset fork} {anchorBlock : BeaconBlock preset fork}
  {assignment : Assignment preset} {genesisTimeMs : UInt64} {anchor : Store preset fork}

/-! ## The caller's head at each rollover -/

open Framework.RealStsMulticastMultisetLog in
/-- The caller of a checked call reads its head at each rollover up to `last`.

Otherwise two honest stores collide by `last`, or direct-safety evidence holds.

At each rollover the caller is read right after a tick, where it meets the receiver condition.

It is up after its justified slots, and restarted long enough before its ticks there. -/
theorem callRolloverRead_or_evidence_direct
    {x : Exec (honestNode config checks sources anchorState anchorBlock assignment genesisTimeMs
      anchor)} {Δ ΔW ΔR : ℕ} (pos : 0 < Δ) (delivery : Delivery x 0 Δ ΔW)
    (hclock : ClockAtTime x.toObservedRun) (hacts : ActsWithinSkew 0 x.toObservedRun)
    (relays : RelaysWithin IsBlockOrEnvelope ΔR x) (unforgeable : UnforgeableOnRun x)
    (noCut : NoCrashDuring x.toObservedRun)
    (slots : 0 < config.SLOT_DURATION_MS)
    {last : ℕ} (admitted : BlocksAdmitted x 0 (ΔR + Δ) last)
    (fits : DelayFits fork config genesisTimeMs (ΔR + Δ)) (prompt : Prompt x last)
    (votes : ValidatedDutyVotes x last)
    (anchored : getForkchoiceStore config anchorState anchorBlock = .ok anchor)
    (anchorSlot : anchorBlock.slot = anchorState.slot)
    (anchorBoundary : isStartSlotAtEpoch preset anchorBlock.slot = .ok true)
    {anchorTime : UInt64}
    (anchorTimeOk : computeTimeAtSlotMs config genesisTimeMs anchorBlock.slot = .ok anchorTime)
    {since signLo : ℕ} (signLoAnchor : signLo ≤ anchorTime.toNat) (signLoSince : signLo ≤ since)
    (signRoom : ΔW ≤ signLo)
    (signed : JustifiedHonestlySigned x anchor.justifiedCheckpoint.epoch (signLo - ΔW) since 0
      last)
    (roots : HeldBlockStateRootsNonzero x last) (absent : AnchorParentAbsent x last)
    {horizon : Epoch} (bounded : HonestStoreEpochsBounded x horizon last)
    (parameters : DirectSafety.Parameters preset) {g : ForkedBeaconState preset}
    (genesis : Genesis config checks g) (pre : Run config checks g ⟨fork, anchorState⟩)
    (heldEarly : HeldStatesBeforeUpgrade x last)
    (enough : HeldRunStakeFloor x pre horizon last)
    (terminal : HeldTerminalStakeFloor x horizon last)
    (ceiling : CheckpointStakeCeiling x (2 * 10 ^ 17) last)
    (scoreFits : config.ProposerScoreFits preset (2 * 10 ^ 17))
    (seeds : (2 ^ 64 - 1) / (config.SLOT_DURATION_MS.toNat * preset.SLOTS_PER_EPOCH.toNat) +
      preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat < 2 ^ 64)
    (u : ValidatorIndex) (n : ℕ) (head : Root)
    -- From Gloas the claim needs the anchor's registry room.
    (room : .glamsterdam ≤ fork → AnchorRegistryRoom preset anchorState horizon)
    -- From Gloas the claim also needs the head-weight and committee-window bundles.
    (weights : .glamsterdam ≤ fork → config.HeadWeightsFit preset (2 * 10 ^ 17))
    -- From Gloas the claim also needs the bound on each weight of the weak-head test.
    (supply : .glamsterdam ≤ fork → CheckpointHeadWeightCeiling x (2 * 10 ^ 17) last)
    (fit : .glamsterdam ≤ fork → config.CommitteeWindowsFit preset)
    -- At each rollover the caller is read right after a tick, meeting the receiver condition.
    --
    -- It is up after its justified slots, and restarted long enough before its ticks there.
    (rolloverReads : ∀ l, (x.cfg n).nodes u = some l →
      ∀ (target : Checkpoint) (nextEpoch : Epoch) (first : Slot) (begin : UInt64),
      l.st.state.getCurrentTarget config head = .ok target →
      addChecked target.epoch 1 = .ok nextEpoch →
      computeStartSlotAtEpoch preset nextEpoch = .ok first →
      computeTimeAtSlotMs config genesisTimeMs first = .ok begin → begin.toNat ≤ last →
      ∀ k lk, x.lbl k = .tick u → (x.cfg (k + 1)).nodes u = some lk →
      (x.cfg (k + 1)).clock u = some begin.toNat →
      ReceiverCondition x 0 ΔW u since k begin.toNat ∧
        UpAfterJustifiedSlots x u lk.st.state begin.toNat ∧
        RestartsAfterJustifiedSlots x 0 ΔW u lk.st.state begin.toNat) :
    CallRolloverRead x u n head last ∨ HonestCollision x last ∨
      HistoricalDirectSafetyEvidence x pre last := by
  rcases honestHeadsExist_or_evidence_of_gated_direct pos delivery hclock hacts relays unforgeable
      noCut slots admitted fits prompt votes anchored anchorSlot anchorBoundary anchorTimeOk
      signLoAnchor signLoSince signRoom signed roots absent
      bounded parameters genesis pre heldEarly enough terminal ceiling scoreFits seeds room weights
      supply fit 0 with heads | alternative
  swap
  · exact .inr alternative
  -- At each rollover the caller is up to date right after a tick, so it has a head.
  left
  intro l known target nextEpoch first begin targetOk nextOk firstOk beginOk beginLe k lk tick
    rolloverKnown rolloverClock upToDate
  obtain ⟨condition, up, restartsAfter⟩ := rolloverReads l known target nextEpoch first begin
    targetOk nextOk firstOk beginOk beginLe k lk tick rolloverKnown rolloverClock
  exact heads u k lk begin.toNat tick rolloverKnown rolloverClock condition up restartsAfter
    (Nat.zero_le _) beginLe upToDate

/-! ## The confirmed root in a receiver's filtered tree -/

open Framework.RealStsMulticastMultisetLog in
/-- At a time `T`, a call's confirmed root is in the filtered tree of an up-to-date honest store.

The root strictly descends from the store's justified block, read right after a tick of its own.

The call is a tick of the caller, and counted voters are up at their duties of the call's epoch.

Otherwise two honest stores collide, or held-state or cross-store evidence holds. -/
theorem rootInFilteredTree_of_checked_direct
    (x : Exec (honestNode config checks sources anchorState anchorBlock assignment genesisTimeMs
      anchor))
    (unforgeable : UnforgeableOnRun x) (noCut : NoCrashDuring x.toObservedRun)
    (hclock : ClockAtTime x.toObservedRun) (hacts : ActsWithinSkew 0 x.toObservedRun)
    {Δ ΔW ΔR time T : ℕ} {anchorEpoch horizon : Epoch} {margin : ℕ}
    {g : ForkedBeaconState preset} (pre : Run config checks g ⟨fork, anchorState⟩)
    (pos : 0 < Δ) (delivery : Delivery x 0 Δ ΔW) (relays : RelaysWithin IsBlockOrEnvelope ΔR x)
    (slots : 0 < config.SLOT_DURATION_MS)
    (admitted : BlocksAdmitted x 0 (ΔR + Δ) time)
    (fits : DelayFits fork config genesisTimeMs (ΔR + Δ)) (prompt : Prompt x time)
    (votes : ValidatedDutyVotes x time) (windows : AssignmentWindowAgreement x time)
    (fit : config.CommitteeWindowsFit preset)
    (ring : preset.MIN_SEED_LOOKAHEAD.toNat + 3 < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    (anchorStore : getForkchoiceStore config anchorState anchorBlock = .ok anchor)
    (sound : Invariant anchorState) (anchorSlot : anchorBlock.slot = anchorState.slot)
    (anchorBoundary : isStartSlotAtEpoch preset anchorBlock.slot = .ok true)
    (anchorOk : anchor.justifiedCheckpoint.epoch = anchorEpoch)
    (inHorizon : HonestStoreEpochsBounded x horizon time)
    -- From Gloas, the anchor's registry must leave room for pending deposits.
    --
    -- The room covers the deposits of each epoch from the anchor's to the horizon.
    (room : .glamsterdam ≤ fork → AnchorRegistryRoom preset anchorState horizon)
    (roots : HeldBlockStateRootsNonzero x time) (anchorParent : AnchorParentAbsent x time)
    (pinned : JustifiedPinned x anchorEpoch margin 0 time)
    {anchorTime : UInt64}
    (anchorTimeOk : computeTimeAtSlotMs config genesisTimeMs anchorBlock.slot = .ok anchorTime)
    {since signLo : ℕ} (signLoAnchor : signLo ≤ anchorTime.toNat) (signLoSince : signLo ≤ since)
    (signRoom : ΔW ≤ signLo)
    (signed : JustifiedHonestlySigned x anchorEpoch (signLo - ΔW) since 0
      time)
    (drift : QuorumDriftWithin x horizon time) (unslashed : HonestCountedStatesUnslashed x time)
    (floor : HeldTerminalStakeFloor x horizon time)
    (anchorGenesis : secondsToMilliseconds anchorState.genesisTime = genesisTimeMs)
    (params : DirectSafety.Parameters preset) (genesis : Genesis config checks g)
    (upgrade : HeldStatesBeforeUpgrade x time)
    (enough : HeldRunStakeFloor x pre horizon time)
    (included : TargetIncluded x 0 ΔW since time)
    {u : ValidatorIndex} {n : ℕ} (callTick : x.lbl n = .tick u) {lu : Local _ _ _}
    (callerKnown : (x.cfg n).nodes u = some lu) {tu : ℕ}
    (callerClock : (x.cfg n).clock u = some tu)
    (callerRestarts : RestartsBefore x 0 ΔW n u)
    (upToDate : UpToDate config checks sources tu lu.st.view lu.st.state)
    (atSlot : ∃ slot begin, lu.st.state.getCurrentSlot config = .ok slot ∧
      computeTimeAtSlotMs config genesisTimeMs slot = .ok begin ∧ tu = begin.toNat)
    {fcr : FastConfirmationStore} {head : ForkChoiceNode} {start root : Root}
    {chain later : List Root}
    (headOk : lu.st.state.getHead config = .ok head)
    (rollover : CallRolloverRead x u n head.root time)
    (inputs : CallCheckpointInputs x 0 ΔW since margin anchor.finalizedCheckpoint.root u n fcr head
      start root time)
    (walk : lu.st.state.getAncestorRoots head.root start = .ok (chain ++ root :: later))
    (realized : AcceptedRealizedRecent lu.st.state (chain ++ [root]))
    (realizedHead : AcceptedRealizedHead lu.st.state config head.root (chain ++ [root]))
    (low : tu ≤ T) (high : T ≤ time)
    (startCovers : HonestHeadsCover x 0 ΔW start since tu (time + 1))
    (covers : HonestHeadsCover x 0 ΔW root since tu T) {w : ValidatorIndex} {k : ℕ}
    (receiverTick : x.lbl k = .tick w) (receiverRestarts : RestartsBefore x 0 ΔW k w)
    {lw : Local _ _ _}
    (receiverKnown : (x.cfg (k + 1)).nodes w = some lw) {tw : ℕ}
    (receiverClock : (x.cfg (k + 1)).clock w = some tw) {nodes : List ForkChoiceNode}
    (atTime : tw = T)
    (ready : UpToDate config checks sources tw lw.st.view lw.st.state)
    (tree : lw.st.state.getFilteredNodeTree config = .ok nodes)
    (descends : lw.st.state.isAncestor ⟨root, .pending⟩
      ⟨lw.st.state.justifiedCheckpoint.root, .pending⟩ = .ok true)
    (strict : root ≠ lw.st.state.justifiedCheckpoint.root)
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
    {oc tc : ℕ} (callerOnline : ComesOnlineAt x u oc tc) (callerStarted : tc ≤ since)
    (callerUp : ∀ epoch, lu.st.state.getCurrentStoreEpoch config = .ok epoch →
      ∀ (next : Epoch) (first : Slot) (begin : UInt64), addChecked epoch 1 = .ok next →
      computeStartSlotAtEpoch preset next = .ok first →
      computeTimeAtSlotMs config genesisTimeMs first = .ok begin →
      UpAtSlotStarts x u since begin.toNat)
    -- It is restarted long enough before its ticks at those slot starts.
    (callerRestartsAt : ∀ epoch, lu.st.state.getCurrentStoreEpoch config = .ok epoch →
      ∀ (next : Epoch) (first : Slot) (begin : UInt64), addChecked epoch 1 = .ok next →
      computeStartSlotAtEpoch preset next = .ok first →
      computeTimeAtSlotMs config genesisTimeMs first = .ok begin →
      RestartsFromSlots x 0 ΔW u since begin.toNat)
    -- A validator up and honest from the call epoch's first slot is up at its duties there.
    (dutiesUp : ∀ epoch, lu.st.state.getCurrentStoreEpoch config = .ok epoch →
      ∀ (epochStart : Slot) (epochBegin : UInt64),
      computeStartSlotAtEpoch preset epoch = .ok epochStart →
      computeTimeAtSlotMs config genesisTimeMs epochStart = .ok epochBegin →
      ∀ v ∈ UpHonest x (epochBegin.toNat - ΔW) time, ∀ slot index deadline,
      assignment.committee v slot = some index →
      IsAttestationDeadline fork config genesisTimeMs slot deadline →
      computeEpochAtSlot preset slot = epoch →
      ∃ i, (x.cfg i).clock v = some deadline ∧ (x.cfg i).nodes v ≠ none ∧
        v ∉ (x.cfg i).crashed) :
    (⟨root, .pending⟩ : ForkChoiceNode) ∈ nodes ∨ HonestCollision x time ∨
      HeldStateFinalityEvidence x pre time ∨ CrossStoreJustifiedEvidence x pre time := by
  have positive := fit.positive
  have registries : .glamsterdam ≤ fork → HonestRegistriesWithinLimit x time :=
    fun gloas => honestRegistries_of_room_direct x slots gloas anchorStore
      (UInt64.le_of_eq anchorSlot) sound inHorizon (room gloas)
  rcases blocksAgree_or_collision_direct x time with agree | collision
  swap
  · exact .inr (.inl collision)
  rcases selectedCheckpointsAgree_or_evidence_direct x anchorStore anchorSlot roots anchorParent
      params genesis pre upgrade enough floor with selected | crossEvidence
  swap
  · exact .inr (.inr (.inr crossEvidence))
  rcases heldFinality_or_evidence_direct x pre anchorStore sound anchorSlot anchorBoundary slots
      inHorizon roots anchorParent params genesis upgrade enough floor with heldReads | evidence
  · exact .inl (root_mem_filtered_of_reads_direct x unforgeable noCut hclock hacts pos delivery
      relays slots positive registries admitted fits prompt votes windows fit params ring
      anchorStore sound anchorSlot anchorBoundary anchorOk inHorizon roots anchorParent agree
      selected pinned anchorTimeOk signLoAnchor signLoSince signRoom signed drift unslashed
      anchorGenesis included
      heldReads callTick callerKnown
      callerClock callerRestarts upToDate atSlot headOk rollover inputs walk realized realizedHead
      low high
      startCovers covers receiverTick receiverRestarts receiverKnown receiverClock atTime ready
      tree descends strict rolloverUp rolloverRestarts callerOnline callerStarted callerUp
      callerRestartsAt dutiesUp)
  · exact .inr (.inr (.inl evidence))

open Framework.RealStsMulticastMultisetLog in
/-- At a time `T`, a call's confirmed root is in the filtered tree of an up-to-date honest store.

The root strictly descends from the store's justified block, read right after a tick of its own.

Otherwise two honest stores collide, or historical, held-state or cross-store evidence holds.

The caller's head read at each rollover is derived, the caller read there after a tick. -/
theorem rootInFilteredTree_of_checked_or_evidence_direct
    (x : Exec (honestNode config checks sources anchorState anchorBlock assignment genesisTimeMs
      anchor))
    (unforgeable : UnforgeableOnRun x) (noCut : NoCrashDuring x.toObservedRun)
    (hclock : ClockAtTime x.toObservedRun) (hacts : ActsWithinSkew 0 x.toObservedRun)
    {Δ ΔW ΔR time T : ℕ} {anchorEpoch horizon : Epoch} {margin : ℕ}
    {g : ForkedBeaconState preset} (pre : Run config checks g ⟨fork, anchorState⟩)
    (pos : 0 < Δ) (delivery : Delivery x 0 Δ ΔW) (relays : RelaysWithin IsBlockOrEnvelope ΔR x)
    (slots : 0 < config.SLOT_DURATION_MS)
    (admitted : BlocksAdmitted x 0 (ΔR + Δ) time)
    (fits : DelayFits fork config genesisTimeMs (ΔR + Δ)) (prompt : Prompt x time)
    (votes : ValidatedDutyVotes x time) (windows : AssignmentWindowAgreement x time)
    (fit : config.CommitteeWindowsFit preset)
    (ring : preset.MIN_SEED_LOOKAHEAD.toNat + 3 < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    (anchorStore : getForkchoiceStore config anchorState anchorBlock = .ok anchor)
    (anchorSlot : anchorBlock.slot = anchorState.slot)
    (anchorBoundary : isStartSlotAtEpoch preset anchorBlock.slot = .ok true)
    (anchorOk : anchor.justifiedCheckpoint.epoch = anchorEpoch)
    (inHorizon : HonestStoreEpochsBounded x horizon time)
    -- From Gloas, the anchor's registry must leave room for pending deposits.
    --
    -- The room covers the deposits of each epoch from the anchor's to the horizon.
    (room : .glamsterdam ≤ fork → AnchorRegistryRoom preset anchorState horizon)
    (roots : HeldBlockStateRootsNonzero x time) (anchorParent : AnchorParentAbsent x time)
    (pinned : JustifiedPinned x anchorEpoch margin 0 time)
    {anchorTime : UInt64}
    (anchorTimeOk : computeTimeAtSlotMs config genesisTimeMs anchorBlock.slot = .ok anchorTime)
    {since signLo : ℕ} (signLoAnchor : signLo ≤ anchorTime.toNat) (signLoSince : signLo ≤ since)
    (signRoom : ΔW ≤ signLo)
    (signed : JustifiedHonestlySigned x anchorEpoch (signLo - ΔW) since 0
      time)
    (drift : QuorumDriftWithin x horizon time) (unslashed : HonestCountedStatesUnslashed x time)
    (floor : HeldTerminalStakeFloor x horizon time)
    (anchorGenesis : secondsToMilliseconds anchorState.genesisTime = genesisTimeMs)
    (params : DirectSafety.Parameters preset) (genesis : Genesis config checks g)
    (upgrade : HeldStatesBeforeUpgrade x time)
    (enough : HeldRunStakeFloor x pre horizon time)
    (included : TargetIncluded x 0 ΔW since time)
    -- The caller's head read rests on the proposer-score bound.
    --
    -- Before Gloas it also rests on the active-stake ceiling.
    (ceiling : CheckpointStakeCeiling x (2 * 10 ^ 17) time)
    (scoreFits : config.ProposerScoreFits preset (2 * 10 ^ 17))
    -- From Gloas it also rests on the head-weight bundle and on each weak-head weight.
    (weights : .glamsterdam ≤ fork → config.HeadWeightsFit preset (2 * 10 ^ 17))
    (supply : .glamsterdam ≤ fork → CheckpointHeadWeightCeiling x (2 * 10 ^ 17) time)
    {u : ValidatorIndex} {n : ℕ} (callTick : x.lbl n = .tick u) {lu : Local _ _ _}
    (callerKnown : (x.cfg n).nodes u = some lu) {tu : ℕ}
    (callerClock : (x.cfg n).clock u = some tu)
    (callerRestarts : RestartsBefore x 0 ΔW n u)
    (upToDate : UpToDate config checks sources tu lu.st.view lu.st.state)
    (atSlot : ∃ slot begin, lu.st.state.getCurrentSlot config = .ok slot ∧
      computeTimeAtSlotMs config genesisTimeMs slot = .ok begin ∧ tu = begin.toNat)
    {fcr : FastConfirmationStore} {head : ForkChoiceNode} {start root : Root}
    {chain later : List Root}
    (headOk : lu.st.state.getHead config = .ok head)
    (inputs : CallCheckpointInputs x 0 ΔW since margin anchor.finalizedCheckpoint.root u n fcr head
      start root time)
    (walk : lu.st.state.getAncestorRoots head.root start = .ok (chain ++ root :: later))
    (realized : AcceptedRealizedRecent lu.st.state (chain ++ [root]))
    (realizedHead : AcceptedRealizedHead lu.st.state config head.root (chain ++ [root]))
    (low : tu ≤ T) (high : T ≤ time)
    (startCovers : HonestHeadsCover x 0 ΔW start since tu (time + 1))
    (covers : HonestHeadsCover x 0 ΔW root since tu T) {w : ValidatorIndex} {k : ℕ}
    (receiverTick : x.lbl k = .tick w) (receiverRestarts : RestartsBefore x 0 ΔW k w)
    {lw : Local _ _ _}
    (receiverKnown : (x.cfg (k + 1)).nodes w = some lw) {tw : ℕ}
    (receiverClock : (x.cfg (k + 1)).clock w = some tw) {nodes : List ForkChoiceNode}
    (atTime : tw = T)
    (ready : UpToDate config checks sources tw lw.st.view lw.st.state)
    (tree : lw.st.state.getFilteredNodeTree config = .ok nodes)
    (descends : lw.st.state.isAncestor ⟨root, .pending⟩
      ⟨lw.st.state.justifiedCheckpoint.root, .pending⟩ = .ok true)
    (strict : root ≠ lw.st.state.justifiedCheckpoint.root)
    -- At each rollover the caller is read right after a tick, meeting the receiver condition.
    --
    -- It is up after its justified slots, and restarted long enough before its ticks there.
    (rolloverReads : ∀ l, (x.cfg n).nodes u = some l →
      ∀ (target : Checkpoint) (nextEpoch : Epoch) (first : Slot) (begin : UInt64),
      l.st.state.getCurrentTarget config head.root = .ok target →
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
    {oc tc : ℕ} (callerOnline : ComesOnlineAt x u oc tc) (callerStarted : tc ≤ since)
    (callerUp : ∀ epoch, lu.st.state.getCurrentStoreEpoch config = .ok epoch →
      ∀ (next : Epoch) (first : Slot) (begin : UInt64), addChecked epoch 1 = .ok next →
      computeStartSlotAtEpoch preset next = .ok first →
      computeTimeAtSlotMs config genesisTimeMs first = .ok begin →
      UpAtSlotStarts x u since begin.toNat)
    -- It is restarted long enough before its ticks at those slot starts.
    (callerRestartsAt : ∀ epoch, lu.st.state.getCurrentStoreEpoch config = .ok epoch →
      ∀ (next : Epoch) (first : Slot) (begin : UInt64), addChecked epoch 1 = .ok next →
      computeStartSlotAtEpoch preset next = .ok first →
      computeTimeAtSlotMs config genesisTimeMs first = .ok begin →
      RestartsFromSlots x 0 ΔW u since begin.toNat)
    -- A validator up and honest from the call epoch's first slot is up at its duties there.
    (dutiesUp : ∀ epoch, lu.st.state.getCurrentStoreEpoch config = .ok epoch →
      ∀ (epochStart : Slot) (epochBegin : UInt64),
      computeStartSlotAtEpoch preset epoch = .ok epochStart →
      computeTimeAtSlotMs config genesisTimeMs epochStart = .ok epochBegin →
      ∀ v ∈ UpHonest x (epochBegin.toNat - ΔW) time, ∀ slot index deadline,
      assignment.committee v slot = some index →
      IsAttestationDeadline fork config genesisTimeMs slot deadline →
      computeEpochAtSlot preset slot = epoch →
      ∃ i, (x.cfg i).clock v = some deadline ∧ (x.cfg i).nodes v ≠ none ∧
        v ∉ (x.cfg i).crashed) :
    (⟨root, .pending⟩ : ForkChoiceNode) ∈ nodes ∨ HonestCollision x time ∨
      HistoricalDirectSafetyEvidence x pre time ∨ HeldStateFinalityEvidence x pre time ∨
        CrossStoreJustifiedEvidence x pre time := by
  have sound := (DirectSafety.run_justified_separated pre genesis).1
  rcases callRolloverRead_or_evidence_direct pos delivery hclock hacts relays unforgeable noCut
      slots admitted fits prompt votes anchorStore anchorSlot anchorBoundary anchorTimeOk
      signLoAnchor signLoSince signRoom (anchorOk ▸ signed)
      roots anchorParent inHorizon params genesis pre upgrade enough floor ceiling scoreFits
      fit.seeds u n head.root room weights supply (fun _ => fit) rolloverReads with
    rollover | collision | historical
  · rcases rootInFilteredTree_of_checked_direct x unforgeable noCut hclock hacts pre pos delivery
        relays slots admitted fits prompt votes windows fit ring anchorStore sound anchorSlot
        anchorBoundary anchorOk inHorizon room roots anchorParent pinned anchorTimeOk signLoAnchor
        signLoSince signRoom
        signed drift unslashed
        floor anchorGenesis params genesis upgrade enough included callTick callerKnown
        callerClock callerRestarts upToDate atSlot headOk rollover inputs walk realized
        realizedHead low high
        startCovers covers receiverTick receiverRestarts receiverKnown receiverClock atTime ready
        tree descends strict rolloverUp rolloverRestarts callerOnline callerStarted callerUp
      callerRestartsAt dutiesUp with
      member | collision | held | cross
    · exact .inl member
    · exact .inr (.inl collision)
    · exact .inr (.inr (.inr (.inl held)))
    · exact .inr (.inr (.inr (.inr cross)))
  · exact .inr (.inl collision)
  · exact .inr (.inr (.inl historical))

/-! ## The honest signers of an accepted current-target test -/

open Framework.RealStsMulticastMultisetLog in
/-- An accepted current-target test has active honest signers with `2 * total + margin ≤ 3 * stake`.

Each votes for the target before the next epoch, its voters up and honest over the count's window.

Otherwise two honest stores collide, or historical direct-safety evidence holds.

The call is a tick of the caller, and the caller is read after a tick at each rollover. -/
theorem honestTargetVotes_signed_of_checked_or_evidence_direct
    (x : Exec (honestNode config checks sources anchorState anchorBlock assignment genesisTimeMs
      anchor))
    (unforgeable : UnforgeableOnRun x) (noCut : NoCrashDuring x.toObservedRun)
    (hclock : ClockAtTime x.toObservedRun) (hacts : ActsWithinSkew 0 x.toObservedRun)
    {Δ ΔW ΔR since time margin : ℕ} (pos : 0 < Δ) (delivery : Delivery x 0 Δ ΔW)
    (relays : RelaysWithin IsBlockOrEnvelope ΔR x) (slots : 0 < config.SLOT_DURATION_MS)
    (fits : DelayFits fork config genesisTimeMs (ΔR + Δ))
    (prompt : Prompt x time) (votes : ValidatedDutyVotes x time)
    (windows : AssignmentWindowAgreement x time) (fit : config.CommitteeWindowsFit preset)
    (nonzero : HeldBlockStateRootsNonzero x time)
    (anchored : getForkchoiceStore config anchorState anchorBlock = .ok anchor)
    (anchorSlot : anchorBlock.slot = anchorState.slot)
    (anchorAtBoundary : isStartSlotAtEpoch preset anchorBlock.slot = .ok true)
    {u : ValidatorIndex} {n : ℕ} (callTick : x.lbl n = .tick u) {lu : Local _ _ _}
    (callerKnown : (x.cfg n).nodes u = some lu) {tu : ℕ}
    (callerClock : (x.cfg n).clock u = some tu)
    (upToDate : UpToDate config checks sources tu lu.st.view lu.st.state)
    (atSlotStart : ∃ slot begin, lu.st.state.getCurrentSlot config = .ok slot ∧
      computeTimeAtSlotMs config genesisTimeMs slot = .ok begin ∧ tu = begin.toNat)
    {head : ForkChoiceNode} {target : Checkpoint} {origin : Root} {first : Slot}
    {nextEpoch : Epoch} {begin : UInt64}
    (headOk : lu.st.state.getHead config = .ok head)
    (justified : lu.st.state.willCurrentTargetBeJustified config head.root = .ok true)
    {windowFirst windowLast : ℕ}
    (count : HonestTargetVotes x since (windowFirst - ΔW) windowLast margin u n head.root)
    (ordered : windowFirst ≤ windowLast) (order : windowFirst ≤ tu) (windowRoom : ΔW ≤ windowFirst)
    (loSince : windowFirst ≤ since)
    (targetOk : lu.st.state.getCurrentTarget config head.root = .ok target)
    (originEpochOk : lu.st.state.getBlockEpoch origin = .ok target.epoch)
    (descends : lu.st.state.isAncestor ⟨head.root, .pending⟩ ⟨origin, .pending⟩ = .ok true)
    (nextOk : addChecked target.epoch 1 = .ok nextEpoch)
    (firstOk : computeStartSlotAtEpoch preset nextEpoch = .ok first)
    (beginOk : computeTimeAtSlotMs config genesisTimeMs first = .ok begin)
    (beginLe : begin.toNat ≤ time) (horizonLe : begin.toNat ≤ windowLast)
    (covers : HonestHeadsCover x 0 ΔW origin since tu (begin.toNat + 1))
    -- The caller is up at a step where its clock reads the next epoch's start.
    (rolloverUp : ∃ i, (x.cfg i).clock u = some begin.toNat ∧ (x.cfg i).nodes u ≠ none ∧
      u ∉ (x.cfg i).crashed)
    (rolloverRestarts : ∀ m, x.lbl m = .tick u → (x.cfg (m + 1)).clock u = some begin.toNat →
      RestartsBefore x 0 ΔW m u)
    -- The caller came online by `since`, and is up at each slot start after it, up to the rollover.
    {o₁ t₁ : ℕ} (callerOnline : ComesOnlineAt x u o₁ t₁) (callerStarted : t₁ ≤ since)
    (callerUp : UpAtSlotStarts x u since begin.toNat)
    -- It is restarted long enough before its ticks at those slot starts.
    (callerRestartsAt : RestartsFromSlots x 0 ΔW u since begin.toNat)
    -- Counted voters are up at their duties of the target's epoch.
    (dutiesUp : ∀ v ∈ UpHonest x (windowFirst - ΔW) windowLast, ∀ slot index deadline,
      assignment.committee v slot = some index →
      IsAttestationDeadline fork config genesisTimeMs slot deadline →
      computeEpochAtSlot preset slot = target.epoch →
      ∃ i, (x.cfg i).clock v = some deadline ∧ (x.cfg i).nodes v ≠ none ∧
        v ∉ (x.cfg i).crashed)
    -- The caller's head read at the next epoch's start rests on these, up to two alternatives.
    (admitted : BlocksAdmitted x 0 (ΔR + Δ) time)
    {anchorTime : UInt64}
    (anchorTimeOk : computeTimeAtSlotMs config genesisTimeMs anchorBlock.slot = .ok anchorTime)
    {signLo : ℕ} (signLoAnchor : signLo ≤ anchorTime.toNat) (signLoSince : signLo ≤ since)
    (signRoom : ΔW ≤ signLo)
    (signed : JustifiedHonestlySigned x anchor.justifiedCheckpoint.epoch (signLo - ΔW) since 0
      time)
    (absent : AnchorParentAbsent x time) {horizon : Epoch}
    (bounded : HonestStoreEpochsBounded x horizon time)
    (parameters : DirectSafety.Parameters preset) {g : ForkedBeaconState preset}
    (genesis : Genesis config checks g) (pre : Run config checks g ⟨fork, anchorState⟩)
    (heldEarly : HeldStatesBeforeUpgrade x time)
    (enough : HeldRunStakeFloor x pre horizon time)
    (terminal : HeldTerminalStakeFloor x horizon time)
    (ceiling : CheckpointStakeCeiling x (2 * 10 ^ 17) time)
    (scoreFits : config.ProposerScoreFits preset (2 * 10 ^ 17))
    -- From Gloas the anchor's registry room also bounds the registries of held block states.
    (room : .glamsterdam ≤ fork → AnchorRegistryRoom preset anchorState horizon)
    (weights : .glamsterdam ≤ fork → config.HeadWeightsFit preset (2 * 10 ^ 17))
    (supply : .glamsterdam ≤ fork → CheckpointHeadWeightCeiling x (2 * 10 ^ 17) time)
    -- At each rollover the caller is read right after a tick, meeting the receiver condition.
    --
    -- It is up after its justified slots, and restarted long enough before its ticks there.
    (rolloverReads : ∀ l, (x.cfg n).nodes u = some l →
      ∀ (target : Checkpoint) (nextEpoch : Epoch) (first : Slot) (begin : UInt64),
      l.st.state.getCurrentTarget config head.root = .ok target →
      addChecked target.epoch 1 = .ok nextEpoch →
      computeStartSlotAtEpoch preset nextEpoch = .ok first →
      computeTimeAtSlotMs config genesisTimeMs first = .ok begin → begin.toNat ≤ time →
      ∀ k lk, x.lbl k = .tick u → (x.cfg (k + 1)).nodes u = some lk →
      (x.cfg (k + 1)).clock u = some begin.toNat →
      ReceiverCondition x 0 ΔW u since k begin.toNat ∧
        UpAfterJustifiedSlots x u lk.st.state begin.toNat ∧
        RestartsAfterJustifiedSlots x 0 ΔW u lk.st.state begin.toNat) :
    (∃ (state : BeaconState preset fork) (total : Gwei) (voters : Finset ValidatorIndex),
      lu.st.state.getPulledUpHeadState config head.root = .ok state ∧
      getTotalActiveBalance state = .ok total ∧
      2 * total.toNat + margin ≤ 3 * stake (fun v => balanceAt state v.toNat) voters ∧
      ∀ v ∈ voters, v ∈ UpHonest x (windowFirst - ΔW) windowLast ∧ v ∈ activeVoters state ∧
        SignsTarget x v target ((begin.toNat - 1 : ℕ) : ℝ)) ∨
      HonestCollision x time ∨ HistoricalDirectSafetyEvidence x pre time := by
  have sound := (DirectSafety.run_justified_separated pre genesis).1
  have retained := parameters.lookahead
  have registries : .glamsterdam ≤ fork → ∀ w k l t, (x.cfg k).nodes w = some l →
      (x.cfg k).clock w = some t → t ≤ time → HeldRegistriesWithinLimit l.st.state :=
    fun h w k l t known clock le =>
      (honestRegistries_of_room_direct x slots h anchored (UInt64.le_of_eq anchorSlot) sound
        bounded (room h) w k l t known clock le).1
  rcases callRolloverRead_or_evidence_direct pos delivery hclock hacts relays unforgeable noCut
      slots admitted fits prompt votes anchored anchorSlot anchorAtBoundary anchorTimeOk
      signLoAnchor signLoSince signRoom
      signed nonzero absent
      bounded parameters genesis pre heldEarly enough terminal ceiling scoreFits fit.seeds u n
      head.root room weights supply (fun _ => fit) rolloverReads with
    read | collision | historical
  · exact (honestTargetVotes_signed_of_checked_direct x hclock hacts slots retained registries fits
      prompt votes windows fit nonzero anchored anchorSlot anchorAtBoundary callTick callerKnown
      callerClock upToDate atSlotStart headOk justified count ordered order windowRoom loSince
      targetOk originEpochOk
      descends nextOk firstOk beginOk beginLe horizonLe covers rolloverUp rolloverRestarts
      callerOnline callerStarted callerUp callerRestartsAt
      (read lu callerKnown target nextEpoch first begin targetOk nextOk firstOk beginOk beginLe)
      dutiesUp).imp_right .inl
  · exact .inr (.inl collision)
  · exact .inr (.inr historical)

/-! ## The viability of a confirmed root at one time -/

open Classical Framework.RealStsMulticastMultisetLog in
/-- At a time `T`, a call's confirmed root is viable, given its coverage before `T`.

A store with the root in its filtered tree is justified at most at the call's epoch.

The call is a tick of the caller, and each store is read right after a tick of its own.

Otherwise two honest stores collide, or held-state or cross-store evidence holds. -/
theorem rootViableAt_of_checked_direct
    (x : Exec (honestNode config checks sources anchorState anchorBlock assignment genesisTimeMs
      anchor))
    (unforgeable : UnforgeableOnRun x) (noCut : NoCrashDuring x.toObservedRun)
    (hclock : ClockAtTime x.toObservedRun) (hacts : ActsWithinSkew 0 x.toObservedRun)
    {Δ ΔW ΔR time : ℕ} {anchorEpoch horizon : Epoch} {margin : ℕ}
    {g : ForkedBeaconState preset} (pre : Run config checks g ⟨fork, anchorState⟩)
    (pos : 0 < Δ) (delivery : Delivery x 0 Δ ΔW) (relays : RelaysWithin IsBlockOrEnvelope ΔR x)
    (slots : 0 < config.SLOT_DURATION_MS)
    (admitted : BlocksAdmitted x 0 (ΔR + Δ) time)
    (fits : DelayFits fork config genesisTimeMs (ΔR + Δ)) (prompt : Prompt x time)
    (votes : ValidatedDutyVotes x time) (windows : AssignmentWindowAgreement x time)
    (fit : config.CommitteeWindowsFit preset)
    (ring : preset.MIN_SEED_LOOKAHEAD.toNat + 3 < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    (incrementPositive : 0 < preset.EFFECTIVE_BALANCE_INCREMENT.toNat)
    (anchored : getForkchoiceStore config anchorState anchorBlock = .ok anchor)
    (sound : Invariant anchorState) (anchorSlot : anchorBlock.slot = anchorState.slot)
    (anchorBoundary : isStartSlotAtEpoch preset anchorBlock.slot = .ok true)
    (anchorEpochOk : anchor.justifiedCheckpoint.epoch = anchorEpoch)
    (bounded : HonestStoreEpochsBounded x horizon time)
    (roots : HeldBlockStateRootsNonzero x time) (absent : AnchorParentAbsent x time)
    (pinned : JustifiedPinned x anchorEpoch margin 0 time)
    {anchorTime : UInt64}
    (anchorTimeOk : computeTimeAtSlotMs config genesisTimeMs anchorBlock.slot = .ok anchorTime)
    {since signLo : ℕ} (signLoAnchor : signLo ≤ anchorTime.toNat) (signLoSince : signLo ≤ since)
    (signRoom : ΔW ≤ signLo)
    (signedAll : JustifiedHonestlySigned x anchorEpoch (signLo - ΔW) since 0
      time)
    (quorumDrift : QuorumDriftWithin x horizon time)
    (unslashed : HonestCountedStatesUnslashed x time)
    (terminal : HeldTerminalStakeFloor x horizon time)
    (anchorGenesis : secondsToMilliseconds anchorState.genesisTime = genesisTimeMs)
    (parameters : DirectSafety.Parameters preset) (genesis : Genesis config checks g)
    (heldEarly : HeldStatesBeforeUpgrade x time)
    (enough : HeldRunStakeFloor x pre horizon time)
    (included : TargetIncluded x 0 ΔW since time)
    {u : ValidatorIndex} {n : ℕ} (callTick : x.lbl n = .tick u) {lu : Local _ _ _}
    (callerKnown : (x.cfg n).nodes u = some lu) {tu : ℕ}
    (callerClock : (x.cfg n).clock u = some tu)
    (callerRestarts : RestartsBefore x 0 ΔW n u)
    -- The caller is up at each slot start after `since`, up to the call.
    (callerUpAtCall : UpAtSlotStarts x u since tu)
    -- It is restarted long enough before its ticks at those slot starts.
    (callerRestartsAtCall : RestartsFromSlots x 0 ΔW u since tu)
    (callerUpToDate : UpToDate config checks sources tu lu.st.view lu.st.state)
    {slot : Slot} {begin : UInt64}
    (slotOk : lu.st.state.getCurrentSlot config = .ok slot)
    (beginOk : computeTimeAtSlotMs config genesisTimeMs slot = .ok begin)
    (timeEq : tu = begin.toNat)
    {fcr : FastConfirmationStore} {head : ForkChoiceNode} {startRoot root : Root}
    {chain later : List Root} (headOk : lu.st.state.getHead config = .ok head)
    (rollover : CallRolloverRead x u n head.root time)
    (inputs : CallCheckpointInputs x 0 ΔW since margin anchor.finalizedCheckpoint.root u n fcr head
      startRoot root time)
    (walked : lu.st.state.getAncestorRoots head.root startRoot = .ok (chain ++ root :: later))
    (realized : AcceptedRealizedRecent lu.st.state (chain ++ [root]))
    (realizedHead : AcceptedRealizedHead lu.st.state config head.root (chain ++ [root]))
    (startCovers : HonestHeadsCover x 0 ΔW startRoot since tu (time + 1))
    (holds : HonestHoldsFrom x 0 ΔW root since tu time)
    (T : ℕ) (low : tu ≤ T) (high : T ≤ time)
    (covers : HonestHeadsCover x 0 ΔW root since tu T)
    (room : .glamsterdam ≤ fork → AnchorRegistryRoom preset anchorState horizon)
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
    {oc tc : ℕ} (callerOnline : ComesOnlineAt x u oc tc) (callerStarted : tc ≤ since)
    (callerUp : ∀ epoch, lu.st.state.getCurrentStoreEpoch config = .ok epoch →
      ∀ (next : Epoch) (first : Slot) (begin : UInt64), addChecked epoch 1 = .ok next →
      computeStartSlotAtEpoch preset next = .ok first →
      computeTimeAtSlotMs config genesisTimeMs first = .ok begin →
      UpAtSlotStarts x u since begin.toNat)
    -- It is restarted long enough before its ticks at those slot starts.
    (callerRestartsAt : ∀ epoch, lu.st.state.getCurrentStoreEpoch config = .ok epoch →
      ∀ (next : Epoch) (first : Slot) (begin : UInt64), addChecked epoch 1 = .ok next →
      computeStartSlotAtEpoch preset next = .ok first →
      computeTimeAtSlotMs config genesisTimeMs first = .ok begin →
      RestartsFromSlots x 0 ΔW u since begin.toNat)
    -- A validator up and honest from the call epoch's first slot is up at its duties there.
    (dutiesUp : ∀ epoch, lu.st.state.getCurrentStoreEpoch config = .ok epoch →
      ∀ (epochStart : Slot) (epochBegin : UInt64),
      computeStartSlotAtEpoch preset epoch = .ok epochStart →
      computeTimeAtSlotMs config genesisTimeMs epochStart = .ok epochBegin →
      ∀ v ∈ UpHonest x (epochBegin.toNat - ΔW) time, ∀ slot index deadline,
      assignment.committee v slot = some index →
      IsAttestationDeadline fork config genesisTimeMs slot deadline →
      computeEpochAtSlot preset slot = epoch →
      ∃ i, (x.cfg i).clock v = some deadline ∧ (x.cfg i).nodes v ≠ none ∧
        v ∉ (x.cfg i).crashed) :
    RootViableAt x 0 ΔW root since T (computeEpochAtSlot preset slot) ∨
      HonestCollision x time ∨ HeldStateFinalityEvidence x pre time ∨
        CrossStoreJustifiedEvidence x pre time := by
  by_cases collide : HonestCollision x time
  · exact .inr (.inl collide)
  by_cases evidence : HeldStateFinalityEvidence x pre time
  · exact .inr (.inr (.inl evidence))
  by_cases cross : CrossStoreJustifiedEvidence x pre time
  · exact .inr (.inr (.inr cross))
  left
  intro w k l nodes hd tick known clock condition upToDate hdOk tree
  obtain ⟨ow, tw₀, receiverOnline, receiverStarted⟩ := condition.2.2.1
  have callerEpochOk : lu.st.state.getCurrentStoreEpoch config =
      .ok (computeEpochAtSlot preset slot) := by
    simp [Store.getCurrentStoreEpoch, slotOk, bind, Except.bind, pure, Except.pure]
  by_cases early : l.st.state.justifiedCheckpoint.epoch ≤ computeEpochAtSlot preset slot
  · -- An early checkpoint is comparable with the root, and a strict descent keeps the root.
    have atSlot : ∃ slot begin, lu.st.state.getCurrentSlot config = .ok slot ∧
        computeTimeAtSlotMs config genesisTimeMs slot = .ok begin ∧ tu = begin.toNat :=
      ⟨slot, begin, slotOk, beginOk, timeEq⟩
    have route := (justified_comparable_of_checked_direct x unforgeable noCut hclock hacts
      anchored sound anchorSlot anchorBoundary slots fits windows parameters incrementPositive
      anchorEpochOk bounded roots absent genesis pre heldEarly enough terminal pinned anchorTimeOk
      signLoAnchor signLoSince signRoom signedAll
      callTick callerKnown callerClock callerRestarts callerOnline callerStarted callerUpAtCall
      callerRestartsAtCall callerUpToDate atSlot headOk callerEpochOk
      inputs low high
      startCovers covers holds tick condition.1 known clock condition.2.1 receiverOnline
      receiverStarted condition.2.2.2 rfl upToDate hdOk early).resolve_right (not_or.mpr ⟨collide,
      cross⟩)
    refine (route_of_split route fun above different => ?_).imp_right fun inTree => ⟨inTree, early⟩
    exact (rootInFilteredTree_of_checked_direct x unforgeable noCut hclock hacts pre pos delivery
        relays slots admitted fits prompt votes windows fit ring anchored sound anchorSlot
        anchorBoundary anchorEpochOk bounded room roots absent pinned anchorTimeOk signLoAnchor
        signLoSince signRoom
        signedAll quorumDrift
        unslashed terminal anchorGenesis parameters genesis heldEarly enough included callTick
        callerKnown callerClock callerRestarts callerUpToDate atSlot headOk rollover inputs walked
        realized
        realizedHead low high startCovers covers tick condition.1 known clock rfl upToDate tree
        above
        different rolloverUp rolloverRestarts callerOnline callerStarted callerUp
      callerRestartsAt dutiesUp).resolve_right
        (not_or.mpr ⟨collide, not_or.mpr ⟨evidence, cross⟩⟩)
  · -- A late checkpoint has an honest signer, which puts it above the root.
    have late : computeEpochAtSlot preset slot < l.st.state.justifiedCheckpoint.epoch :=
      UInt64.lt_iff_toNat_lt.mpr
        (Nat.lt_of_not_le fun h => early (UInt64.le_iff_toNat_le.mpr h))
    obtain ⟨current, currentOk, -, -⟩ := (forwardReachable_direct x
      (fun _ => Store.ForwardReachable.anchor anchored) (k + 1) w l known).1.slots_le_current
      slots (UInt64.le_of_eq anchorSlot)
    obtain ⟨anchorRoot, -, -, -, anchorJustified, -⟩ := getForkchoiceStore_anchor anchored
    have anchorLt : anchorEpoch < l.st.state.justifiedCheckpoint.epoch := by
      have callEpochs := ((inputs lu tu callerKnown callerClock).2.2.2.2.2 _ callerEpochOk).2
      rw [← anchorEpochOk, anchorJustified]
      exact UInt64.lt_trans callEpochs late
    -- The signer's wire step is at most the store's step right after its tick.
    have signer := signedAll w k l T current tick known clock (Nat.zero_le _) high upToDate
      currentOk anchorLt
    obtain ⟨block, callerHeld⟩ : ∃ b, lu.st.state.blocks[root]? = some b :=
      Store.held_of_isAncestor (inputs lu tu callerKnown callerClock).2.1
    obtain ⟨callerCurrent, callerCurrentOk, callerBlocks, -⟩ := (forwardReachable_direct x
      (fun _ => Store.ForwardReachable.anchor anchored) n u lu callerKnown).1.slots_le_current
      slots (UInt64.le_of_eq anchorSlot)
    rw [slotOk, Except.ok.injEq] at callerCurrentOk
    subst callerCurrentOk
    exact .inl ((justified_descends_of_signer_direct x unforgeable hclock hacts anchored anchorSlot
      anchorBoundary fit.positive fits roots callerKnown callerClock callerHeld (low.trans high)
      beginOk timeEq (callerBlocks root block callerHeld) rfl covers high known clock rfl upToDate
      hdOk currentOk late anchorTimeOk signLoAnchor signLoSince signRoom signer).resolve_right
      collide)

open Framework.RealStsMulticastMultisetLog in
/-- At a time `T`, a call's confirmed root is viable, given its coverage before `T`.

A store with the root in its filtered tree is justified at most at the call's epoch.

The caller's head read at each rollover is derived, the caller read there after a tick.

Otherwise two honest stores collide, or historical, held-state or cross-store evidence holds. -/
theorem rootViableAt_of_checked_or_evidence_direct
    (x : Exec (honestNode config checks sources anchorState anchorBlock assignment genesisTimeMs
      anchor))
    (unforgeable : UnforgeableOnRun x) (noCut : NoCrashDuring x.toObservedRun)
    (hclock : ClockAtTime x.toObservedRun) (hacts : ActsWithinSkew 0 x.toObservedRun)
    {Δ ΔW ΔR time : ℕ} {anchorEpoch horizon : Epoch} {margin : ℕ}
    {g : ForkedBeaconState preset} (pre : Run config checks g ⟨fork, anchorState⟩)
    (pos : 0 < Δ) (delivery : Delivery x 0 Δ ΔW) (relays : RelaysWithin IsBlockOrEnvelope ΔR x)
    (slots : 0 < config.SLOT_DURATION_MS)
    (admitted : BlocksAdmitted x 0 (ΔR + Δ) time)
    (fits : DelayFits fork config genesisTimeMs (ΔR + Δ)) (prompt : Prompt x time)
    (votes : ValidatedDutyVotes x time) (windows : AssignmentWindowAgreement x time)
    (fit : config.CommitteeWindowsFit preset)
    (ring : preset.MIN_SEED_LOOKAHEAD.toNat + 3 < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    (incrementPositive : 0 < preset.EFFECTIVE_BALANCE_INCREMENT.toNat)
    (anchored : getForkchoiceStore config anchorState anchorBlock = .ok anchor)
    (anchorSlot : anchorBlock.slot = anchorState.slot)
    (anchorBoundary : isStartSlotAtEpoch preset anchorBlock.slot = .ok true)
    (anchorEpochOk : anchor.justifiedCheckpoint.epoch = anchorEpoch)
    (bounded : HonestStoreEpochsBounded x horizon time)
    (roots : HeldBlockStateRootsNonzero x time) (absent : AnchorParentAbsent x time)
    (pinned : JustifiedPinned x anchorEpoch margin 0 time)
    {anchorTime : UInt64}
    (anchorTimeOk : computeTimeAtSlotMs config genesisTimeMs anchorBlock.slot = .ok anchorTime)
    {since signLo : ℕ} (signLoAnchor : signLo ≤ anchorTime.toNat) (signLoSince : signLo ≤ since)
    (signRoom : ΔW ≤ signLo)
    (signedAll : JustifiedHonestlySigned x anchorEpoch (signLo - ΔW) since 0
      time)
    (quorumDrift : QuorumDriftWithin x horizon time)
    (unslashed : HonestCountedStatesUnslashed x time)
    (terminal : HeldTerminalStakeFloor x horizon time)
    (anchorGenesis : secondsToMilliseconds anchorState.genesisTime = genesisTimeMs)
    (parameters : DirectSafety.Parameters preset) (genesis : Genesis config checks g)
    (heldEarly : HeldStatesBeforeUpgrade x time)
    (enough : HeldRunStakeFloor x pre horizon time)
    (included : TargetIncluded x 0 ΔW since time)
    -- The caller's head read rests on the proposer-score bound.
    --
    -- Before Gloas it also rests on the active-stake ceiling.
    (ceiling : CheckpointStakeCeiling x (2 * 10 ^ 17) time)
    (scoreFits : config.ProposerScoreFits preset (2 * 10 ^ 17))
    -- From Gloas it also rests on the head-weight bundle and on each weak-head weight.
    (weights : .glamsterdam ≤ fork → config.HeadWeightsFit preset (2 * 10 ^ 17))
    (supply : .glamsterdam ≤ fork → CheckpointHeadWeightCeiling x (2 * 10 ^ 17) time)
    {u : ValidatorIndex} {n : ℕ} (callTick : x.lbl n = .tick u) {lu : Local _ _ _}
    (callerKnown : (x.cfg n).nodes u = some lu) {tu : ℕ}
    (callerClock : (x.cfg n).clock u = some tu)
    (callerRestarts : RestartsBefore x 0 ΔW n u)
    -- The caller is up at each slot start after `since`, up to the call.
    (callerUpAtCall : UpAtSlotStarts x u since tu)
    -- It is restarted long enough before its ticks at those slot starts.
    (callerRestartsAtCall : RestartsFromSlots x 0 ΔW u since tu)
    (callerUpToDate : UpToDate config checks sources tu lu.st.view lu.st.state)
    {slot : Slot} {begin : UInt64}
    (slotOk : lu.st.state.getCurrentSlot config = .ok slot)
    (beginOk : computeTimeAtSlotMs config genesisTimeMs slot = .ok begin)
    (timeEq : tu = begin.toNat)
    {fcr : FastConfirmationStore} {head : ForkChoiceNode} {startRoot root : Root}
    {chain later : List Root} (headOk : lu.st.state.getHead config = .ok head)
    (inputs : CallCheckpointInputs x 0 ΔW since margin anchor.finalizedCheckpoint.root u n fcr head
      startRoot root time)
    (walked : lu.st.state.getAncestorRoots head.root startRoot = .ok (chain ++ root :: later))
    (realized : AcceptedRealizedRecent lu.st.state (chain ++ [root]))
    (realizedHead : AcceptedRealizedHead lu.st.state config head.root (chain ++ [root]))
    (startCovers : HonestHeadsCover x 0 ΔW startRoot since tu (time + 1))
    (holds : HonestHoldsFrom x 0 ΔW root since tu time)
    (T : ℕ) (low : tu ≤ T) (high : T ≤ time)
    (covers : HonestHeadsCover x 0 ΔW root since tu T)
    (room : .glamsterdam ≤ fork → AnchorRegistryRoom preset anchorState horizon)
    -- At each rollover the caller is read right after a tick, meeting the receiver condition.
    --
    -- It is up after its justified slots, and restarted long enough before its ticks there.
    (rolloverReads : ∀ l, (x.cfg n).nodes u = some l →
      ∀ (target : Checkpoint) (nextEpoch : Epoch) (first : Slot) (begin : UInt64),
      l.st.state.getCurrentTarget config head.root = .ok target →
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
    {oc tc : ℕ} (callerOnline : ComesOnlineAt x u oc tc) (callerStarted : tc ≤ since)
    (callerUp : ∀ epoch, lu.st.state.getCurrentStoreEpoch config = .ok epoch →
      ∀ (next : Epoch) (first : Slot) (begin : UInt64), addChecked epoch 1 = .ok next →
      computeStartSlotAtEpoch preset next = .ok first →
      computeTimeAtSlotMs config genesisTimeMs first = .ok begin →
      UpAtSlotStarts x u since begin.toNat)
    -- It is restarted long enough before its ticks at those slot starts.
    (callerRestartsAt : ∀ epoch, lu.st.state.getCurrentStoreEpoch config = .ok epoch →
      ∀ (next : Epoch) (first : Slot) (begin : UInt64), addChecked epoch 1 = .ok next →
      computeStartSlotAtEpoch preset next = .ok first →
      computeTimeAtSlotMs config genesisTimeMs first = .ok begin →
      RestartsFromSlots x 0 ΔW u since begin.toNat)
    -- A validator up and honest from the call epoch's first slot is up at its duties there.
    (dutiesUp : ∀ epoch, lu.st.state.getCurrentStoreEpoch config = .ok epoch →
      ∀ (epochStart : Slot) (epochBegin : UInt64),
      computeStartSlotAtEpoch preset epoch = .ok epochStart →
      computeTimeAtSlotMs config genesisTimeMs epochStart = .ok epochBegin →
      ∀ v ∈ UpHonest x (epochBegin.toNat - ΔW) time, ∀ slot index deadline,
      assignment.committee v slot = some index →
      IsAttestationDeadline fork config genesisTimeMs slot deadline →
      computeEpochAtSlot preset slot = epoch →
      ∃ i, (x.cfg i).clock v = some deadline ∧ (x.cfg i).nodes v ≠ none ∧
        v ∉ (x.cfg i).crashed) :
    RootViableAt x 0 ΔW root since T (computeEpochAtSlot preset slot) ∨
      HonestCollision x time ∨ HistoricalDirectSafetyEvidence x pre time ∨
        HeldStateFinalityEvidence x pre time ∨ CrossStoreJustifiedEvidence x pre time := by
  have sound := (DirectSafety.run_justified_separated pre genesis).1
  rcases callRolloverRead_or_evidence_direct pos delivery hclock hacts relays unforgeable noCut
      slots admitted fits prompt votes anchored anchorSlot anchorBoundary anchorTimeOk signLoAnchor
      signLoSince signRoom
      (anchorEpochOk ▸ signedAll) roots absent bounded parameters genesis pre heldEarly enough
      terminal ceiling scoreFits fit.seeds u n head.root room weights supply (fun _ => fit)
      rolloverReads with rollover | collision | historical
  · rcases rootViableAt_of_checked_direct x unforgeable noCut hclock hacts pre pos delivery relays
        slots admitted fits prompt votes windows fit ring incrementPositive anchored sound
        anchorSlot anchorBoundary anchorEpochOk bounded roots absent pinned anchorTimeOk
        signLoAnchor signLoSince signRoom
        signedAll quorumDrift
        unslashed terminal anchorGenesis parameters genesis heldEarly enough included callTick
        callerKnown callerClock callerRestarts callerUpAtCall callerRestartsAtCall callerUpToDate
        slotOk beginOk timeEq headOk rollover
        inputs walked
        realized realizedHead startCovers holds T low high covers room rolloverUp rolloverRestarts
        callerOnline callerStarted callerUp callerRestartsAt dutiesUp with
      viable | collision | held | cross
    · exact .inl viable
    · exact .inr (.inl collision)
    · exact .inr (.inr (.inr (.inl held)))
    · exact .inr (.inr (.inr (.inr cross)))
  · exact .inr (.inl collision)
  · exact .inr (.inr (.inl historical))

/-! ## The viability of a checked call's root at each time, and the heads of honest stores -/

open Classical Framework.RealStsMulticastMultisetLog in
/-- The root of a checked call is viable at each time from the call, or an alternative holds.

The viability at a time `T` reads the root's coverage before `T`, and up-to-date stores have heads.

A store with the root in its filtered tree is justified at most at the call's epoch.

The call is a tick of the caller, and each store is read right after a tick of its own. -/
private theorem viableAt_or_alternative_of_checked_call_direct
    (x : Exec (honestNode config checks sources anchorState anchorBlock assignment genesisTimeMs
      anchor))
    (unforgeable : UnforgeableOnRun x) (noCut : NoCrashDuring x.toObservedRun)
    (hclock : ClockAtTime x.toObservedRun) (hacts : ActsWithinSkew 0 x.toObservedRun)
    {Δ ΔW ΔR : ℕ} (pos : 0 < Δ) (delivery : Delivery x 0 Δ ΔW)
    (relays : RelaysWithin IsBlockOrEnvelope ΔR x) (slots : 0 < config.SLOT_DURATION_MS)
    (minLookahead : 1 ≤ preset.MIN_SEED_LOOKAHEAD.toNat)
    (maxLookahead : 1 ≤ preset.MAX_SEED_LOOKAHEAD.toNat)
    (ring : preset.MIN_SEED_LOOKAHEAD.toNat + 3 < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    {time : ℕ} (admitted : BlocksAdmitted x 0 (ΔR + Δ) time)
    (votes : ValidatedDutyVotes x time) (fits : DelayFits fork config genesisTimeMs (ΔR + Δ))
    (prompt : Prompt x time) (windows : AssignmentWindowAgreement x time)
    (fit : config.CommitteeWindowsFit preset)
    (anchored : getForkchoiceStore config anchorState anchorBlock = .ok anchor)
    (sound : Invariant anchorState) (anchorSlot : anchorBlock.slot = anchorState.slot)
    (anchorBoundary : isStartSlotAtEpoch preset anchorBlock.slot = .ok true)
    {u : ValidatorIndex} {n : ℕ} (callTick : x.lbl n = .tick u) {lu : Local _ _ _}
    (callerKnown : (x.cfg n).nodes u = some lu) {since tu : ℕ}
    (callerClock : (x.cfg n).clock u = some tu)
    (callerRestarts : RestartsBefore x 0 ΔW n u)
    -- The caller is up at each slot start after `since`, up to the call.
    (callerUpAtCall : UpAtSlotStarts x u since tu)
    -- It is restarted long enough before its ticks at those slot starts.
    (callerRestartsAtCall : RestartsFromSlots x 0 ΔW u since tu)
    -- The receivers meet the condition since a time before the call.
    (sinceBefore : since < tu)
    (callerUpToDate : UpToDate config checks sources tu lu.st.view lu.st.state)
    {root : Root} {source : BeaconState preset fork}
    {slot first last : Slot} {block parent : BeaconBlock preset fork} {boost maximum : Gwei}
    (slotOk : lu.st.state.getCurrentSlot config = .ok slot) {begin : UInt64}
    (beginOk : computeTimeAtSlotMs config genesisTimeMs slot = .ok begin)
    (timeEq : tu = begin.toNat)
    (blockOk : lu.st.state.block root = .ok block)
    (parentOk : lu.st.state.block block.parentRoot = .ok parent)
    (firstOk : addChecked parent.slot 1 = .ok first) (lastOk : subChecked slot 1 = .ok last)
    {head : ForkChoiceNode}
    (maximumOk : lu.st.state.computeCommitteeWeightBetweenSlots head.root source first last =
      .ok maximum)
    {shift : ℕ} {support discount adversary : Gwei} (registry : source.RegistryWithinLimit)
    (aligned : EffectiveBalancesAligned source)
    (increment : preset.EFFECTIVE_BALANCE_INCREMENT.toNat % 100 = 0)
    (supportOk : lu.st.state.scoreFromTally (lu.st.state.tallyVotes source)
      ⟨root, .pending⟩ = .ok support)
    (discountOk : lu.st.state.computeEmptySlotSupportDiscount config head.root source root =
      .ok discount)
    (adversaryOk : lu.st.state.getAdversarialWeight config head.root source root = .ok adversary)
    (marginLt : maximum.toNat + boost.toNat + 2 * adversary.toNat + shift <
      discount.toNat + 2 * support.toNat)
    (callerTime : tu ≤ time)
    -- The reserve's honest set is the validators up and honest from the window's first slot on.
    {firstTime : UInt64}
    (firstTimeOk : computeTimeAtSlotMs config genesisTimeMs first = .ok firstTime)
    {finish : Slot}
    (reserve : SourceWindowReserve (J := UpHonest x firstTime.toNat time) (config := config)
      lu.st.state head.root source first finish)
    {r : ValidatorIndex} {j : ℕ} {lr : Local _ _ _}
    (referenceKnown : (x.cfg j).nodes r = some lr) {tr : ℕ}
    (referenceClock : (x.cfg j).clock r = some tr) (referenceTime : time ≤ tr)
    (referenceUpToDate : UpToDate config checks sources tr lr.st.view lr.st.state)
    {referenceSlot : Slot}
    (referenceSlotOk : lr.st.state.getCurrentSlot config = .ok referenceSlot)
    (finishOk : subChecked referenceSlot 1 = .ok finish)
    {horizon : Epoch}
    (bounded : HonestStoreEpochsBounded x horizon time)
    (roots : HeldBlockStateRootsNonzero x time)
    (unslashed : HonestCountedStatesUnslashed x time)
    (parameters : DirectSafety.Parameters preset) {g : ForkedBeaconState preset}
    (genesis : Genesis config checks g) (pre : Run config checks g ⟨fork, anchorState⟩)
    (heldEarly : HeldStatesBeforeUpgrade x time)
    (enough : HeldRunStakeFloor x pre horizon time)
    (terminal : HeldTerminalStakeFloor x horizon time)
    (headDescends : lu.st.state.isAncestor ⟨head.root, .pending⟩ ⟨root, .pending⟩ = .ok true)
    {historical : Root} {callerEpoch historicalEpoch : Epoch}
    (historicalBelow : lu.st.state.isAncestor ⟨block.parentRoot, .pending⟩
      ⟨historical, .pending⟩ = .ok true)
    (callerEpochOk : lu.st.state.getCurrentStoreEpoch config = .ok callerEpoch)
    (historicalEpochOk : lu.st.state.getBlockEpoch historical = .ok historicalEpoch)
    (near : callerEpoch.toNat ≤ historicalEpoch.toNat + 1)
    (absent : AnchorParentAbsent x time)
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
    (anchorGenesis : secondsToMilliseconds anchorState.genesisTime = genesisTimeMs)
    (incrementPositive : 0 < preset.EFFECTIVE_BALANCE_INCREMENT.toNat)
    {fcr : FastConfirmationStore} {startRoot : Root} {chain later : List Root}
    (headOk : lu.st.state.getHead config = .ok head)
    (inputs : CallCheckpointInputs x 0 ΔW since margin anchor.finalizedCheckpoint.root u n fcr
      head startRoot root time)
    (walked : lu.st.state.getAncestorRoots head.root startRoot = .ok (chain ++ root :: later))
    (realized : AcceptedRealizedRecent lu.st.state (chain ++ [root]))
    (realizedHead : AcceptedRealizedHead lu.st.state config head.root (chain ++ [root]))
    (startCovers : HonestHeadsCover x 0 ΔW startRoot since tu (time + 1))
    (ceiling : CheckpointStakeCeiling x (2 * 10 ^ 17) time)
    (scoreFits : config.ProposerScoreFits preset (2 * 10 ^ 17))
    (room : .glamsterdam ≤ fork → AnchorRegistryRoom preset anchorState horizon)
    (weights : .glamsterdam ≤ fork → config.HeadWeightsFit preset (2 * 10 ^ 17))
    (supply : .glamsterdam ≤ fork → CheckpointHeadWeightCeiling x (2 * 10 ^ 17) time)
    -- At each rollover the caller is read right after a tick, meeting the receiver condition.
    --
    -- It is up after its justified slots, and restarted long enough before its ticks there.
    (rolloverReads : ∀ l, (x.cfg n).nodes u = some l →
      ∀ (target : Checkpoint) (nextEpoch : Epoch) (first : Slot) (begin : UInt64),
      l.st.state.getCurrentTarget config head.root = .ok target →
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
    {oc tc : ℕ} (callerOnline : ComesOnlineAt x u oc tc) (callerStarted : tc ≤ since)
    (callerUp : ∀ epoch, lu.st.state.getCurrentStoreEpoch config = .ok epoch →
      ∀ (next : Epoch) (first : Slot) (begin : UInt64), addChecked epoch 1 = .ok next →
      computeStartSlotAtEpoch preset next = .ok first →
      computeTimeAtSlotMs config genesisTimeMs first = .ok begin →
      UpAtSlotStarts x u since begin.toNat)
    -- It is restarted long enough before its ticks at those slot starts.
    (callerRestartsAt : ∀ epoch, lu.st.state.getCurrentStoreEpoch config = .ok epoch →
      ∀ (next : Epoch) (first : Slot) (begin : UInt64), addChecked epoch 1 = .ok next →
      computeStartSlotAtEpoch preset next = .ok first →
      computeTimeAtSlotMs config genesisTimeMs first = .ok begin →
      RestartsFromSlots x 0 ΔW u since begin.toNat)
    -- A validator up and honest from the call epoch's first slot is up at its duties there.
    (dutiesUp : ∀ epoch, lu.st.state.getCurrentStoreEpoch config = .ok epoch →
      ∀ (epochStart : Slot) (epochBegin : UInt64),
      computeStartSlotAtEpoch preset epoch = .ok epochStart →
      computeTimeAtSlotMs config genesisTimeMs epochStart = .ok epochBegin →
      ∀ v ∈ UpHonest x (epochBegin.toNat - ΔW) time, ∀ slot index deadline,
      assignment.committee v slot = some index →
      IsAttestationDeadline fork config genesisTimeMs slot deadline →
      computeEpochAtSlot preset slot = epoch →
      ∃ i, (x.cfg i).clock v = some deadline ∧ (x.cfg i).nodes v ≠ none ∧
        v ∉ (x.cfg i).crashed) :
    ((∀ T, tu ≤ T → T ≤ time → HonestHeadsCover x 0 ΔW root since tu T →
      RootViableAt x 0 ΔW root since T (computeEpochAtSlot preset slot)) ∧
      HonestHeadsExist x 0 ΔW since tu time) ∨
      HonestCollision x time ∨ HistoricalDirectSafetyEvidence x pre time ∨
      CrossStoreJustifiedEvidence x pre time ∨ HeldStateFinalityEvidence x pre time := by
  have window : 2 * preset.SLOTS_PER_EPOCH.toNat ≤ preset.SLOTS_PER_HISTORICAL_ROOT.toNat := by
    have := parameters.roots
    omega
  -- Honest validators sign each justified checkpoint after the anchor's epoch.
  have afterAnchor : getCurrentEpoch anchorState ≤ anchorEpoch := by
    obtain ⟨_, -, -, -, anchorJustified, -⟩ := getForkchoiceStore_anchor anchored
    rw [← anchorEpochOk, anchorJustified]
    exact UInt64.le_refl _
  -- The anchor block is at or before the caller's root, so its slot starts by the call.
  have anchorOrdered : anchorTime.toNat ≤ time := by
    have callerReached := (reachable_direct x
      (fun _ => Store.Reachable.anchor anchored) n u lu callerKnown).1
    have rootFound := Store.block_ok_iff.mp blockOk
    have anchorLe := callerReached.anchorSlot_le (UInt64.le_of_eq anchorSlot) rootFound
    obtain ⟨current, currentOk, blocksLe, -⟩ := (forwardReachable_direct x
      (fun _ => Store.ForwardReachable.anchor anchored) n u lu callerKnown).1.slots_le_current
      slots (UInt64.le_of_eq anchorSlot)
    obtain rfl := Except.ok.inj (slotOk.symm.trans currentOk)
    obtain ⟨anchorTime', anchorTimeOk', -, anchorLeBegin⟩ := exists_timeAtSlotMs_of_le
      (UInt64.le_trans anchorLe (blocksLe root block rootFound)) beginOk
    rw [anchorTimeOk, Except.ok.injEq] at anchorTimeOk'
    subst anchorTime'
    have := UInt64.le_iff_toNat_le.mp anchorLeBegin
    omega
  have signedAll := justifiedHonestlySigned_direct x hclock hacts anchored anchorSlot anchorHeader
    anchorZero slots parameters delay genesis pre roots absent heldEarly bounded enough terminal
    afterAnchor (by omega) byzantine
  -- Every honest store has a head, unless stores collide or historical evidence holds.
  have signed : JustifiedHonestlySigned x anchor.justifiedCheckpoint.epoch
      (signLo - ΔW) since 0 time :=
    anchorEpochOk ▸ signedAll
  rcases honestHeadsExist_or_evidence_of_gated_direct pos delivery hclock hacts relays
      unforgeable noCut slots admitted fits prompt votes anchored anchorSlot anchorBoundary
      anchorTimeOk signLoAnchor signLoSince signRoom signed
      roots absent bounded parameters genesis pre heldEarly enough terminal ceiling scoreFits
      fit.seeds room weights supply (fun _ => fit) tu with
    exist | collision | evidence
  rotate_left
  · exact .inr (.inl collision)
  · exact .inr (.inr (.inl evidence))
  -- The root's realized justification is at most two epochs before the call's epoch.
  have known := Store.block_ok_iff.mp blockOk
  obtain ⟨rootBlock, rootState, rootKnown, rootStored, rootRecent⟩ := realized root (by simp)
  rw [known, Option.some.injEq] at rootKnown
  subst rootKnown
  obtain ⟨epoch, -, rootEpoch, startEpoch, epochOk, -, rootEpochOk, startEpochOk, startRecent, -⟩ :=
    (inputs lu tu callerKnown callerClock).1
  have epochEq : computeEpochAtSlot preset slot = epoch := by
    simpa [Store.getCurrentStoreEpoch, slotOk, bind, Except.bind, pure, Except.pure] using epochOk
  subst epochEq
  obtain ⟨rootAgain, startBlock, rootAgainOk, startBlockOk, startLt⟩ :=
    Store.slot_lt_of_mem_getAncestorRoots (member := root) walked (by simp) (by simp)
  rw [blockOk, Except.ok.injEq] at rootAgainOk
  subst rootAgainOk
  simp only [Store.getBlockEpoch, blockOk, startBlockOk, bind, Except.bind, pure, Except.pure,
    Except.ok.injEq] at rootEpochOk startEpochOk
  subst rootEpochOk
  subst startEpochOk
  have startRootLe := epoch_le_of_slot_le (preset := preset) startBlock.slot block.slot
    (Nat.le_of_lt (UInt64.lt_iff_toNat_lt.mp startLt))
  have recency : (computeEpochAtSlot preset slot).toNat ≤
      rootState.currentJustifiedCheckpoint.epoch.toNat + 2 := by omega
  -- The caller's window is nonempty, so its first slot starts by the call.
  have windowOrdered : firstTime.toNat ≤ time := by
    have nonempty := UInt64.le_iff_toNat_le.mp (first_le_last_of_margin
      (UInt64.le_of_eq anchorSlot) (forwardReachableWith_direct x
        (fun _ => Store.ForwardReachableWith.anchor anchored) n u lu callerKnown).1
      (absent u n lu tu callerKnown callerClock callerTime) slotOk blockOk parentOk firstOk lastOk
      supportOk discountOk marginLt)
    have lastNat := (subChecked_ok_iff.mp lastOk).2
    obtain ⟨firstTime', firstTimeOk', -, firstTimeLe⟩ := exists_timeAtSlotMs_of_le
      (slot := first) (UInt64.le_iff_toNat_le.mpr (by omega)) beginOk
    rw [firstTimeOk, Except.ok.injEq] at firstTimeOk'
    subst firstTime'
    have := UInt64.le_iff_toNat_le.mp firstTimeLe
    omega
  -- The root is held from the call on, from the honest vote behind the margin.
  --
  -- The vote's wire step is at most the call's step, the step the holding reads.
  have vote := honest_vote_of_caller_margin_direct x unforgeable noCut hclock hacts slots
    minLookahead maxLookahead ring anchored anchorSlot callTick callerKnown callerClock slotOk
    blockOk parentOk firstOk lastOk maximumOk registry aligned increment supportOk discountOk
    adversaryOk marginLt callerTime windowOrdered reserve referenceKnown referenceClock
    referenceTime referenceUpToDate referenceSlotOk finishOk headDescends historicalBelow
    callerEpochOk historicalEpochOk near absent
  subst timeEq
  rcases rootHeld_of_honest_vote_direct pre pos delivery hclock hacts relays unforgeable noCut
      slots fits admitted prompt anchored sound anchorSlot anchorBoundary bounded roots absent
      parameters genesis heldEarly enough terminal callerKnown beginOk callerClock callerTime
      sinceBefore known
      rootStored recency vote with
    holds | collision | heldEvidence
  rotate_left
  · exact .inr (.inl collision)
  · exact .inr (.inr (.inr (.inr heldEvidence)))
  -- The root's step at each time, split once on a collision and on each evidence.
  by_cases collide : HonestCollision x time
  · exact .inr (.inl collide)
  by_cases historicalEvidence : HistoricalDirectSafetyEvidence x pre time
  · exact .inr (.inr (.inl historicalEvidence))
  by_cases crossJustified : CrossStoreJustifiedEvidence x pre time
  · exact .inr (.inr (.inr (.inl crossJustified)))
  by_cases heldEvidence : HeldStateFinalityEvidence x pre time
  · exact .inr (.inr (.inr (.inr heldEvidence)))
  refine .inl ⟨fun T low high covers => ?_, exist⟩
  exact (rootViableAt_of_checked_or_evidence_direct x unforgeable noCut hclock hacts pre pos
      delivery relays slots admitted fits prompt votes windows fit ring incrementPositive anchored
      anchorSlot anchorBoundary anchorEpochOk bounded roots absent pinned anchorTimeOk signLoAnchor
      signLoSince signRoom
      signedAll quorumDrift
      unslashed terminal anchorGenesis parameters genesis heldEarly enough included ceiling
      scoreFits weights supply callTick callerKnown callerClock callerRestarts callerUpAtCall
      callerRestartsAtCall callerUpToDate
      slotOk beginOk rfl
      headOk inputs walked realized realizedHead startCovers holds T low high covers room
      rolloverReads rolloverUp rolloverRestarts callerOnline callerStarted callerUp
      callerRestartsAt dutiesUp).resolve_right
    (not_or.mpr ⟨collide, not_or.mpr ⟨historicalEvidence, not_or.mpr ⟨heldEvidence,
      crossJustified⟩⟩⟩)

end EthLib.Consensus.Models.Network.Direct
