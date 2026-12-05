module

public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.ConfirmedCallStep
public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.DutySupport
public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.HistoricalAnchor
public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.HistoricalCoverage
public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.HistoricalReads
public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.HonestHeads
public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.PinJustified
public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.SourceWindowMargin
public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmationSafety
public import EthLib.Consensus.Proofs.ForkChoice.HonestConfirmations
public import EthLib.Consensus.Proofs.ForkChoice.HonestProposal
public import EthLib.Consensus.Proofs.ForkChoice.HonestProposalHead
public import EthLib.Consensus.Proofs.ForkChoice.RstsPremises
public import EthLib.Consensus.Proofs.ForkChoice.VoteDelivery
public import EthLib.Consensus.Proofs.Models.Network.RstsMap

/-!
# Proofs: end results of the fast confirmation rule and the fork choice, over runs

Each theorem here is an end result of the network model, stated over runs of the rsts framework.

The run meets the map's conditions, and its view synchrony stands for the network's synchrony.

Each is proved by its original at the execution that the map gives.

A script wrote this file from the statements of the originals, as Lean elaborates them.
-/

@[expose] public section

namespace EthLib.Consensus.Models.Network

open Base Uint64 Models Serialization.Ssz SszType ConfirmedCalls

/-- Before Gloas, the root stored by an honest call lies on each up-to-date honest head.

It holds over runs of the rsts framework, through the map.

The original is `Execution.confirmedWalk_end_on_honest_heads`. -/
theorem confirmedWalk_end_on_honest_heads_of_run
    {preset : Preset} {fork : Fork} {config : Config} {sources : BlockSources preset fork}
    {anchorState : BeaconState preset fork} {anchorBlock : BeaconBlock preset fork}
    {assignment : Assignment preset} {genesisTimeMs : UInt64} {anchor : Store preset fork}
    {x : Framework.RealStsMulticastMultisetLog.Exec
      (honestNode config SignatureChecks.bls sources anchorState anchorBlock assignment
      genesisTimeMs anchor)}
    (h : Simulable x) {optimistic : ℕ → OptimisticStore preset fork}
    [DecidablePred (· ∈ honestOf x)] {Δ : ℕ} {limit : ℕ}
    {horizon : Epoch} {g : ForkedBeaconState preset} (before : fork < Fork.glamsterdam)
    (drift : fork < Fork.altair → QuorumDriftWithinOnRun x horizon limit)
    (pre : Run config SignatureChecks.bls g { fork := fork, state := anchorState })
    (genesis : Genesis config SignatureChecks.bls g)
    (anchorGenesis : secondsToMilliseconds anchorState.genesisTime = genesisTimeMs)
    (anchored : getForkchoiceStore config anchorState anchorBlock = Except.ok anchor)
    (anchorSlot : anchorBlock.slot = anchorState.slot)
    (anchorBoundary : isStartSlotAtEpoch preset anchorBlock.slot = Except.ok true)
    (anchorHeader : anchorState.latestBlockHeader.slot = anchorBlock.slot ∧
        anchorState.latestBlockHeader.proposerIndex = anchorBlock.proposerIndex ∧
          anchorState.latestBlockHeader.parentRoot = anchorBlock.parentRoot ∧
            SszType.hashTreeRoot anchorBlock.body =
              Except.ok anchorState.latestBlockHeader.bodyRoot)
    (anchorZero : anchorState.latestBlockHeader.stateRoot = Vector.replicate 32 0)
    (sync : ViewSynchrony x 0 Δ) (slots : 0 < config.SLOT_DURATION_MS)
    (fits : DelayFits fork config genesisTimeMs Δ) (admitted : BlocksAdmittedOnRun x 0 Δ limit)
    (votes : ValidatedDutyVotesOnRun x limit) (prompt : PromptOnRun x limit)
    (windows : AssignmentWindowAgreementOnRun x limit) (fit : config.CommitteeWindowsFit preset)
    (minLookahead : 1 ≤ UInt64.toNat preset.MIN_SEED_LOOKAHEAD)
    (exitWindow : preset.SeedLookaheadAtLeastThree)
    (ring : UInt64.toNat preset.MIN_SEED_LOOKAHEAD + 3 <
        UInt64.toNat preset.EPOCHS_PER_HISTORICAL_VECTOR)
    (long : 1 < preset.SLOTS_PER_EPOCH) (parameters : DirectSafety.Parameters preset)
    (half : 2 * config.CONFIRMATION_BYZANTINE_THRESHOLD.toNat ≤ 100)
    (maxAligned : MaxEffectiveBalancesAligned preset)
    (increment : UInt64.toNat preset.EFFECTIVE_BALANCE_INCREMENT % 100 = 0)
    (band : preset.IncrementWithinUpwardBand) (delay : preset.InclusionDelayPositive)
    (withdrawDelay : 1 ≤ UInt64.toNat config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY)
    (caps : CapOrder preset) (activation : ActivationWithinMaxEffective preset)
    (forkWindow : ∀ next ∈ config.nextFork fork, UInt64.toNat horizon < UInt64.toNat next.2)
    (bounded : HonestStoreEpochsBoundedOnRun x horizon limit)
    (roots : HeldBlockStateRootsNonzeroOnRun x limit) (absent : AnchorParentAbsentOnRun x limit)
    (unslashed : HonestCountedStatesUnslashedOnRun x limit)
    (ceiling : CheckpointStakeCeilingOnRun x (2 * 10 ^ 17) limit)
    (scoreFits : config.ProposerScoreFits preset (2 * 10 ^ 17))
    (enough : HeldRunStakeFloorOnRun x pre horizon limit)
    (terminal : HeldTerminalStakeFloorOnRun x horizon limit)
    (pinned : fork < Fork.pectra → JustifiedPinnedOnRun x anchor.justifiedCheckpoint.epoch 0 0
      limit)
    (pinOrGuard : Fork.pectra ≤ fork →
        JustifiedPinnedOnRun x anchor.justifiedCheckpoint.epoch 0 0 limit ∨
          PinGuardedOnRun x limit ∧ PinPresetFacts preset)
    (byzantine : ByzantineCountedStakeOnRun x anchor.justifiedCheckpoint.epoch 0 limit)
    (included : TargetIncludedOnRun x limit) (stale : StaleHeadVotersInWindowOnRun x limit)
    (reference : ∃ x_1 ∈ honestOf x,
        ∃ (m : ℕ) (ref : Slot) (finish : Slot),
          limit ≤ timeOf x.lbl m ∧
            UpToDate config SignatureChecks.bls sources (timeOf x.lbl m)
                (viewOf (x.cfg m) x_1)
                (stateOf (fun _ => anchor) (x.cfg m) x_1) ∧
              Store.getCurrentSlot config
                    (stateOf (fun _ => anchor) (x.cfg m) x_1) =
                  Except.ok ref ∧
                subChecked ref 1 = Except.ok finish)
    {u : ValidatorIndex} (caller : u ∈ honestOf x) {events : List ℕ} {firstSlot : Slot}
    (confirmationEpoch : 2 ≤ computeEpochAtSlot preset firstSlot)
    (anchorEpochBefore : getCurrentEpoch anchorState < computeEpochAtSlot preset firstSlot)
    (upToDate : ∀ n ∈ events,
        UpToDate config SignatureChecks.bls sources (timeOf x.lbl n) (viewOf (x.cfg n) u)
          (stateOf (fun _ => anchor) (x.cfg n) u))
    (atSlots : ∀ (i n : ℕ),
        events[i]? = some n →
          ∃ (slot : Slot) (begin : UInt64),
            Store.getCurrentSlot config
                  (stateOf (fun _ => anchor) (x.cfg n) u) =
                Except.ok slot ∧
              UInt64.toNat slot = UInt64.toNat firstSlot + i ∧
                computeTimeAtSlotMs config genesisTimeMs slot = Except.ok begin ∧
                  timeOf x.lbl n = begin.toNat)
    {i : ℕ} {n : ℕ} {fcr : FastConfirmationStore} {after : FastConfirmationStore}
    (calls : CallAtOnRun x u optimistic events (getFastConfirmationStore anchor) i n fcr after)
    (obligations : ∀ (j m : ℕ) (input out : FastConfirmationStore),
        CallAtOnRun x u optimistic events (getFastConfirmationStore anchor) j m input out →
          CallObligationsOnRun x 0 limit u optimistic m input out)
    {slot : Slot} {next : Slot} {following : UInt64}
    (slotOk : Store.getCurrentSlot config
          (stateOf (fun _ => anchor) (x.cfg n) u) =
        Except.ok slot)
    (nextOk : addChecked slot 1 = Except.ok next)
    (followingOk : computeTimeAtSlotMs config genesisTimeMs next = Except.ok following) :
    (∀ w ∈ honestOf x,
          ∀ (k : ℕ) (hd : ForkChoiceNode),
            following.toNat ≤ timeOf x.lbl k →
              timeOf x.lbl k ≤ limit →
                UpToDate config SignatureChecks.bls sources (timeOf x.lbl k) (viewOf (x.cfg k) w)
                    (stateOf (fun _ => anchor) (x.cfg k) w) →
                  Store.getHead config
                        (stateOf (fun _ => anchor) (x.cfg k) w) =
                      Except.ok hd →
                    (stateOf (fun _ => anchor) (x.cfg k) w).isAncestor
                        { root := hd.root } { root := after.confirmedRoot } =
                      Except.ok true) ∨
        HonestCollisionOnRun x limit ∨
          HistoricalDirectSafetyEvidenceOnRun x pre limit ∨
            CrossStoreDirectSafetyEvidenceOnRun x pre limit ∨
              CrossStoreJustifiedEvidenceOnRun x pre limit ∨
                HeldStateFinalityEvidenceOnRun x pre limit := by
  have key := @Execution.confirmedWalk_end_on_honest_heads preset fork config sources anchorState
    anchorBlock assignment genesisTimeMs _ (toExecution h) optimistic _ Δ limit horizon anchor g
    before (by simpa only [quorumDriftWithin_toExecution] using drift) pre genesis anchorGenesis
    anchored anchorSlot anchorBoundary (fun _ _ => rfl) anchorHeader anchorZero
    (by simpa only [synchronous_iff] using sync) slots fits
    (by simpa only [blocksAdmitted_toExecution] using admitted)
    (by simpa only [validatedDutyVotes_toExecution] using votes)
    (by simpa only [prompt_toExecution] using prompt)
    (by simpa only [assignmentWindowAgreement_toExecution] using windows) fit minLookahead
    exitWindow ring long parameters half maxAligned increment band delay withdrawDelay caps
    activation forkWindow (by simpa only [honestStoreEpochsBounded_toExecution] using bounded)
    (by simpa only [heldBlockStateRootsNonzero_toExecution] using roots)
    (by simpa only [anchorParentAbsent_toExecution] using absent)
    (by simpa only [honestCountedStatesUnslashed_toExecution] using unslashed)
    (by simpa only [checkpointStakeCeiling_toExecution] using ceiling) scoreFits
    (by simpa only [heldRunStakeFloor_toExecution] using enough)
    (by simpa only [heldTerminalStakeFloor_toExecution] using terminal)
    (by simpa only [justifiedPinned_toExecution] using pinned)
    (by simpa only [pinGuarded_toExecution, justifiedPinned_toExecution] using pinOrGuard)
    (by simpa only [byzantineCountedStake_toExecution] using byzantine)
    (by simpa only [targetIncluded_toExecution] using included)
    (by simpa only [staleHeadVotersInWindow_toExecution] using stale)
    (by simpa only [worldOf_state, toExecution_world, worldOf_view, worldOf_time] using reference) u
    caller events firstSlot confirmationEpoch anchorEpochBefore
    (by simpa only [worldOf_state, toExecution_world, worldOf_view, worldOf_time] using upToDate)
    (by simpa only [worldOf_time, toExecution_world, worldOf_state] using atSlots) i n fcr after
    (by simpa only [callAt_toExecution] using calls)
    (by simpa only [callObligations_toExecution, callAt_toExecution] using obligations) slot next
    following (by simpa only [worldOf_state, toExecution_world] using slotOk) nextOk followingOk
  simpa only [heldStateFinalityEvidence_toExecution, crossStoreJustifiedEvidence_toExecution,
    crossStoreDirectSafetyEvidence_toExecution, historicalDirectSafetyEvidence_toExecution,
    honestCollision_toExecution, worldOf_state, toExecution_world, worldOf_view,
    worldOf_time] using key

/-- The confirmed root of the last of consecutive calls of one honest validator covers honest heads.

It holds over runs of the rsts framework, through the map.

The original is `Execution.confirmedRoot_covers`. -/
theorem confirmedRoot_covers_of_run
    {preset : Preset} {fork : Fork} {config : Config} {checks : SignatureChecks}
    {sources : BlockSources preset fork} {anchorState : BeaconState preset fork}
    {anchorBlock : BeaconBlock preset fork} {assignment : Assignment preset}
    {genesisTimeMs : UInt64} {anchor : Store preset fork}
    {x : Framework.RealStsMulticastMultisetLog.Exec
      (honestNode config checks sources anchorState anchorBlock assignment genesisTimeMs anchor)}
    (h : Simulable x) {optimistic : ℕ → OptimisticStore preset fork}
    [DecidablePred (· ∈ honestOf x)] {Δ : ℕ} {limit : ℕ}
    {horizon : Epoch} {anchorEpoch : Epoch} {g : ForkedBeaconState preset}
    (pre : Run config checks g { fork := fork, state := anchorState })
    (bls : checks = SignatureChecks.bls)
    (anchorGenesis : secondsToMilliseconds anchorState.genesisTime = genesisTimeMs)
    (sync : ViewSynchrony x 0 Δ) (slots : 0 < config.SLOT_DURATION_MS)
    (minLookahead : 1 ≤ UInt64.toNat preset.MIN_SEED_LOOKAHEAD)
    (exitWindow : preset.SeedLookaheadAtLeastThree)
    (ring : UInt64.toNat preset.MIN_SEED_LOOKAHEAD + 3 <
        UInt64.toNat preset.EPOCHS_PER_HISTORICAL_VECTOR)
    (room : Fork.glamsterdam ≤ fork → AnchorRegistryRoom preset anchorState horizon)
    (weights : Fork.glamsterdam ≤ fork → config.HeadWeightsFit preset (2 * 10 ^ 17))
    (supply : Fork.glamsterdam ≤ fork → CheckpointHeadWeightCeilingOnRun x (2 * 10 ^ 17) limit)
    (admitted : BlocksAdmittedOnRun x 0 Δ limit)
    (half : 2 * config.CONFIRMATION_BYZANTINE_THRESHOLD.toNat ≤ 100)
    (long : 1 < preset.SLOTS_PER_EPOCH) (maxAligned : MaxEffectiveBalancesAligned preset)
    (votes : ValidatedDutyVotesOnRun x limit) (fits : DelayFits fork config genesisTimeMs Δ)
    (prompt : PromptOnRun x limit) (windows : AssignmentWindowAgreementOnRun x limit)
    (fit : config.CommitteeWindowsFit preset)
    (anchored : getForkchoiceStore config anchorState anchorBlock = Except.ok anchor)
    (anchorSlot : anchorBlock.slot = anchorState.slot)
    (anchorBoundary : isStartSlotAtEpoch preset anchorBlock.slot = Except.ok true)
    (anchorEpochOk : anchor.justifiedCheckpoint.epoch = anchorEpoch)
    (increment : UInt64.toNat preset.EFFECTIVE_BALANCE_INCREMENT % 100 = 0)
    (bounded : HonestStoreEpochsBoundedOnRun x horizon limit)
    (roots : HeldBlockStateRootsNonzeroOnRun x limit)
    (unslashed : HonestCountedStatesUnslashedOnRun x limit)
    (ceiling : CheckpointStakeCeilingOnRun x (2 * 10 ^ 17) limit)
    (scoreFits : config.ProposerScoreFits preset (2 * 10 ^ 17))
    (parameters : DirectSafety.Parameters preset) (genesis : Genesis config checks g)
    (enough : HeldRunStakeFloorOnRun x pre horizon limit)
    (terminal : HeldTerminalStakeFloorOnRun x horizon limit)
    (absent : AnchorParentAbsentOnRun x limit)
    (pinned : ¬(Fork.pectra ≤ fork ∧ fork < Fork.glamsterdam) →
        JustifiedPinnedOnRun x anchorEpoch 0 0 limit)
    (pinOrGuard : Fork.pectra ≤ fork →
        fork < Fork.glamsterdam →
          JustifiedPinnedOnRun x anchorEpoch 0 0 limit ∨
            PinGuardedOnRun x limit ∧ PinPresetFacts preset)
    (anchorHeader : anchorState.latestBlockHeader.slot = anchorBlock.slot ∧
        anchorState.latestBlockHeader.proposerIndex = anchorBlock.proposerIndex ∧
          anchorState.latestBlockHeader.parentRoot = anchorBlock.parentRoot ∧
            SszType.hashTreeRoot anchorBlock.body =
              Except.ok anchorState.latestBlockHeader.bodyRoot)
    (anchorZero : anchorState.latestBlockHeader.stateRoot = Vector.replicate 32 0)
    (delay : preset.InclusionDelayPositive)
    (byzantine : ByzantineCountedStakeOnRun x anchorEpoch 0 limit)
    (beforeAltair : fork < Fork.altair → QuorumDriftWithinOnRun x horizon limit)
    (band : preset.IncrementWithinUpwardBand)
    (withdrawDelay : 1 ≤ UInt64.toNat config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY)
    (caps : CapOrder preset) (activation : ActivationWithinMaxEffective preset)
    (forkWindow : ∀ next ∈ config.nextFork fork, UInt64.toNat horizon < UInt64.toNat next.2)
    (included : TargetIncludedOnRun x limit) (stale : StaleHeadVotersInWindowOnRun x limit)
    (reference : ∃ x_1 ∈ honestOf x,
        ∃ (m : ℕ) (referenceSlot : Slot) (finish : Slot),
          limit ≤ timeOf x.lbl m ∧
            UpToDate config checks sources (timeOf x.lbl m) (viewOf (x.cfg m) x_1)
                (stateOf (fun _ => anchor) (x.cfg m) x_1) ∧
              Store.getCurrentSlot config
                    (stateOf (fun _ => anchor) (x.cfg m) x_1) =
                  Except.ok referenceSlot ∧
                subChecked referenceSlot 1 = Except.ok finish)
    {u : ValidatorIndex} (caller : u ∈ honestOf x) {events : List ℕ} {firstSlot : Slot}
    (confirmationEpoch : 2 ≤ computeEpochAtSlot preset firstSlot)
    (anchorEpochBefore : getCurrentEpoch anchorState < computeEpochAtSlot preset firstSlot)
    (upToDate : ∀ n ∈ events,
        UpToDate config checks sources (timeOf x.lbl n) (viewOf (x.cfg n) u)
          (stateOf (fun _ => anchor) (x.cfg n) u))
    (atSlots : ∀ (i n : ℕ),
        events[i]? = some n →
          ∃ (slot : Slot) (begin : UInt64),
            Store.getCurrentSlot config
                  (stateOf (fun _ => anchor) (x.cfg n) u) =
                Except.ok slot ∧
              UInt64.toNat slot = UInt64.toNat firstSlot + i ∧
                computeTimeAtSlotMs config genesisTimeMs slot = Except.ok begin ∧
                  timeOf x.lbl n = begin.toNat)
    {last : FastConfirmationStore}
    (folded : List.foldlM
          (fun (fcr : FastConfirmationStore)
              (call : Store preset fork × OptimisticStore preset fork) =>
            Store.onFastConfirmation config call.1 call.2 fcr)
          (getFastConfirmationStore anchor)
          (List.map
            (fun (n : ℕ) =>
              (stateOf (fun _ => anchor) (x.cfg n) u, optimistic n))
            events) =
        Except.ok last)
    (obligations : ∀ (i n : ℕ) (fcr after : FastConfirmationStore),
        CallAtOnRun x u optimistic events (getFastConfirmationStore anchor) i n fcr after →
          CallObligationsOnRun x 0 limit u optimistic n fcr after)
    {n : ℕ} {slot : Slot} {next : Slot} {following : UInt64} (lastEvent : events.getLast? = some n)
    (slotOk : Store.getCurrentSlot config
          (stateOf (fun _ => anchor) (x.cfg n) u) =
        Except.ok slot)
    (nextOk : addChecked slot 1 = Except.ok next)
    (followingOk : computeTimeAtSlotMs config genesisTimeMs next = Except.ok following)
    (followingLe : following.toNat ≤ limit) :
    HonestHeadsCoverOnRun x last.confirmedRoot following.toNat (limit + 1) ∨
        HonestCollisionOnRun x limit ∨
          HistoricalDirectSafetyEvidenceOnRun x pre limit ∨
            CrossStoreDirectSafetyEvidenceOnRun x pre limit ∨
              CrossStoreJustifiedEvidenceOnRun x pre limit ∨
                HeldStateFinalityEvidenceOnRun x pre limit := by
  have key := @Execution.confirmedRoot_covers preset fork config checks sources anchorState
    anchorBlock assignment genesisTimeMs _ (toExecution h) optimistic _ Δ anchor limit horizon
    anchorEpoch g pre bls anchorGenesis (by simpa only [synchronous_iff] using sync) slots
    minLookahead exitWindow ring room weights
    (by simpa only [checkpointHeadWeightCeiling_toExecution] using supply)
    (by simpa only [blocksAdmitted_toExecution] using admitted) half long maxAligned
    (by simpa only [validatedDutyVotes_toExecution] using votes) fits
    (by simpa only [prompt_toExecution] using prompt)
    (by simpa only [assignmentWindowAgreement_toExecution] using windows) fit anchored anchorSlot
    anchorBoundary (fun _ _ => rfl) anchorEpochOk increment
    (by simpa only [honestStoreEpochsBounded_toExecution] using bounded)
    (by simpa only [heldBlockStateRootsNonzero_toExecution] using roots)
    (by simpa only [honestCountedStatesUnslashed_toExecution] using unslashed)
    (by simpa only [checkpointStakeCeiling_toExecution] using ceiling) scoreFits parameters genesis
    (by simpa only [heldRunStakeFloor_toExecution] using enough)
    (by simpa only [heldTerminalStakeFloor_toExecution] using terminal)
    (by simpa only [anchorParentAbsent_toExecution] using absent)
    (by simpa only [justifiedPinned_toExecution] using pinned)
    (by simpa only [pinGuarded_toExecution, justifiedPinned_toExecution] using pinOrGuard)
    anchorHeader anchorZero delay
    (by simpa only [byzantineCountedStake_toExecution] using byzantine)
    (by simpa only [quorumDriftWithin_toExecution] using beforeAltair) band withdrawDelay caps
    activation forkWindow (by simpa only [targetIncluded_toExecution] using included)
    (by simpa only [staleHeadVotersInWindow_toExecution] using stale)
    (by simpa only [worldOf_state, toExecution_world, worldOf_view, worldOf_time] using reference) u
    caller events firstSlot confirmationEpoch anchorEpochBefore
    (by simpa only [worldOf_state, toExecution_world, worldOf_view, worldOf_time] using upToDate)
    (by simpa only [worldOf_time, toExecution_world, worldOf_state] using atSlots) last
    (by simpa only [worldOf_state, toExecution_world] using folded)
    (by simpa only [callObligations_toExecution, callAt_toExecution] using obligations) n slot next
    following lastEvent (by simpa only [worldOf_state, toExecution_world] using slotOk) nextOk
    followingOk followingLe
  simpa only [heldStateFinalityEvidence_toExecution, crossStoreJustifiedEvidence_toExecution,
    crossStoreDirectSafetyEvidence_toExecution, historicalDirectSafetyEvidence_toExecution,
    honestCollision_toExecution, honestHeadsCover_toExecution] using key

/-- A checked call's confirmed root is viable at each time from the call up to `time`.

It holds over runs of the rsts framework, through the map.

The original is `Execution.rootViable_of_checked_call`. -/
theorem rootViable_of_checked_call_of_run
    {preset : Preset} {fork : Fork} {config : Config} {checks : SignatureChecks}
    {sources : BlockSources preset fork} {anchorState : BeaconState preset fork}
    {anchorBlock : BeaconBlock preset fork} {assignment : Assignment preset}
    {genesisTimeMs : UInt64} {anchor : Store preset fork}
    {run : Framework.RealStsMulticastMultisetLog.Exec
      (honestNode config checks sources anchorState anchorBlock assignment genesisTimeMs anchor)}
    (h : Simulable run) [DecidablePred (· ∈ honestOf run)] {Δ : ℕ}
    (sync : ViewSynchrony run 0 Δ) (slots : 0 < config.SLOT_DURATION_MS)
    (minLookahead : 1 ≤ UInt64.toNat preset.MIN_SEED_LOOKAHEAD)
    (maxLookahead : 1 ≤ UInt64.toNat preset.MAX_SEED_LOOKAHEAD)
    (ring : UInt64.toNat preset.MIN_SEED_LOOKAHEAD + 3 <
        UInt64.toNat preset.EPOCHS_PER_HISTORICAL_VECTOR)
    {time : ℕ} (admitted : BlocksAdmittedOnRun run 0 Δ time)
    (half : 2 * config.CONFIRMATION_BYZANTINE_THRESHOLD.toNat ≤ 100)
    (votes : ValidatedDutyVotesOnRun run time) (fits : DelayFits fork config genesisTimeMs Δ)
    (prompt : PromptOnRun run time) (windows : AssignmentWindowAgreementOnRun run time) {n : ℕ}
    {block : BeaconBlock preset fork}
    (newVoters : NewlyActiveVotersInHeadWindowOnRun run block.parentRoot (timeOf run.lbl n) time)
    (anchored : getForkchoiceStore config anchorState anchorBlock = Except.ok anchor)
    (sound : Invariant anchorState) (anchorSlot : anchorBlock.slot = anchorState.slot)
    (anchorBoundary : isStartSlotAtEpoch preset anchorBlock.slot = Except.ok true)
    {u : ValidatorIndex} (caller : u ∈ honestOf run)
    (callerUpToDate : UpToDate config checks sources (timeOf run.lbl n) (viewOf (run.cfg n) u)
        (stateOf (fun _ => anchor) (run.cfg n) u))
    {head : Root} {root : Root} {source : BeaconState preset fork} {slot : Slot} {first : Slot}
    {last : Slot} {beforeBlock : Slot} {parent : BeaconBlock preset fork}
    {parentParticipants : Std.TreeSet ValidatorIndex compare} {boost : Gwei} {maximum : Gwei}
    (slotOk : Store.getCurrentSlot config
          (stateOf (fun _ => anchor) (run.cfg n) u) =
        Except.ok slot)
    {begin : UInt64} (beginOk : computeTimeAtSlotMs config genesisTimeMs slot = Except.ok begin)
    (timeEq : timeOf run.lbl n = begin.toNat)
    (blockOk : (stateOf (fun _ => anchor) (run.cfg n) u).block root =
        Except.ok block)
    (parentOk : (stateOf (fun _ => anchor) (run.cfg n) u).block block.parentRoot =
        Except.ok parent)
    {checkpoint : Checkpoint}
    (sourceOk : (stateOf (fun _ => anchor) (run.cfg n) u).checkpointState
          checkpoint =
        Except.ok source)
    (boostOk : computeProposerScore config source = Except.ok boost)
    (firstOk : addChecked parent.slot 1 = Except.ok first)
    (lastOk : subChecked slot 1 = Except.ok last)
    (beforeOk : subChecked block.slot 1 = Except.ok beforeBlock)
    (maximumOk : (stateOf (fun _ => anchor) (run.cfg n)
              u).computeCommitteeWeightBetweenSlots
          head source first last =
        Except.ok maximum)
    (parentParticipantsOk : (stateOf (fun _ => anchor) (run.cfg n) u).getCommitteesBetweenSlots
          head first beforeBlock =
        Except.ok parentParticipants)
    {shift : ℕ} {support : Gwei} {discount : Gwei} {adversary : Gwei}
    (registry : source.RegistryWithinLimit) (aligned : EffectiveBalancesAligned source)
    (increment : UInt64.toNat preset.EFFECTIVE_BALANCE_INCREMENT % 100 = 0)
    (supportOk : (stateOf (fun _ => anchor) (run.cfg n) u).scoreFromTally
          ((stateOf (fun _ => anchor) (run.cfg n) u).tallyVotes source)
          { root := root : ForkChoiceNode } =
        Except.ok support)
    (discountOk : Store.computeEmptySlotSupportDiscount config
          (stateOf (fun _ => anchor) (run.cfg n) u) head source root =
        Except.ok discount)
    (adversaryOk : Store.getAdversarialWeight config
          (stateOf (fun _ => anchor) (run.cfg n) u) head source root =
        Except.ok adversary)
    (marginLt : UInt64.toNat maximum + UInt64.toNat boost + 2 * UInt64.toNat adversary + shift <
        UInt64.toNat discount + 2 * UInt64.toNat support)
    (callerTime : timeOf run.lbl n ≤ time)
    (sourceReads : SourceWindowReadsAboveOnRun run block.parentRoot parent n time source)
    (drift : WindowMarginDriftNearOnRun run block.parentRoot parent n time checkpoint source shift)
    {finish : Slot}
    (reserve : SourceWindowReserve (config := config) (J := honestOf run)
        (stateOf (fun _ => anchor) (run.cfg n) u) head source first
        finish)
    {x : ValidatorIndex} (reference : x ∈ honestOf run) {m : ℕ}
    (referenceTime : time ≤ timeOf run.lbl m)
    (referenceUpToDate : UpToDate config checks sources (timeOf run.lbl m) (viewOf (run.cfg m) x)
        (stateOf (fun _ => anchor) (run.cfg m) x))
    {referenceSlot : Slot}
    (referenceSlotOk : Store.getCurrentSlot config
          (stateOf (fun _ => anchor) (run.cfg m) x) =
        Except.ok referenceSlot)
    (finishOk : subChecked referenceSlot 1 = Except.ok finish) {horizon : Epoch}
    (bounded : HonestStoreEpochsBoundedOnRun run horizon time)
    (roots : HeldBlockStateRootsNonzeroOnRun run time)
    (unslashed : HonestCountedStatesUnslashedOnRun run time)
    (ceiling : CheckpointStakeCeilingOnRun run (2 * 10 ^ 17) time)
    (scoreFits : config.ProposerScoreFits preset (2 * 10 ^ 17))
    (parameters : DirectSafety.Parameters preset) {g : ForkedBeaconState preset}
    (genesis : Genesis config checks g)
    (pre : Run config checks g { fork := fork, state := anchorState })
    (heldEarly : HeldStatesBeforeUpgradeOnRun run time)
    (enough : HeldRunStakeFloorOnRun run pre horizon time)
    (terminal : HeldTerminalStakeFloorOnRun run horizon time)
    (headDescends : (stateOf (fun _ => anchor) (run.cfg n) u).isAncestor
          { root := head : ForkChoiceNode } { root := root : ForkChoiceNode } =
        Except.ok true)
    {historical : Root} {callerEpoch : Epoch} {historicalEpoch : Epoch} {epochStart : Slot}
    {epochStartTime : UInt64}
    (historicalBelow : (stateOf (fun _ => anchor) (run.cfg n) u).isAncestor
          { root := block.parentRoot : ForkChoiceNode }
          { root := historical : ForkChoiceNode } =
        Except.ok true)
    (callerEpochOk : Store.getCurrentStoreEpoch config
          (stateOf (fun _ => anchor) (run.cfg n) u) =
        Except.ok callerEpoch)
    (historicalEpochOk : (stateOf (fun _ => anchor) (run.cfg n) u).getBlockEpoch
          historical =
        Except.ok historicalEpoch)
    (near : UInt64.toNat callerEpoch ≤ UInt64.toNat historicalEpoch + 1)
    (epochStartOk : computeStartSlotAtEpoch preset callerEpoch = Except.ok epochStart)
    (epochStartTimeOk : computeTimeAtSlotMs config genesisTimeMs epochStart = Except.ok
      epochStartTime)
    (historyCovers : HonestHeadsCoverOnRun run historical epochStartTime.toNat (timeOf run.lbl n))
    (absent : AnchorParentAbsentOnRun run time)
    (parentCovers : HonestHeadsCoverOnRun run block.parentRoot (timeOf run.lbl n) (time + 1))
    (fit : config.CommitteeWindowsFit preset) {anchorEpoch : Epoch} {margin : ℕ}
    (anchorEpochOk : anchor.justifiedCheckpoint.epoch = anchorEpoch)
    (pinned : JustifiedPinnedOnRun run anchorEpoch margin 0 time)
    (anchorHeader : anchorState.latestBlockHeader.slot = anchorBlock.slot ∧
        anchorState.latestBlockHeader.proposerIndex = anchorBlock.proposerIndex ∧
          anchorState.latestBlockHeader.parentRoot = anchorBlock.parentRoot ∧
            SszType.hashTreeRoot anchorBlock.body =
              Except.ok anchorState.latestBlockHeader.bodyRoot)
    (anchorZero : anchorState.latestBlockHeader.stateRoot = Vector.replicate 32 0)
    (delay : preset.InclusionDelayPositive)
    (byzantine : ByzantineCountedStakeOnRun run anchorEpoch 0 time)
    (included : TargetIncludedOnRun run time)
    (quorumDrift : QuorumDriftWithinOnRun run horizon time)
    (anchorGenesis : secondsToMilliseconds anchorState.genesisTime = genesisTimeMs)
    (incrementPositive : 0 < UInt64.toNat preset.EFFECTIVE_BALANCE_INCREMENT)
    {fcr : FastConfirmationStore} {headOfCall : ForkChoiceNode} {startRoot : Root}
    {chain : List Root} {later : List Root}
    (headOk : Store.getHead config (stateOf (fun _ => anchor) (run.cfg n) u) =
        Except.ok headOfCall)
    (headEq : headOfCall.root = head)
    (inputs : CallCheckpointInputsOnRun run margin anchor.finalizedCheckpoint.root u n fcr
        headOfCall startRoot root)
    (walked : (stateOf (fun _ => anchor) (run.cfg n) u).getAncestorRoots head
          startRoot =
        Except.ok (chain ++ root :: later))
    (realized : AcceptedRealizedRecent (stateOf (fun _ => anchor) (run.cfg n) u)
        (chain ++ [root]))
    (realizedHead : AcceptedRealizedHead (stateOf (fun _ => anchor) (run.cfg n) u)
        config head (chain ++ [root]))
    (startCovers : HonestHeadsCoverOnRun run startRoot (timeOf run.lbl n) (time + 1))
    (reads : NearJustifiedReadsSourceOnRun run block.parentRoot parent n time checkpoint
        (computeEpochAtSlot preset slot))
    (exits : ReceiverWindowExitsNearOnRun run (computeEpochAtSlot preset parent.slot) source first
        (timeOf run.lbl n) time)
    (late : LateDutyMajorityOnRun run (computeEpochAtSlot preset parent.slot) (timeOf run.lbl n)
        time)
    (room : Fork.glamsterdam ≤ fork → AnchorRegistryRoom preset anchorState horizon)
    (weights : Fork.glamsterdam ≤ fork → config.HeadWeightsFit preset (2 * 10 ^ 17))
    (supply : Fork.glamsterdam ≤ fork → CheckpointHeadWeightCeilingOnRun run (2 * 10 ^ 17) time) :
    RootViableOnRun run root (timeOf run.lbl n) time ∨
        HonestCollisionOnRun run time ∨
          HistoricalDirectSafetyEvidenceOnRun run pre time ∨
            CrossStoreJustifiedEvidenceOnRun run pre time ∨
              HeldStateFinalityEvidenceOnRun run pre time := by
  have key := @Execution.rootViable_of_checked_call preset fork config checks sources anchorState
    anchorBlock assignment genesisTimeMs _ (toExecution h) _ Δ
    (by simpa only [synchronous_iff] using sync) slots minLookahead maxLookahead ring time
    (by simpa only [blocksAdmitted_toExecution] using admitted) half
    (by simpa only [validatedDutyVotes_toExecution] using votes) fits
    (by simpa only [prompt_toExecution] using prompt)
    (by simpa only [assignmentWindowAgreement_toExecution] using windows) n block
    (by simpa only [newlyActiveVotersInHeadWindow_toExecution, worldOf_time, toExecution_world]
      using newVoters)
    anchor anchored sound anchorSlot anchorBoundary (fun _ _ => rfl) u caller
    (by simpa only [worldOf_state, toExecution_world, worldOf_view, worldOf_time]
      using callerUpToDate)
    head root source slot first last beforeBlock parent parentParticipants boost maximum
    (by simpa only [worldOf_state, toExecution_world] using slotOk) begin beginOk
    (by simpa only [worldOf_time, toExecution_world] using timeEq)
    (by simpa only [worldOf_state, toExecution_world] using blockOk)
    (by simpa only [worldOf_state, toExecution_world] using parentOk) checkpoint
    (by simpa only [worldOf_state, toExecution_world] using sourceOk) boostOk firstOk lastOk
    beforeOk (by simpa only [worldOf_state, toExecution_world] using maximumOk)
    (by simpa only [worldOf_state, toExecution_world] using parentParticipantsOk) shift support
    discount adversary registry aligned increment
    (by simpa only [worldOf_state, toExecution_world] using supportOk)
    (by simpa only [worldOf_state, toExecution_world] using discountOk)
    (by simpa only [worldOf_state, toExecution_world] using adversaryOk) marginLt
    (by simpa only [worldOf_time, toExecution_world] using callerTime)
    (by simpa only [sourceWindowReadsAbove_toExecution] using sourceReads)
    (by simpa only [windowMarginDriftNear_toExecution] using drift) finish
    (by simpa only [worldOf_state, toExecution_world] using reserve) x reference m
    (by simpa only [worldOf_time, toExecution_world] using referenceTime)
    (by simpa only [worldOf_state, toExecution_world, worldOf_view, worldOf_time]
      using referenceUpToDate)
    referenceSlot (by simpa only [worldOf_state, toExecution_world] using referenceSlotOk) finishOk
    horizon (by simpa only [honestStoreEpochsBounded_toExecution] using bounded)
    (by simpa only [heldBlockStateRootsNonzero_toExecution] using roots)
    (by simpa only [honestCountedStatesUnslashed_toExecution] using unslashed)
    (by simpa only [checkpointStakeCeiling_toExecution] using ceiling) scoreFits parameters g
    genesis pre (by simpa only [heldStatesBeforeUpgrade_toExecution] using heldEarly)
    (by simpa only [heldRunStakeFloor_toExecution] using enough)
    (by simpa only [heldTerminalStakeFloor_toExecution] using terminal)
    (by simpa only [worldOf_state, toExecution_world] using headDescends) historical callerEpoch
    historicalEpoch epochStart epochStartTime
    (by simpa only [worldOf_state, toExecution_world] using historicalBelow)
    (by simpa only [worldOf_state, toExecution_world] using callerEpochOk)
    (by simpa only [worldOf_state, toExecution_world] using historicalEpochOk) near epochStartOk
    epochStartTimeOk
    (by simpa only [honestHeadsCover_toExecution, worldOf_time, toExecution_world]
      using historyCovers)
    (by simpa only [anchorParentAbsent_toExecution] using absent)
    (by simpa only [honestHeadsCover_toExecution, worldOf_time, toExecution_world]
      using parentCovers)
    fit anchorEpoch margin anchorEpochOk (by simpa only [justifiedPinned_toExecution] using pinned)
    anchorHeader anchorZero delay
    (by simpa only [byzantineCountedStake_toExecution] using byzantine)
    (by simpa only [targetIncluded_toExecution] using included)
    (by simpa only [quorumDriftWithin_toExecution] using quorumDrift) anchorGenesis
    incrementPositive fcr headOfCall startRoot chain later
    (by simpa only [worldOf_state, toExecution_world] using headOk) headEq
    (by simpa only [callCheckpointInputs_toExecution] using inputs)
    (by simpa only [worldOf_state, toExecution_world] using walked)
    (by simpa only [worldOf_state, toExecution_world] using realized)
    (by simpa only [worldOf_state, toExecution_world] using realizedHead)
    (by simpa only [honestHeadsCover_toExecution, worldOf_time, toExecution_world]
      using startCovers)
    (by simpa only [nearJustifiedReadsSource_toExecution] using reads)
    (by simpa only [receiverWindowExitsNear_toExecution, worldOf_time, toExecution_world]
      using exits)
    (by simpa only [lateDutyMajority_toExecution, worldOf_time, toExecution_world] using late) room
    weights (by simpa only [checkpointHeadWeightCeiling_toExecution] using supply)
  simpa only [heldStateFinalityEvidence_toExecution, crossStoreJustifiedEvidence_toExecution,
    historicalDirectSafetyEvidence_toExecution, honestCollision_toExecution, rootViable_toExecution,
    worldOf_time, toExecution_world] using key

/-- A guarded historical margin keeps the block on every honest head chain until the horizon.

It holds over runs of the rsts framework, through the map.

The original is `Execution.honestHeadsCover_of_byzantine_bound`. -/
theorem honestHeadsCover_of_byzantine_bound_of_run
    {preset : Preset} {fork : Fork} {config : Config} {checks : SignatureChecks}
    {sources : BlockSources preset fork} {anchorState : BeaconState preset fork}
    {anchorBlock : BeaconBlock preset fork} {assignment : Assignment preset}
    {genesisTimeMs : UInt64} {anchor : Store preset fork}
    {run : Framework.RealStsMulticastMultisetLog.Exec
      (honestNode config checks sources anchorState anchorBlock assignment genesisTimeMs anchor)}
    (h : Simulable run) [DecidablePred (· ∈ honestOf run)] {Δ : ℕ}
    (sync : ViewSynchrony run 0 Δ) (slots : 0 < config.SLOT_DURATION_MS)
    (minLookahead : 1 ≤ UInt64.toNat preset.MIN_SEED_LOOKAHEAD)
    (maxLookahead : 1 ≤ UInt64.toNat preset.MAX_SEED_LOOKAHEAD)
    (ring : UInt64.toNat preset.MIN_SEED_LOOKAHEAD + 3 <
        UInt64.toNat preset.EPOCHS_PER_HISTORICAL_VECTOR)
    (preGloas : fork < Fork.glamsterdam) {time : ℕ} (admitted : BlocksAdmittedOnRun run 0 Δ time)
    (half : 2 * config.CONFIRMATION_BYZANTINE_THRESHOLD.toNat ≤ 100)
    (votes : ValidatedDutyVotesOnRun run time) (fits : DelayFits fork config genesisTimeMs Δ)
    (prompt : PromptOnRun run time) (windows : AssignmentWindowAgreementOnRun run time) {n : ℕ}
    {block : BeaconBlock preset fork}
    (newVoters : NewlyActiveVotersInHeadWindowOnRun run block.parentRoot (timeOf run.lbl n) time)
    (anchored : getForkchoiceStore config anchorState anchorBlock = Except.ok anchor)
    (sound : Invariant anchorState) (anchorSlot : anchorBlock.slot = anchorState.slot)
    (anchorBoundary : isStartSlotAtEpoch preset anchorBlock.slot = Except.ok true)
    {u : ValidatorIndex} (caller : u ∈ honestOf run)
    (callerUpToDate : UpToDate config checks sources (timeOf run.lbl n) (viewOf (run.cfg n) u)
        (stateOf (fun _ => anchor) (run.cfg n) u))
    {head : Root} {root : Root} {source : BeaconState preset fork} {slot : Slot} {first : Slot}
    {last : Slot} {beforeBlock : Slot} {parent : BeaconBlock preset fork}
    {parentParticipants : Std.TreeSet ValidatorIndex compare} {boost : Gwei} {maximum : Gwei}
    (headNode : ∃ (node : ForkChoiceNode),
        Store.getHead config (stateOf (fun _ => anchor) (run.cfg n) u) =
            Except.ok node ∧
          node.root = head)
    (slotOk : Store.getCurrentSlot config
          (stateOf (fun _ => anchor) (run.cfg n) u) =
        Except.ok slot)
    {begin : UInt64} (beginOk : computeTimeAtSlotMs config genesisTimeMs slot = Except.ok begin)
    (timeEq : timeOf run.lbl n = begin.toNat)
    (blockOk : (stateOf (fun _ => anchor) (run.cfg n) u).block root =
        Except.ok block)
    (parentOk : (stateOf (fun _ => anchor) (run.cfg n) u).block block.parentRoot =
        Except.ok parent)
    {checkpoint : Checkpoint}
    (sourceOk : (stateOf (fun _ => anchor) (run.cfg n) u).checkpointState
          checkpoint =
        Except.ok source)
    (boostOk : computeProposerScore config source = Except.ok boost)
    (firstOk : addChecked parent.slot 1 = Except.ok first)
    (lastOk : subChecked slot 1 = Except.ok last)
    (beforeOk : subChecked block.slot 1 = Except.ok beforeBlock)
    (maximumOk : (stateOf (fun _ => anchor) (run.cfg n)
              u).computeCommitteeWeightBetweenSlots
          head source first last =
        Except.ok maximum)
    (parentParticipantsOk : (stateOf (fun _ => anchor) (run.cfg n) u).getCommitteesBetweenSlots
          head first beforeBlock =
        Except.ok parentParticipants)
    {shift : ℕ} {support : Gwei} {discount : Gwei} {adversary : Gwei}
    (registry : source.RegistryWithinLimit) (aligned : EffectiveBalancesAligned source)
    (increment : UInt64.toNat preset.EFFECTIVE_BALANCE_INCREMENT % 100 = 0)
    (supportOk : (stateOf (fun _ => anchor) (run.cfg n) u).scoreFromTally
          ((stateOf (fun _ => anchor) (run.cfg n) u).tallyVotes source)
          { root := root : ForkChoiceNode } =
        Except.ok support)
    (discountOk : Store.computeEmptySlotSupportDiscount config
          (stateOf (fun _ => anchor) (run.cfg n) u) head source root =
        Except.ok discount)
    (adversaryOk : Store.getAdversarialWeight config
          (stateOf (fun _ => anchor) (run.cfg n) u) head source root =
        Except.ok adversary)
    (margin : UInt64.toNat maximum + UInt64.toNat boost + 2 * UInt64.toNat adversary + shift <
        UInt64.toNat discount + 2 * UInt64.toNat support)
    (callerTime : timeOf run.lbl n ≤ time)
    (sourceReads : SourceWindowReadsAboveOnRun run block.parentRoot parent n time source)
    (drift : WindowMarginDriftNearOnRun run block.parentRoot parent n time checkpoint source shift)
    {finish : Slot}
    (reserve : SourceWindowReserve (config := config) (J := honestOf run)
        (stateOf (fun _ => anchor) (run.cfg n) u) head source first
        finish)
    {x : ValidatorIndex} (reference : x ∈ honestOf run) {m : ℕ}
    (referenceTime : time ≤ timeOf run.lbl m)
    (referenceUpToDate : UpToDate config checks sources (timeOf run.lbl m) (viewOf (run.cfg m) x)
        (stateOf (fun _ => anchor) (run.cfg m) x))
    {referenceSlot : Slot}
    (referenceSlotOk : Store.getCurrentSlot config
          (stateOf (fun _ => anchor) (run.cfg m) x) =
        Except.ok referenceSlot)
    (finishOk : subChecked referenceSlot 1 = Except.ok finish) {horizon : Epoch}
    (bounded : HonestStoreEpochsBoundedOnRun run horizon time)
    (roots : HeldBlockStateRootsNonzeroOnRun run time)
    (unslashed : HonestCountedStatesUnslashedOnRun run time)
    (ceiling : CheckpointStakeCeilingOnRun run (2 * 10 ^ 17) time)
    (scoreFits : config.ProposerScoreFits preset (2 * 10 ^ 17))
    (parameters : DirectSafety.Parameters preset) {g : ForkedBeaconState preset}
    (genesis : Genesis config checks g)
    (pre : Run config checks g { fork := fork, state := anchorState })
    (heldEarly : HeldStatesBeforeUpgradeOnRun run time)
    (enough : HeldRunStakeFloorOnRun run pre horizon time)
    (terminal : HeldTerminalStakeFloorOnRun run horizon time)
    (headDescends : (stateOf (fun _ => anchor) (run.cfg n) u).isAncestor
          { root := head : ForkChoiceNode } { root := root : ForkChoiceNode } =
        Except.ok true)
    {historical : Root} {callerEpoch : Epoch} {historicalEpoch : Epoch} {epochStart : Slot}
    {epochStartTime : UInt64}
    (historicalBelow : (stateOf (fun _ => anchor) (run.cfg n) u).isAncestor
          { root := block.parentRoot : ForkChoiceNode }
          { root := historical : ForkChoiceNode } =
        Except.ok true)
    (callerEpochOk : Store.getCurrentStoreEpoch config
          (stateOf (fun _ => anchor) (run.cfg n) u) =
        Except.ok callerEpoch)
    (historicalEpochOk : (stateOf (fun _ => anchor) (run.cfg n) u).getBlockEpoch
          historical =
        Except.ok historicalEpoch)
    (near : UInt64.toNat callerEpoch ≤ UInt64.toNat historicalEpoch + 1)
    (epochStartOk : computeStartSlotAtEpoch preset callerEpoch = Except.ok epochStart)
    (epochStartTimeOk : computeTimeAtSlotMs config genesisTimeMs epochStart = Except.ok
      epochStartTime)
    (historyCovers : HonestHeadsCoverOnRun run historical epochStartTime.toNat (timeOf run.lbl n))
    (absent : AnchorParentAbsentOnRun run time)
    (parentCovers : HonestHeadsCoverOnRun run block.parentRoot (timeOf run.lbl n) (time + 1))
    (fit : config.CommitteeWindowsFit preset)
    (consistent : EarlyJustifiedConsistentOnRun run root callerEpoch (timeOf run.lbl n) time)
    (leaf : RootKeepsViableLeafOnRun run root (timeOf run.lbl n) time)
    (anchorHeader : anchorState.latestBlockHeader.slot = anchorBlock.slot ∧
        anchorState.latestBlockHeader.proposerIndex = anchorBlock.proposerIndex ∧
          anchorState.latestBlockHeader.parentRoot = anchorBlock.parentRoot ∧
            SszType.hashTreeRoot anchorBlock.body =
              Except.ok anchorState.latestBlockHeader.bodyRoot)
    (anchorZero : anchorState.latestBlockHeader.stateRoot = Vector.replicate 32 0)
    (delay : preset.InclusionDelayPositive)
    (byzantine : ByzantineCountedStakeOnRun run callerEpoch (timeOf run.lbl n) time)
    (reads : NearJustifiedReadsSourceOnRun run block.parentRoot parent n time checkpoint
        callerEpoch)
    (exits : ReceiverWindowExitsNearOnRun run (computeEpochAtSlot preset parent.slot) source first
        (timeOf run.lbl n) time)
    (late : LateDutyMajorityOnRun run (computeEpochAtSlot preset parent.slot) (timeOf run.lbl n)
        time) : HonestHeadsCoverOnRun run root (timeOf run.lbl n) (time + 1) ∨
        HonestCollisionOnRun run time ∨ HistoricalDirectSafetyEvidenceOnRun run pre time := by
  have key := @Execution.honestHeadsCover_of_byzantine_bound preset fork config checks sources
    anchorState anchorBlock assignment genesisTimeMs _ (toExecution h) _ Δ
    (by simpa only [synchronous_iff] using sync) slots minLookahead maxLookahead ring preGloas time
    (by simpa only [blocksAdmitted_toExecution] using admitted) half
    (by simpa only [validatedDutyVotes_toExecution] using votes) fits
    (by simpa only [prompt_toExecution] using prompt)
    (by simpa only [assignmentWindowAgreement_toExecution] using windows) n block
    (by simpa only [newlyActiveVotersInHeadWindow_toExecution, worldOf_time, toExecution_world]
      using newVoters)
    anchor anchored sound anchorSlot anchorBoundary (fun _ _ => rfl) u caller
    (by simpa only [worldOf_state, toExecution_world, worldOf_view, worldOf_time]
      using callerUpToDate)
    head root source slot first last beforeBlock parent parentParticipants boost maximum
    (by simpa only [worldOf_state, toExecution_world] using headNode)
    (by simpa only [worldOf_state, toExecution_world] using slotOk) begin beginOk
    (by simpa only [worldOf_time, toExecution_world] using timeEq)
    (by simpa only [worldOf_state, toExecution_world] using blockOk)
    (by simpa only [worldOf_state, toExecution_world] using parentOk) checkpoint
    (by simpa only [worldOf_state, toExecution_world] using sourceOk) boostOk firstOk lastOk
    beforeOk (by simpa only [worldOf_state, toExecution_world] using maximumOk)
    (by simpa only [worldOf_state, toExecution_world] using parentParticipantsOk) shift support
    discount adversary registry aligned increment
    (by simpa only [worldOf_state, toExecution_world] using supportOk)
    (by simpa only [worldOf_state, toExecution_world] using discountOk)
    (by simpa only [worldOf_state, toExecution_world] using adversaryOk) margin
    (by simpa only [worldOf_time, toExecution_world] using callerTime)
    (by simpa only [sourceWindowReadsAbove_toExecution] using sourceReads)
    (by simpa only [windowMarginDriftNear_toExecution] using drift) finish
    (by simpa only [worldOf_state, toExecution_world] using reserve) x reference m
    (by simpa only [worldOf_time, toExecution_world] using referenceTime)
    (by simpa only [worldOf_state, toExecution_world, worldOf_view, worldOf_time]
      using referenceUpToDate)
    referenceSlot (by simpa only [worldOf_state, toExecution_world] using referenceSlotOk) finishOk
    horizon (by simpa only [honestStoreEpochsBounded_toExecution] using bounded)
    (by simpa only [heldBlockStateRootsNonzero_toExecution] using roots)
    (by simpa only [honestCountedStatesUnslashed_toExecution] using unslashed)
    (by simpa only [checkpointStakeCeiling_toExecution] using ceiling) scoreFits parameters g
    genesis pre (by simpa only [heldStatesBeforeUpgrade_toExecution] using heldEarly)
    (by simpa only [heldRunStakeFloor_toExecution] using enough)
    (by simpa only [heldTerminalStakeFloor_toExecution] using terminal)
    (by simpa only [worldOf_state, toExecution_world] using headDescends) historical callerEpoch
    historicalEpoch epochStart epochStartTime
    (by simpa only [worldOf_state, toExecution_world] using historicalBelow)
    (by simpa only [worldOf_state, toExecution_world] using callerEpochOk)
    (by simpa only [worldOf_state, toExecution_world] using historicalEpochOk) near epochStartOk
    epochStartTimeOk
    (by simpa only [honestHeadsCover_toExecution, worldOf_time, toExecution_world]
      using historyCovers)
    (by simpa only [anchorParentAbsent_toExecution] using absent)
    (by simpa only [honestHeadsCover_toExecution, worldOf_time, toExecution_world]
      using parentCovers)
    fit
    (by simpa only [earlyJustifiedConsistent_toExecution, worldOf_time, toExecution_world]
      using consistent)
    (by simpa only [rootKeepsViableLeaf_toExecution, worldOf_time, toExecution_world] using leaf)
    anchorHeader anchorZero delay
    (by simpa only [byzantineCountedStake_toExecution, worldOf_time, toExecution_world]
      using byzantine)
    (by simpa only [nearJustifiedReadsSource_toExecution] using reads)
    (by simpa only [receiverWindowExitsNear_toExecution, worldOf_time, toExecution_world]
      using exits)
    (by simpa only [lateDutyMajority_toExecution, worldOf_time, toExecution_world] using late)
  simpa only [historicalDirectSafetyEvidence_toExecution, honestCollision_toExecution,
    honestHeadsCover_toExecution, worldOf_time, toExecution_world] using key

/-- A guarded historical margin keeps the block on every honest head chain until the horizon.

It holds over runs of the rsts framework, through the map.

The original is `Execution.honestHeadsCover_of_historical_anchor`. -/
theorem honestHeadsCover_of_historical_anchor_of_run
    {preset : Preset} {fork : Fork} {config : Config} {checks : SignatureChecks}
    {sources : BlockSources preset fork} {anchorState : BeaconState preset fork}
    {anchorBlock : BeaconBlock preset fork} {assignment : Assignment preset}
    {genesisTimeMs : UInt64} {anchor : Store preset fork}
    {run : Framework.RealStsMulticastMultisetLog.Exec
      (honestNode config checks sources anchorState anchorBlock assignment genesisTimeMs anchor)}
    (h : Simulable run) [DecidablePred (· ∈ honestOf run)] {Δ : ℕ}
    (sync : ViewSynchrony run 0 Δ) (slots : 0 < config.SLOT_DURATION_MS)
    (minLookahead : 1 ≤ UInt64.toNat preset.MIN_SEED_LOOKAHEAD)
    (maxLookahead : 1 ≤ UInt64.toNat preset.MAX_SEED_LOOKAHEAD)
    (ring : UInt64.toNat preset.MIN_SEED_LOOKAHEAD + 3 <
        UInt64.toNat preset.EPOCHS_PER_HISTORICAL_VECTOR)
    (preGloas : fork < Fork.glamsterdam) {time : ℕ} (admitted : BlocksAdmittedOnRun run 0 Δ time)
    (half : 2 * config.CONFIRMATION_BYZANTINE_THRESHOLD.toNat ≤ 100)
    (votes : ValidatedDutyVotesOnRun run time) (fits : DelayFits fork config genesisTimeMs Δ)
    (prompt : PromptOnRun run time) (windows : AssignmentWindowAgreementOnRun run time) {n : ℕ}
    {block : BeaconBlock preset fork}
    (newVoters : NewlyActiveVotersInHeadWindowOnRun run block.parentRoot (timeOf run.lbl n) time)
    (anchored : getForkchoiceStore config anchorState anchorBlock = Except.ok anchor)
    (sound : Invariant anchorState) (anchorSlot : anchorBlock.slot = anchorState.slot)
    (anchorBoundary : isStartSlotAtEpoch preset anchorBlock.slot = Except.ok true)
    {u : ValidatorIndex} (caller : u ∈ honestOf run)
    (callerUpToDate : UpToDate config checks sources (timeOf run.lbl n) (viewOf (run.cfg n) u)
        (stateOf (fun _ => anchor) (run.cfg n) u))
    {head : Root} {root : Root} {source : BeaconState preset fork} {slot : Slot} {first : Slot}
    {last : Slot} {beforeBlock : Slot} {parent : BeaconBlock preset fork}
    {parentParticipants : Std.TreeSet ValidatorIndex compare} {boost : Gwei} {maximum : Gwei}
    (headNode : ∃ (node : ForkChoiceNode),
        Store.getHead config (stateOf (fun _ => anchor) (run.cfg n) u) =
            Except.ok node ∧
          node.root = head)
    (slotOk : Store.getCurrentSlot config
          (stateOf (fun _ => anchor) (run.cfg n) u) =
        Except.ok slot)
    {begin : UInt64} (beginOk : computeTimeAtSlotMs config genesisTimeMs slot = Except.ok begin)
    (timeEq : timeOf run.lbl n = begin.toNat)
    (blockOk : (stateOf (fun _ => anchor) (run.cfg n) u).block root =
        Except.ok block)
    (parentOk : (stateOf (fun _ => anchor) (run.cfg n) u).block block.parentRoot =
        Except.ok parent)
    {checkpoint : Checkpoint}
    (sourceOk : (stateOf (fun _ => anchor) (run.cfg n) u).checkpointState
          checkpoint =
        Except.ok source)
    (boostOk : computeProposerScore config source = Except.ok boost)
    (firstOk : addChecked parent.slot 1 = Except.ok first)
    (lastOk : subChecked slot 1 = Except.ok last)
    (beforeOk : subChecked block.slot 1 = Except.ok beforeBlock)
    (maximumOk : (stateOf (fun _ => anchor) (run.cfg n)
              u).computeCommitteeWeightBetweenSlots
          head source first last =
        Except.ok maximum)
    (parentParticipantsOk : (stateOf (fun _ => anchor) (run.cfg n) u).getCommitteesBetweenSlots
          head first beforeBlock =
        Except.ok parentParticipants)
    {shift : ℕ} {support : Gwei} {discount : Gwei} {adversary : Gwei}
    (registry : source.RegistryWithinLimit) (aligned : EffectiveBalancesAligned source)
    (increment : UInt64.toNat preset.EFFECTIVE_BALANCE_INCREMENT % 100 = 0)
    (supportOk : (stateOf (fun _ => anchor) (run.cfg n) u).scoreFromTally
          ((stateOf (fun _ => anchor) (run.cfg n) u).tallyVotes source)
          { root := root : ForkChoiceNode } =
        Except.ok support)
    (discountOk : Store.computeEmptySlotSupportDiscount config
          (stateOf (fun _ => anchor) (run.cfg n) u) head source root =
        Except.ok discount)
    (adversaryOk : Store.getAdversarialWeight config
          (stateOf (fun _ => anchor) (run.cfg n) u) head source root =
        Except.ok adversary)
    (margin : UInt64.toNat maximum + UInt64.toNat boost + 2 * UInt64.toNat adversary + shift <
        UInt64.toNat discount + 2 * UInt64.toNat support)
    (callerTime : timeOf run.lbl n ≤ time)
    (sourceReads : SourceWindowReadsAboveOnRun run block.parentRoot parent n time source)
    (drift : WindowMarginDriftNearOnRun run block.parentRoot parent n time checkpoint source shift)
    {finish : Slot}
    (reserve : SourceWindowReserve (config := config) (J := honestOf run)
        (stateOf (fun _ => anchor) (run.cfg n) u) head source first
        finish)
    {x : ValidatorIndex} (reference : x ∈ honestOf run) {m : ℕ}
    (referenceTime : time ≤ timeOf run.lbl m)
    (referenceUpToDate : UpToDate config checks sources (timeOf run.lbl m) (viewOf (run.cfg m) x)
        (stateOf (fun _ => anchor) (run.cfg m) x))
    {referenceSlot : Slot}
    (referenceSlotOk : Store.getCurrentSlot config
          (stateOf (fun _ => anchor) (run.cfg m) x) =
        Except.ok referenceSlot)
    (finishOk : subChecked referenceSlot 1 = Except.ok finish) {horizon : Epoch}
    (bounded : HonestStoreEpochsBoundedOnRun run horizon time)
    (roots : HeldBlockStateRootsNonzeroOnRun run time)
    (unslashed : HonestCountedStatesUnslashedOnRun run time)
    (ceiling : CheckpointStakeCeilingOnRun run (2 * 10 ^ 17) time)
    (scoreFits : config.ProposerScoreFits preset (2 * 10 ^ 17))
    (parameters : DirectSafety.Parameters preset) {g : ForkedBeaconState preset}
    (genesis : Genesis config checks g)
    (pre : Run config checks g { fork := fork, state := anchorState })
    (heldEarly : HeldStatesBeforeUpgradeOnRun run time)
    (enough : HeldRunStakeFloorOnRun run pre horizon time)
    (terminal : HeldTerminalStakeFloorOnRun run horizon time)
    (headDescends : (stateOf (fun _ => anchor) (run.cfg n) u).isAncestor
          { root := head : ForkChoiceNode } { root := root : ForkChoiceNode } =
        Except.ok true)
    {historical : Root} {callerEpoch : Epoch} {historicalEpoch : Epoch} {epochStart : Slot}
    {epochStartTime : UInt64}
    (historicalBelow : (stateOf (fun _ => anchor) (run.cfg n) u).isAncestor
          { root := block.parentRoot : ForkChoiceNode }
          { root := historical : ForkChoiceNode } =
        Except.ok true)
    (callerEpochOk : Store.getCurrentStoreEpoch config
          (stateOf (fun _ => anchor) (run.cfg n) u) =
        Except.ok callerEpoch)
    (historicalEpochOk : (stateOf (fun _ => anchor) (run.cfg n) u).getBlockEpoch
          historical =
        Except.ok historicalEpoch)
    (near : UInt64.toNat callerEpoch ≤ UInt64.toNat historicalEpoch + 1)
    (epochStartOk : computeStartSlotAtEpoch preset callerEpoch = Except.ok epochStart)
    (epochStartTimeOk : computeTimeAtSlotMs config genesisTimeMs epochStart = Except.ok
      epochStartTime)
    (historyCovers : HonestHeadsCoverOnRun run historical epochStartTime.toNat (timeOf run.lbl n))
    (absent : AnchorParentAbsentOnRun run time)
    (parentCovers : HonestHeadsCoverOnRun run block.parentRoot (timeOf run.lbl n) (time + 1))
    (fit : config.CommitteeWindowsFit preset)
    (viable : RootViableOnRun run root (timeOf run.lbl n) time)
    (reads : NearJustifiedReadsSourceOnRun run block.parentRoot parent n time checkpoint
        (UInt64.ofNat (2 ^ 64 - 1)))
    (exits : ReceiverWindowExitsNearOnRun run (computeEpochAtSlot preset parent.slot) source first
        (timeOf run.lbl n) time)
    (late : LateDutyMajorityOnRun run (computeEpochAtSlot preset parent.slot) (timeOf run.lbl n)
        time) : HonestHeadsCoverOnRun run root (timeOf run.lbl n) (time + 1) ∨
        HonestCollisionOnRun run time ∨ HistoricalDirectSafetyEvidenceOnRun run pre time := by
  have key := @Execution.honestHeadsCover_of_historical_anchor preset fork config checks sources
    anchorState anchorBlock assignment genesisTimeMs _ (toExecution h) _ Δ
    (by simpa only [synchronous_iff] using sync) slots minLookahead maxLookahead ring preGloas time
    (by simpa only [blocksAdmitted_toExecution] using admitted) half
    (by simpa only [validatedDutyVotes_toExecution] using votes) fits
    (by simpa only [prompt_toExecution] using prompt)
    (by simpa only [assignmentWindowAgreement_toExecution] using windows) n block
    (by simpa only [newlyActiveVotersInHeadWindow_toExecution, worldOf_time, toExecution_world]
      using newVoters)
    anchor anchored sound anchorSlot anchorBoundary (fun _ _ => rfl) u caller
    (by simpa only [worldOf_state, toExecution_world, worldOf_view, worldOf_time]
      using callerUpToDate)
    head root source slot first last beforeBlock parent parentParticipants boost maximum
    (by simpa only [worldOf_state, toExecution_world] using headNode)
    (by simpa only [worldOf_state, toExecution_world] using slotOk) begin beginOk
    (by simpa only [worldOf_time, toExecution_world] using timeEq)
    (by simpa only [worldOf_state, toExecution_world] using blockOk)
    (by simpa only [worldOf_state, toExecution_world] using parentOk) checkpoint
    (by simpa only [worldOf_state, toExecution_world] using sourceOk) boostOk firstOk lastOk
    beforeOk (by simpa only [worldOf_state, toExecution_world] using maximumOk)
    (by simpa only [worldOf_state, toExecution_world] using parentParticipantsOk) shift support
    discount adversary registry aligned increment
    (by simpa only [worldOf_state, toExecution_world] using supportOk)
    (by simpa only [worldOf_state, toExecution_world] using discountOk)
    (by simpa only [worldOf_state, toExecution_world] using adversaryOk) margin
    (by simpa only [worldOf_time, toExecution_world] using callerTime)
    (by simpa only [sourceWindowReadsAbove_toExecution] using sourceReads)
    (by simpa only [windowMarginDriftNear_toExecution] using drift) finish
    (by simpa only [worldOf_state, toExecution_world] using reserve) x reference m
    (by simpa only [worldOf_time, toExecution_world] using referenceTime)
    (by simpa only [worldOf_state, toExecution_world, worldOf_view, worldOf_time]
      using referenceUpToDate)
    referenceSlot (by simpa only [worldOf_state, toExecution_world] using referenceSlotOk) finishOk
    horizon (by simpa only [honestStoreEpochsBounded_toExecution] using bounded)
    (by simpa only [heldBlockStateRootsNonzero_toExecution] using roots)
    (by simpa only [honestCountedStatesUnslashed_toExecution] using unslashed)
    (by simpa only [checkpointStakeCeiling_toExecution] using ceiling) scoreFits parameters g
    genesis pre (by simpa only [heldStatesBeforeUpgrade_toExecution] using heldEarly)
    (by simpa only [heldRunStakeFloor_toExecution] using enough)
    (by simpa only [heldTerminalStakeFloor_toExecution] using terminal)
    (by simpa only [worldOf_state, toExecution_world] using headDescends) historical callerEpoch
    historicalEpoch epochStart epochStartTime
    (by simpa only [worldOf_state, toExecution_world] using historicalBelow)
    (by simpa only [worldOf_state, toExecution_world] using callerEpochOk)
    (by simpa only [worldOf_state, toExecution_world] using historicalEpochOk) near epochStartOk
    epochStartTimeOk
    (by simpa only [honestHeadsCover_toExecution, worldOf_time, toExecution_world]
      using historyCovers)
    (by simpa only [anchorParentAbsent_toExecution] using absent)
    (by simpa only [honestHeadsCover_toExecution, worldOf_time, toExecution_world]
      using parentCovers)
    fit (by simpa only [rootViable_toExecution, worldOf_time, toExecution_world] using viable)
    (by simpa only [nearJustifiedReadsSource_toExecution] using reads)
    (by simpa only [receiverWindowExitsNear_toExecution, worldOf_time, toExecution_world]
      using exits)
    (by simpa only [lateDutyMajority_toExecution, worldOf_time, toExecution_world] using late)
  simpa only [historicalDirectSafetyEvidence_toExecution, honestCollision_toExecution,
    honestHeadsCover_toExecution, worldOf_time, toExecution_world] using key

/-- A guarded historical margin gives head ancestry, a block collision or direct-safety evidence.

It holds over runs of the rsts framework, through the map.

The original is `Execution.isAncestor_getHead_of_historical_anchor`. -/
theorem isAncestor_getHead_of_historical_anchor_of_run
    {preset : Preset} {fork : Fork} {config : Config} {checks : SignatureChecks}
    {sources : BlockSources preset fork} {anchorState : BeaconState preset fork}
    {anchorBlock : BeaconBlock preset fork} {assignment : Assignment preset}
    {genesisTimeMs : UInt64} {anchor : Store preset fork}
    {x : Framework.RealStsMulticastMultisetLog.Exec
      (honestNode config checks sources anchorState anchorBlock assignment genesisTimeMs anchor)}
    (h : Simulable x) [DecidablePred (· ∈ honestOf x)] {Δ : ℕ}
    (sync : ViewSynchrony x 0 Δ) (slots : 0 < config.SLOT_DURATION_MS)
    (positive : 0 < UInt64.toNat preset.SLOTS_PER_EPOCH)
    (minLookahead : 1 ≤ UInt64.toNat preset.MIN_SEED_LOOKAHEAD)
    (maxLookahead : 1 ≤ UInt64.toNat preset.MAX_SEED_LOOKAHEAD)
    (ring : UInt64.toNat preset.MIN_SEED_LOOKAHEAD + 3 <
        UInt64.toNat preset.EPOCHS_PER_HISTORICAL_VECTOR)
    (preGloas : fork < Fork.glamsterdam) {time : ℕ} (admitted : BlocksAdmittedOnRun x 0 Δ time)
    (half : 2 * config.CONFIRMATION_BYZANTINE_THRESHOLD.toNat ≤ 100)
    (votes : ValidatedDutyVotesOnRun x time) (fits : DelayFits fork config genesisTimeMs Δ)
    (prompt : PromptOnRun x time) (windows : AssignmentWindowAgreementOnRun x time) {n : ℕ}
    {block : BeaconBlock preset fork}
    (membership : VotersInHeadWindowOnRun x block.parentRoot (timeOf x.lbl n) time)
    (anchored : getForkchoiceStore config anchorState anchorBlock = Except.ok anchor)
    (sound : Invariant anchorState) (anchorSlot : anchorBlock.slot = anchorState.slot)
    (anchorBoundary : isStartSlotAtEpoch preset anchorBlock.slot = Except.ok true)
    {u : ValidatorIndex} (caller : u ∈ honestOf x)
    (callerUpToDate : UpToDate config checks sources (timeOf x.lbl n) (viewOf (x.cfg n) u)
        (stateOf (fun _ => anchor) (x.cfg n) u))
    {head : Root} {root : Root} {source : BeaconState preset fork} {slot : Slot} {first : Slot}
    {last : Slot} {beforeBlock : Slot} {parent : BeaconBlock preset fork}
    {parentParticipants : Std.TreeSet ValidatorIndex compare} {boost : Gwei} {maximum : Gwei}
    (headNode : ∃ (node : ForkChoiceNode),
        Store.getHead config (stateOf (fun _ => anchor) (x.cfg n) u) =
            Except.ok node ∧
          node.root = head)
    (slotOk : Store.getCurrentSlot config
          (stateOf (fun _ => anchor) (x.cfg n) u) =
        Except.ok slot)
    {begin : UInt64} (beginOk : computeTimeAtSlotMs config genesisTimeMs slot = Except.ok begin)
    (timeEq : timeOf x.lbl n = begin.toNat)
    (blockOk : (stateOf (fun _ => anchor) (x.cfg n) u).block root =
        Except.ok block)
    (parentOk : (stateOf (fun _ => anchor) (x.cfg n) u).block block.parentRoot =
        Except.ok parent)
    {checkpoint : Checkpoint}
    (sourceOk : (stateOf (fun _ => anchor) (x.cfg n) u).checkpointState
          checkpoint =
        Except.ok source)
    (boostOk : computeProposerScore config source = Except.ok boost)
    (firstOk : addChecked parent.slot 1 = Except.ok first)
    (lastOk : subChecked slot 1 = Except.ok last)
    (beforeOk : subChecked block.slot 1 = Except.ok beforeBlock)
    (maximumOk : (stateOf (fun _ => anchor) (x.cfg n)
              u).computeCommitteeWeightBetweenSlots
          head source first last =
        Except.ok maximum)
    (parentParticipantsOk : (stateOf (fun _ => anchor) (x.cfg n) u).getCommitteesBetweenSlots
          head first beforeBlock =
        Except.ok parentParticipants)
    {shift : ℕ} {support : Gwei} {discount : Gwei} {adversary : Gwei}
    (registry : source.RegistryWithinLimit) (aligned : EffectiveBalancesAligned source)
    (increment : UInt64.toNat preset.EFFECTIVE_BALANCE_INCREMENT % 100 = 0)
    (supportOk : (stateOf (fun _ => anchor) (x.cfg n) u).scoreFromTally
          ((stateOf (fun _ => anchor) (x.cfg n) u).tallyVotes source)
          { root := root : ForkChoiceNode } =
        Except.ok support)
    (discountOk : Store.computeEmptySlotSupportDiscount config
          (stateOf (fun _ => anchor) (x.cfg n) u) head source root =
        Except.ok discount)
    (adversaryOk : Store.getAdversarialWeight config
          (stateOf (fun _ => anchor) (x.cfg n) u) head source root =
        Except.ok adversary)
    (margin : UInt64.toNat maximum + UInt64.toNat boost + 2 * UInt64.toNat adversary + shift <
        UInt64.toNat discount + 2 * UInt64.toNat support)
    (callerTime : timeOf x.lbl n ≤ time)
    (sourceReads : SourceWindowReadsAboveOnRun x block.parentRoot parent n time source)
    (drift : WindowMarginDriftNearOnRun x block.parentRoot parent n time checkpoint source shift)
    {bound : Epoch}
    (reads : NearJustifiedReadsSourceOnRun x block.parentRoot parent n time checkpoint bound)
    {receiverLast : Slot}
    (reserve : SourceWindowReserve (config := config) (J := honestOf x)
        (stateOf (fun _ => anchor) (x.cfg n) u) head source first
        receiverLast)
    {horizon : Epoch} (bounded : HonestStoreEpochsBoundedOnRun x horizon time)
    (roots : HeldBlockStateRootsNonzeroOnRun x time)
    (unslashed : HonestCountedStatesUnslashedOnRun x time)
    (ceiling : CheckpointStakeCeilingOnRun x (2 * 10 ^ 17) time)
    (parameters : DirectSafety.Parameters preset) {g : ForkedBeaconState preset}
    (genesis : Genesis config checks g)
    (pre : Run config checks g { fork := fork, state := anchorState })
    (heldEarly : HeldStatesBeforeUpgradeOnRun x time)
    (enough : HeldRunStakeFloorOnRun x pre horizon time)
    (terminal : HeldTerminalStakeFloorOnRun x horizon time)
    (rootCovers : HonestHeadsCoverOnRun x root (timeOf x.lbl n) time)
    (headDescends : (stateOf (fun _ => anchor) (x.cfg n) u).isAncestor
          { root := head : ForkChoiceNode } { root := root : ForkChoiceNode } =
        Except.ok true)
    {historical : Root} {callerEpoch : Epoch} {historicalEpoch : Epoch} {epochStart : Slot}
    {epochStartTime : UInt64}
    (historicalBelow : (stateOf (fun _ => anchor) (x.cfg n) u).isAncestor
          { root := block.parentRoot : ForkChoiceNode }
          { root := historical : ForkChoiceNode } =
        Except.ok true)
    (callerEpochOk : Store.getCurrentStoreEpoch config
          (stateOf (fun _ => anchor) (x.cfg n) u) =
        Except.ok callerEpoch)
    (historicalEpochOk : (stateOf (fun _ => anchor) (x.cfg n) u).getBlockEpoch historical =
        Except.ok historicalEpoch)
    (near : UInt64.toNat callerEpoch ≤ UInt64.toNat historicalEpoch + 1)
    (epochStartOk : computeStartSlotAtEpoch preset callerEpoch = Except.ok epochStart)
    (epochStartTimeOk : computeTimeAtSlotMs config genesisTimeMs epochStart = Except.ok
      epochStartTime)
    (historyCovers : HonestHeadsCoverOnRun x historical epochStartTime.toNat (timeOf x.lbl n))
    {w : ValidatorIndex} (receiver : w ∈ honestOf x) {k : ℕ} (atTime : timeOf x.lbl k = time)
    (upToDate : UpToDate config checks sources (timeOf x.lbl k) (viewOf (x.cfg k) w)
        (stateOf (fun _ => anchor) (x.cfg k) w))
    (known : getElem? (valid :=
          fun (m : Std.TreeMap Root (BeaconBlock preset fork) compare) (a : Root) => a ∈ m)
          (stateOf (fun _ => anchor) (x.cfg k) w).blocks root =
        some block)
    (finality : ReceiverFinalityCoversOnRun x w k root block) {receiverHead : ForkChoiceNode}
    {state : BeaconState preset fork} {current : Slot} {receiverEpoch : Epoch} {score : Gwei}
    {window : Std.TreeSet ValidatorIndex compare}
    {participants : Std.TreeSet ValidatorIndex compare}
    (receiverHeadOk : Store.getHead config (stateOf (fun _ => anchor) (x.cfg k) w) =
        Except.ok receiverHead)
    (receiverParent : (stateOf (fun _ => anchor) (x.cfg k) w).isAncestor receiverHead
          { root := block.parentRoot : ForkChoiceNode } =
        Except.ok true)
    (stateOk : (stateOf (fun _ => anchor) (x.cfg k) w).checkpointState
          (stateOf (fun _ => anchor) (x.cfg k) w).justifiedCheckpoint =
        Except.ok state)
    (currentOk : Store.getCurrentSlot config
          (stateOf (fun _ => anchor) (x.cfg k) w) =
        Except.ok current)
    (receiverEpochOk : Store.getCurrentStoreEpoch config
          (stateOf (fun _ => anchor) (x.cfg k) w) =
        Except.ok receiverEpoch)
   
    (receiverNear : UInt64.toNat receiverEpoch ≤ UInt64.toNat
      (computeEpochAtSlot preset parent.slot) + 2)
    (receiverLastOk : subChecked current 1 = Except.ok receiverLast)
    (windowOk : (stateOf (fun _ => anchor) (x.cfg k) w).getCommitteesBetweenSlots
          receiverHead.root first receiverLast =
        Except.ok window)
    (scoreOk : computeProposerScore config state = Except.ok score)
    (participantsOk : (stateOf (fun _ => anchor) (x.cfg k) w).getCommitteesBetweenSlots
          receiverHead.root first beforeBlock =
        Except.ok participants)
    (exit : WindowExitBound (config := config)
        (stateOf (fun _ => anchor) (x.cfg k) w) source receiverHead.root
        first receiverLast)
    (absent : AnchorParentAbsentOnRun x time) {nodes : List ForkChoiceNode}
    (tree : Store.getFilteredNodeTree config
          (stateOf (fun _ => anchor) (x.cfg k) w) =
        Except.ok nodes)
    (route : (stateOf (fun _ => anchor) (x.cfg k) w).isAncestor
            {
              root :=
                (stateOf (fun _ => anchor) (x.cfg k)
                      w).justifiedCheckpoint.root :
              ForkChoiceNode }
            { root := root : ForkChoiceNode } =
          Except.ok true ∨
        { root := root : ForkChoiceNode } ∈ nodes ∧
          (stateOf (fun _ => anchor) (x.cfg k)
                  w).justifiedCheckpoint.epoch ≤
            bound) : ((stateOf (fun _ => anchor) (x.cfg k) w).isAncestor receiverHead
              { root := root : ForkChoiceNode } =
            Except.ok true ∨
          ∃ a ∈ honestOf x,
            ∃ b ∈ honestOf x,
              ∃ (i : ℕ) (j : ℕ),
                timeOf x.lbl i ≤ time ∧
                  timeOf x.lbl j ≤ time ∧
                    ∃ (r : Root) (evidence :
                      Root × BeaconBlock preset fork × BeaconBlock preset fork),
                      (stateOf (fun _ => anchor) (x.cfg i)
                              a).findBlockCollision
                          (stateOf (fun _ => anchor) (x.cfg j) b) [r] =
                        some evidence) ∨
        HistoricalDirectSafetyEvidenceOnRun x pre time := by
  have key := @Execution.isAncestor_getHead_of_historical_anchor preset fork config checks sources
    anchorState anchorBlock assignment genesisTimeMs _ (toExecution h) _ Δ
    (by simpa only [synchronous_iff] using sync) slots positive minLookahead maxLookahead ring
    preGloas time (by simpa only [blocksAdmitted_toExecution] using admitted) half
    (by simpa only [validatedDutyVotes_toExecution] using votes) fits
    (by simpa only [prompt_toExecution] using prompt)
    (by simpa only [assignmentWindowAgreement_toExecution] using windows) n block
    (by simpa only [votersInHeadWindow_toExecution, worldOf_time, toExecution_world]
      using membership)
    anchor anchored sound anchorSlot anchorBoundary (fun _ _ => rfl) u caller
    (by simpa only [worldOf_state, toExecution_world, worldOf_view, worldOf_time]
      using callerUpToDate)
    head root source slot first last beforeBlock parent parentParticipants boost maximum
    (by simpa only [worldOf_state, toExecution_world] using headNode)
    (by simpa only [worldOf_state, toExecution_world] using slotOk) begin beginOk
    (by simpa only [worldOf_time, toExecution_world] using timeEq)
    (by simpa only [worldOf_state, toExecution_world] using blockOk)
    (by simpa only [worldOf_state, toExecution_world] using parentOk) checkpoint
    (by simpa only [worldOf_state, toExecution_world] using sourceOk) boostOk firstOk lastOk
    beforeOk (by simpa only [worldOf_state, toExecution_world] using maximumOk)
    (by simpa only [worldOf_state, toExecution_world] using parentParticipantsOk) shift support
    discount adversary registry aligned increment
    (by simpa only [worldOf_state, toExecution_world] using supportOk)
    (by simpa only [worldOf_state, toExecution_world] using discountOk)
    (by simpa only [worldOf_state, toExecution_world] using adversaryOk) margin
    (by simpa only [worldOf_time, toExecution_world] using callerTime)
    (by simpa only [sourceWindowReadsAbove_toExecution] using sourceReads)
    (by simpa only [windowMarginDriftNear_toExecution] using drift) bound
    (by simpa only [nearJustifiedReadsSource_toExecution] using reads) receiverLast
    (by simpa only [worldOf_state, toExecution_world] using reserve) horizon
    (by simpa only [honestStoreEpochsBounded_toExecution] using bounded)
    (by simpa only [heldBlockStateRootsNonzero_toExecution] using roots)
    (by simpa only [honestCountedStatesUnslashed_toExecution] using unslashed)
    (by simpa only [checkpointStakeCeiling_toExecution] using ceiling) parameters g genesis pre
    (by simpa only [heldStatesBeforeUpgrade_toExecution] using heldEarly)
    (by simpa only [heldRunStakeFloor_toExecution] using enough)
    (by simpa only [heldTerminalStakeFloor_toExecution] using terminal)
    (by simpa only [honestHeadsCover_toExecution, worldOf_time, toExecution_world] using rootCovers)
    (by simpa only [worldOf_state, toExecution_world] using headDescends) historical callerEpoch
    historicalEpoch epochStart epochStartTime
    (by simpa only [worldOf_state, toExecution_world] using historicalBelow)
    (by simpa only [worldOf_state, toExecution_world] using callerEpochOk)
    (by simpa only [worldOf_state, toExecution_world] using historicalEpochOk) near epochStartOk
    epochStartTimeOk
    (by simpa only [honestHeadsCover_toExecution, worldOf_time, toExecution_world]
      using historyCovers)
    w receiver k (by simpa only [worldOf_time, toExecution_world] using atTime)
    (by simpa only [worldOf_state, toExecution_world, worldOf_view, worldOf_time] using upToDate)
    (by simpa only [worldOf_state, toExecution_world] using known)
    (by simpa only [receiverFinalityCovers_toExecution] using finality) receiverHead state current
    receiverEpoch score window participants
    (by simpa only [worldOf_state, toExecution_world] using receiverHeadOk)
    (by simpa only [worldOf_state, toExecution_world] using receiverParent)
    (by simpa only [worldOf_state, toExecution_world] using stateOk)
    (by simpa only [worldOf_state, toExecution_world] using currentOk)
    (by simpa only [worldOf_state, toExecution_world] using receiverEpochOk) receiverNear
    receiverLastOk (by simpa only [worldOf_state, toExecution_world] using windowOk) scoreOk
    (by simpa only [worldOf_state, toExecution_world] using participantsOk)
    (by simpa only [worldOf_state, toExecution_world] using exit)
    (by simpa only [anchorParentAbsent_toExecution] using absent) nodes
    (by simpa only [worldOf_state, toExecution_world] using tree)
    (by simpa only [worldOf_state, toExecution_world] using route)
  simpa only [historicalDirectSafetyEvidence_toExecution, worldOf_state, toExecution_world,
    worldOf_time] using key

/-- A caller's guarded margin for a block gives a receiver its own source surplus.

It holds over runs of the rsts framework, through the map.

The original is `Execution.source_surplus_or_historical_evidence`. -/
theorem source_surplus_or_historical_evidence_of_run
    {preset : Preset} {fork : Fork} {config : Config} {checks : SignatureChecks}
    {sources : BlockSources preset fork} {anchorState : BeaconState preset fork}
    {anchorBlock : BeaconBlock preset fork} {assignment : Assignment preset}
    {genesisTimeMs : UInt64} {anchor : Store preset fork}
    {x : Framework.RealStsMulticastMultisetLog.Exec
      (honestNode config checks sources anchorState anchorBlock assignment genesisTimeMs anchor)}
    (h : Simulable x) [DecidablePred (· ∈ honestOf x)] {Δ : ℕ}
    (sync : ViewSynchrony x 0 Δ) (slots : 0 < config.SLOT_DURATION_MS)
    (positive : 0 < UInt64.toNat preset.SLOTS_PER_EPOCH)
    (minLookahead : 1 ≤ UInt64.toNat preset.MIN_SEED_LOOKAHEAD)
    (maxLookahead : 1 ≤ UInt64.toNat preset.MAX_SEED_LOOKAHEAD)
    (ring : UInt64.toNat preset.MIN_SEED_LOOKAHEAD + 3 <
        UInt64.toNat preset.EPOCHS_PER_HISTORICAL_VECTOR)
    (preGloas : fork < Fork.glamsterdam) {time : ℕ} (admitted : BlocksAdmittedOnRun x 0 Δ time)
    (half : 2 * config.CONFIRMATION_BYZANTINE_THRESHOLD.toNat ≤ 100)
    (votes : ValidatedDutyVotesOnRun x time) (fits : DelayFits fork config genesisTimeMs Δ)
    (prompt : PromptOnRun x time) (windows : AssignmentWindowAgreementOnRun x time)
    (anchored : getForkchoiceStore config anchorState anchorBlock = Except.ok anchor)
    (sound : Invariant anchorState) (anchorSlot : anchorBlock.slot = anchorState.slot)
    (anchorBoundary : isStartSlotAtEpoch preset anchorBlock.slot = Except.ok true)
    {u : ValidatorIndex} (caller : u ∈ honestOf x) {n : ℕ}
    (callerUpToDate : UpToDate config checks sources (timeOf x.lbl n) (viewOf (x.cfg n) u)
        (stateOf (fun _ => anchor) (x.cfg n) u))
    {head : Root} {root : Root} {source : BeaconState preset fork} {slot : Slot} {first : Slot}
    {last : Slot} {beforeBlock : Slot} {block : BeaconBlock preset fork}
    {parent : BeaconBlock preset fork} {parentParticipants : Std.TreeSet ValidatorIndex compare}
    {boost : Gwei} {maximum : Gwei}
    (headNode : ∃ (node : ForkChoiceNode),
        Store.getHead config (stateOf (fun _ => anchor) (x.cfg n) u) =
            Except.ok node ∧
          node.root = head)
    (slotOk : Store.getCurrentSlot config
          (stateOf (fun _ => anchor) (x.cfg n) u) =
        Except.ok slot)
    {begin : UInt64} (beginOk : computeTimeAtSlotMs config genesisTimeMs slot = Except.ok begin)
    (timeEq : timeOf x.lbl n = begin.toNat)
    (blockOk : (stateOf (fun _ => anchor) (x.cfg n) u).block root =
        Except.ok block)
    (parentOk : (stateOf (fun _ => anchor) (x.cfg n) u).block block.parentRoot =
        Except.ok parent)
    {checkpoint : Checkpoint}
    (sourceOk : (stateOf (fun _ => anchor) (x.cfg n) u).checkpointState
          checkpoint =
        Except.ok source)
    (boostOk : computeProposerScore config source = Except.ok boost)
    (firstOk : addChecked parent.slot 1 = Except.ok first)
    (lastOk : subChecked slot 1 = Except.ok last)
    (beforeOk : subChecked block.slot 1 = Except.ok beforeBlock)
    (maximumOk : (stateOf (fun _ => anchor) (x.cfg n)
              u).computeCommitteeWeightBetweenSlots
          head source first last =
        Except.ok maximum)
    (parentParticipantsOk : (stateOf (fun _ => anchor) (x.cfg n) u).getCommitteesBetweenSlots
          head first beforeBlock =
        Except.ok parentParticipants)
    {shift : ℕ} {support : Gwei} {discount : Gwei} {adversary : Gwei}
    (registry : source.RegistryWithinLimit) (aligned : EffectiveBalancesAligned source)
    (increment : UInt64.toNat preset.EFFECTIVE_BALANCE_INCREMENT % 100 = 0)
    (supportOk : (stateOf (fun _ => anchor) (x.cfg n) u).scoreFromTally
          ((stateOf (fun _ => anchor) (x.cfg n) u).tallyVotes source)
          { root := root : ForkChoiceNode } =
        Except.ok support)
    (discountOk : Store.computeEmptySlotSupportDiscount config
          (stateOf (fun _ => anchor) (x.cfg n) u) head source root =
        Except.ok discount)
    (adversaryOk : Store.getAdversarialWeight config
          (stateOf (fun _ => anchor) (x.cfg n) u) head source root =
        Except.ok adversary)
    (margin : UInt64.toNat maximum + UInt64.toNat boost + 2 * UInt64.toNat adversary + shift <
        UInt64.toNat discount + 2 * UInt64.toNat support)
    (callerTime : timeOf x.lbl n ≤ time)
    (sourceReads : SourceWindowReadsAboveOnRun x block.parentRoot parent n time source)
    {receiverLast : Slot}
    (reserve : SourceWindowReserve (config := config) (J := honestOf x)
        (stateOf (fun _ => anchor) (x.cfg n) u) head source first
        receiverLast)
    {horizon : Epoch} (bounded : HonestStoreEpochsBoundedOnRun x horizon time)
    (roots : HeldBlockStateRootsNonzeroOnRun x time)
    (unslashed : HonestCountedStatesUnslashedOnRun x time)
    (ceiling : CheckpointStakeCeilingOnRun x (2 * 10 ^ 17) time)
    (parameters : DirectSafety.Parameters preset) {g : ForkedBeaconState preset}
    (genesis : Genesis config checks g)
    (pre : Run config checks g { fork := fork, state := anchorState })
    (heldEarly : HeldStatesBeforeUpgradeOnRun x time)
    (enough : HeldRunStakeFloorOnRun x pre horizon time)
    (terminal : HeldTerminalStakeFloorOnRun x horizon time)
    (rootCovers : HonestHeadsCoverOnRun x root (timeOf x.lbl n) time)
    (headDescends : (stateOf (fun _ => anchor) (x.cfg n) u).isAncestor
          { root := head : ForkChoiceNode } { root := root : ForkChoiceNode } =
        Except.ok true)
    {historical : Root} {callerEpoch : Epoch} {historicalEpoch : Epoch} {epochStart : Slot}
    {epochStartTime : UInt64}
    (historicalBelow : (stateOf (fun _ => anchor) (x.cfg n) u).isAncestor
          { root := block.parentRoot : ForkChoiceNode }
          { root := historical : ForkChoiceNode } =
        Except.ok true)
    (callerEpochOk : Store.getCurrentStoreEpoch config
          (stateOf (fun _ => anchor) (x.cfg n) u) =
        Except.ok callerEpoch)
    (historicalEpochOk : (stateOf (fun _ => anchor) (x.cfg n) u).getBlockEpoch historical =
        Except.ok historicalEpoch)
    (near : UInt64.toNat callerEpoch ≤ UInt64.toNat historicalEpoch + 1)
    (epochStartOk : computeStartSlotAtEpoch preset callerEpoch = Except.ok epochStart)
    (epochStartTimeOk : computeTimeAtSlotMs config genesisTimeMs epochStart = Except.ok
      epochStartTime)
    (historyCovers : HonestHeadsCoverOnRun x historical epochStartTime.toNat (timeOf x.lbl n))
    {w : ValidatorIndex} (receiver : w ∈ honestOf x) {k : ℕ} (atTime : timeOf x.lbl k = time)
    (upToDate : UpToDate config checks sources (timeOf x.lbl k) (viewOf (x.cfg k) w)
        (stateOf (fun _ => anchor) (x.cfg k) w))
    (known : getElem? (valid :=
          fun (m : Std.TreeMap Root (BeaconBlock preset fork) compare) (a : Root) => a ∈ m)
          (stateOf (fun _ => anchor) (x.cfg k) w).blocks root =
        some block)
    (finality : ReceiverFinalityCoversOnRun x w k root block) {receiverHead : ForkChoiceNode}
    {state : BeaconState preset fork} {current : Slot} {receiverEpoch : Epoch}
    {window : Std.TreeSet ValidatorIndex compare}
    {participants : Std.TreeSet ValidatorIndex compare}
    (receiverHeadOk : Store.getHead config (stateOf (fun _ => anchor) (x.cfg k) w) =
        Except.ok receiverHead)
    (receiverParent : (stateOf (fun _ => anchor) (x.cfg k) w).isAncestor receiverHead
          { root := block.parentRoot : ForkChoiceNode } =
        Except.ok true)
    (stateOk : (stateOf (fun _ => anchor) (x.cfg k) w).checkpointState
          (stateOf (fun _ => anchor) (x.cfg k) w).justifiedCheckpoint =
        Except.ok state)
    (currentOk : Store.getCurrentSlot config
          (stateOf (fun _ => anchor) (x.cfg k) w) =
        Except.ok current)
    (receiverEpochOk : Store.getCurrentStoreEpoch config
          (stateOf (fun _ => anchor) (x.cfg k) w) =
        Except.ok receiverEpoch)
   
    (receiverNear : UInt64.toNat receiverEpoch ≤ UInt64.toNat
      (computeEpochAtSlot preset parent.slot) + 2)
    (receiverLastOk : subChecked current 1 = Except.ok receiverLast)
    (windowOk : (stateOf (fun _ => anchor) (x.cfg k) w).getCommitteesBetweenSlots
          receiverHead.root first receiverLast =
        Except.ok window)
    (participantsOk : (stateOf (fun _ => anchor) (x.cfg k) w).getCommitteesBetweenSlots
          receiverHead.root first beforeBlock =
        Except.ok participants)
    (exit : WindowExitBound (config := config)
        (stateOf (fun _ => anchor) (x.cfg k) w) source receiverHead.root
        first receiverLast)
    (absent : AnchorParentAbsentOnRun x time) : (stateOf (fun _ => anchor) (x.cfg k) w).isAncestor
            {
              root :=
                (stateOf (fun _ => anchor) (x.cfg k)
                      w).justifiedCheckpoint.root :
              ForkChoiceNode }
            { root := root : ForkChoiceNode } =
          Except.ok true ∨
        (∃ (receiverMaximum : Gwei) (sourceMaximum : Gwei) (sourceScore : Gwei),
            (stateOf (fun _ => anchor) (x.cfg k)
                      w).computeCommitteeWeightBetweenSlots
                  receiverHead.root state first receiverLast =
                Except.ok receiverMaximum ∧
              (stateOf (fun _ => anchor) (x.cfg k)
                        w).computeCommitteeWeightBetweenSlots
                    receiverHead.root source first receiverLast =
                  Except.ok sourceMaximum ∧
                computeProposerScore config source = Except.ok sourceScore ∧
                  UInt64.toNat sourceMaximum + UInt64.toNat sourceScore + shift <
                    2 *
                        stake
                          (fun (v : ValidatorIndex) =>
                            if
                                Membership.mem (γ := Finset ValidatorIndex)
                                  (List.toFinset
                                    (List.map (fun (x : ValidatorIndex × Gwei) => x.1)
                                      (unslashedActiveBalances source)))
                                  v then
                              balanceAt source (UInt64.toNat v)
                            else 0)
                          ({v ∈
                              (stateOf (fun _ => anchor) (x.cfg k)
                                    w).supportersOf
                                source { root := root : ForkChoiceNode } |
                            v ∈ honestOf x}) +
                      stake
                        (fun (v : ValidatorIndex) =>
                          if
                              Membership.mem (γ := Finset ValidatorIndex)
                                (List.toFinset
                                  (List.map (fun (x : ValidatorIndex × Gwei) => x.1)
                                    (unslashedActiveBalances source)))
                                v then
                            balanceAt source (UInt64.toNat v)
                          else 0)
                        ({v ∈
                            (stateOf (fun _ => anchor) (x.cfg k)
                                  w).parentVotersOf
                              source participants block parent |
                          v ∈ honestOf x})) ∨
          HonestCollisionOnRun x time ∨ HistoricalDirectSafetyEvidenceOnRun x pre time := by
  have key := @Execution.source_surplus_or_historical_evidence preset fork config checks sources
    anchorState anchorBlock assignment genesisTimeMs _ (toExecution h) _ Δ
    (by simpa only [synchronous_iff] using sync) slots positive minLookahead maxLookahead ring
    preGloas time (by simpa only [blocksAdmitted_toExecution] using admitted) half
    (by simpa only [validatedDutyVotes_toExecution] using votes) fits
    (by simpa only [prompt_toExecution] using prompt)
    (by simpa only [assignmentWindowAgreement_toExecution] using windows) anchor anchored sound
    anchorSlot anchorBoundary (fun _ _ => rfl) u caller n
    (by simpa only [worldOf_state, toExecution_world, worldOf_view, worldOf_time]
      using callerUpToDate)
    head root source slot first last beforeBlock block parent parentParticipants boost maximum
    (by simpa only [worldOf_state, toExecution_world] using headNode)
    (by simpa only [worldOf_state, toExecution_world] using slotOk) begin beginOk
    (by simpa only [worldOf_time, toExecution_world] using timeEq)
    (by simpa only [worldOf_state, toExecution_world] using blockOk)
    (by simpa only [worldOf_state, toExecution_world] using parentOk) checkpoint
    (by simpa only [worldOf_state, toExecution_world] using sourceOk) boostOk firstOk lastOk
    beforeOk (by simpa only [worldOf_state, toExecution_world] using maximumOk)
    (by simpa only [worldOf_state, toExecution_world] using parentParticipantsOk) shift support
    discount adversary registry aligned increment
    (by simpa only [worldOf_state, toExecution_world] using supportOk)
    (by simpa only [worldOf_state, toExecution_world] using discountOk)
    (by simpa only [worldOf_state, toExecution_world] using adversaryOk) margin
    (by simpa only [worldOf_time, toExecution_world] using callerTime)
    (by simpa only [sourceWindowReadsAbove_toExecution] using sourceReads) receiverLast
    (by simpa only [worldOf_state, toExecution_world] using reserve) horizon
    (by simpa only [honestStoreEpochsBounded_toExecution] using bounded)
    (by simpa only [heldBlockStateRootsNonzero_toExecution] using roots)
    (by simpa only [honestCountedStatesUnslashed_toExecution] using unslashed)
    (by simpa only [checkpointStakeCeiling_toExecution] using ceiling) parameters g genesis pre
    (by simpa only [heldStatesBeforeUpgrade_toExecution] using heldEarly)
    (by simpa only [heldRunStakeFloor_toExecution] using enough)
    (by simpa only [heldTerminalStakeFloor_toExecution] using terminal)
    (by simpa only [honestHeadsCover_toExecution, worldOf_time, toExecution_world] using rootCovers)
    (by simpa only [worldOf_state, toExecution_world] using headDescends) historical callerEpoch
    historicalEpoch epochStart epochStartTime
    (by simpa only [worldOf_state, toExecution_world] using historicalBelow)
    (by simpa only [worldOf_state, toExecution_world] using callerEpochOk)
    (by simpa only [worldOf_state, toExecution_world] using historicalEpochOk) near epochStartOk
    epochStartTimeOk
    (by simpa only [honestHeadsCover_toExecution, worldOf_time, toExecution_world]
      using historyCovers)
    w receiver k (by simpa only [worldOf_time, toExecution_world] using atTime)
    (by simpa only [worldOf_state, toExecution_world, worldOf_view, worldOf_time] using upToDate)
    (by simpa only [worldOf_state, toExecution_world] using known)
    (by simpa only [receiverFinalityCovers_toExecution] using finality) receiverHead state current
    receiverEpoch window participants
    (by simpa only [worldOf_state, toExecution_world] using receiverHeadOk)
    (by simpa only [worldOf_state, toExecution_world] using receiverParent)
    (by simpa only [worldOf_state, toExecution_world] using stateOk)
    (by simpa only [worldOf_state, toExecution_world] using currentOk)
    (by simpa only [worldOf_state, toExecution_world] using receiverEpochOk) receiverNear
    receiverLastOk (by simpa only [worldOf_state, toExecution_world] using windowOk)
    (by simpa only [worldOf_state, toExecution_world] using participantsOk)
    (by simpa only [worldOf_state, toExecution_world] using exit)
    (by simpa only [anchorParentAbsent_toExecution] using absent)
  simpa only [historicalDirectSafetyEvidence_toExecution, honestCollision_toExecution,
    worldOf_state, toExecution_world] using key

/-- At a time `T`, the confirmed root of a call is in the filtered tree of an honest store.

It holds over runs of the rsts framework, through the map.

The original is `Execution.rootInFilteredTree_of_checked_or_evidence`. -/
theorem rootInFilteredTree_of_checked_or_evidence_of_run
    {preset : Preset} {fork : Fork} {config : Config} {checks : SignatureChecks}
    {sources : BlockSources preset fork} {anchorState : BeaconState preset fork}
    {anchorBlock : BeaconBlock preset fork} {assignment : Assignment preset}
    {genesisTimeMs : UInt64} {anchor : Store preset fork}
    {x : Framework.RealStsMulticastMultisetLog.Exec
      (honestNode config checks sources anchorState anchorBlock assignment genesisTimeMs anchor)}
    (h : Simulable x) [DecidablePred (· ∈ honestOf x)] {Δ : ℕ}
    {time : ℕ} {T : ℕ} {anchorEpoch : Epoch} {horizon : Epoch} {margin : ℕ}
    {g : ForkedBeaconState preset}
    (pre : Run config checks g { fork := fork, state := anchorState }) (sync : ViewSynchrony x 0 Δ)
    (slots : 0 < config.SLOT_DURATION_MS) (admitted : BlocksAdmittedOnRun x 0 Δ time)
    (fits : DelayFits fork config genesisTimeMs Δ) (prompt : PromptOnRun x time)
    (votes : ValidatedDutyVotesOnRun x time) (windows : AssignmentWindowAgreementOnRun x time)
    (fit : config.CommitteeWindowsFit preset)
    (ring : UInt64.toNat preset.MIN_SEED_LOOKAHEAD + 3 <
        UInt64.toNat preset.EPOCHS_PER_HISTORICAL_VECTOR)
    (anchorStore : getForkchoiceStore config anchorState anchorBlock = Except.ok anchor)
    (anchorSlot : anchorBlock.slot = anchorState.slot)
    (anchorBoundary : isStartSlotAtEpoch preset anchorBlock.slot = Except.ok true)
    (anchorOk : anchor.justifiedCheckpoint.epoch = anchorEpoch)
    (inHorizon : HonestStoreEpochsBoundedOnRun x horizon time)
    (room : Fork.glamsterdam ≤ fork → AnchorRegistryRoom preset anchorState horizon)
    (roots : HeldBlockStateRootsNonzeroOnRun x time) (anchorParent : AnchorParentAbsentOnRun x time)
    (pinned : JustifiedPinnedOnRun x anchorEpoch margin 0 time)
    (signed : JustifiedHonestlySignedOnRun x anchorEpoch 0 time)
    (drift : QuorumDriftWithinOnRun x horizon time)
    (unslashed : HonestCountedStatesUnslashedOnRun x time)
    (floor : HeldTerminalStakeFloorOnRun x horizon time)
    (anchorGenesis : secondsToMilliseconds anchorState.genesisTime = genesisTimeMs)
    (params : DirectSafety.Parameters preset) (genesis : Genesis config checks g)
    (upgrade : HeldStatesBeforeUpgradeOnRun x time)
    (enough : HeldRunStakeFloorOnRun x pre horizon time) (included : TargetIncludedOnRun x time)
    (ceiling : CheckpointStakeCeilingOnRun x (2 * 10 ^ 17) time)
    (scoreFits : config.ProposerScoreFits preset (2 * 10 ^ 17))
    (weights : Fork.glamsterdam ≤ fork → config.HeadWeightsFit preset (2 * 10 ^ 17))
    (supply : Fork.glamsterdam ≤ fork → CheckpointHeadWeightCeilingOnRun x (2 * 10 ^ 17) time)
    {u : ValidatorIndex} (caller : u ∈ honestOf x) {n : ℕ}
    (upToDate : UpToDate config checks sources (timeOf x.lbl n) (viewOf (x.cfg n) u)
        (stateOf (fun _ => anchor) (x.cfg n) u))
    (atSlot : ∃ (slot : Slot) (begin : UInt64),
        Store.getCurrentSlot config
              (stateOf (fun _ => anchor) (x.cfg n) u) =
            Except.ok slot ∧
          computeTimeAtSlotMs config genesisTimeMs slot = Except.ok begin ∧
            timeOf x.lbl n = begin.toNat)
    {fcr : FastConfirmationStore} {head : ForkChoiceNode} {start : Root} {root : Root}
    {chain : List Root} {later : List Root}
    (headOk : Store.getHead config (stateOf (fun _ => anchor) (x.cfg n) u) =
        Except.ok head)
    (inputs : CallCheckpointInputsOnRun x margin anchor.finalizedCheckpoint.root u n fcr head start
        root)
    (walk : (stateOf (fun _ => anchor) (x.cfg n) u).getAncestorRoots head.root
          start =
        Except.ok (chain ++ root :: later))
    (realized : AcceptedRealizedRecent (stateOf (fun _ => anchor) (x.cfg n) u)
        (chain ++ [root]))
    (realizedHead : AcceptedRealizedHead (stateOf (fun _ => anchor) (x.cfg n) u) config
        head.root (chain ++ [root]))
    (low : timeOf x.lbl n ≤ T) (high : T ≤ time)
    (startCovers : HonestHeadsCoverOnRun x start (timeOf x.lbl n) (time + 1))
    (covers : HonestHeadsCoverOnRun x root (timeOf x.lbl n) T) {w : ValidatorIndex}
    (receiver : w ∈ honestOf x) {k : ℕ} {nodes : List ForkChoiceNode} (atTime : timeOf x.lbl k = T)
    (ready : UpToDate config checks sources (timeOf x.lbl k) (viewOf (x.cfg k) w)
        (stateOf (fun _ => anchor) (x.cfg k) w))
    (tree : Store.getFilteredNodeTree config
          (stateOf (fun _ => anchor) (x.cfg k) w) =
        Except.ok nodes)
    (descends : (stateOf (fun _ => anchor) (x.cfg k) w).isAncestor { root := root }
          {
            root :=
              (stateOf (fun _ => anchor) (x.cfg k)
                    w).justifiedCheckpoint.root } =
        Except.ok true)
    (strict : root ≠
        (stateOf (fun _ => anchor) (x.cfg k) w).justifiedCheckpoint.root) :
    { root := root } ∈ nodes ∨
        HonestCollisionOnRun x time ∨
          HistoricalDirectSafetyEvidenceOnRun x pre time ∨
            HeldStateFinalityEvidenceOnRun x pre time ∨
              CrossStoreJustifiedEvidenceOnRun x pre time := by
  have key := @Execution.rootInFilteredTree_of_checked_or_evidence preset fork config checks sources
    anchorState anchorBlock assignment genesisTimeMs _ (toExecution h) _ anchor Δ time T anchorEpoch
    horizon margin g pre (by simpa only [synchronous_iff] using sync) slots
    (by simpa only [blocksAdmitted_toExecution] using admitted) fits
    (by simpa only [prompt_toExecution] using prompt)
    (by simpa only [validatedDutyVotes_toExecution] using votes)
    (by simpa only [assignmentWindowAgreement_toExecution] using windows) fit ring anchorStore
    anchorSlot anchorBoundary (fun _ _ => rfl) anchorOk
    (by simpa only [honestStoreEpochsBounded_toExecution] using inHorizon) room
    (by simpa only [heldBlockStateRootsNonzero_toExecution] using roots)
    (by simpa only [anchorParentAbsent_toExecution] using anchorParent)
    (by simpa only [justifiedPinned_toExecution] using pinned)
    (by simpa only [justifiedHonestlySigned_toExecution] using signed)
    (by simpa only [quorumDriftWithin_toExecution] using drift)
    (by simpa only [honestCountedStatesUnslashed_toExecution] using unslashed)
    (by simpa only [heldTerminalStakeFloor_toExecution] using floor) anchorGenesis params genesis
    (by simpa only [heldStatesBeforeUpgrade_toExecution] using upgrade)
    (by simpa only [heldRunStakeFloor_toExecution] using enough)
    (by simpa only [targetIncluded_toExecution] using included)
    (by simpa only [checkpointStakeCeiling_toExecution] using ceiling) scoreFits weights
    (by simpa only [checkpointHeadWeightCeiling_toExecution] using supply) u caller n
    (by simpa only [worldOf_state, toExecution_world, worldOf_view, worldOf_time] using upToDate)
    (by simpa only [worldOf_time, toExecution_world, worldOf_state] using atSlot) fcr head start
    root chain later (by simpa only [worldOf_state, toExecution_world] using headOk)
    (by simpa only [callCheckpointInputs_toExecution] using inputs)
    (by simpa only [worldOf_state, toExecution_world] using walk)
    (by simpa only [worldOf_state, toExecution_world] using realized)
    (by simpa only [worldOf_state, toExecution_world] using realizedHead)
    (by simpa only [worldOf_time, toExecution_world] using low) high
    (by simpa only [honestHeadsCover_toExecution, worldOf_time, toExecution_world]
      using startCovers)
    (by simpa only [honestHeadsCover_toExecution, worldOf_time, toExecution_world] using covers) w
    receiver k nodes (by simpa only [worldOf_time, toExecution_world] using atTime)
    (by simpa only [worldOf_state, toExecution_world, worldOf_view, worldOf_time] using ready)
    (by simpa only [worldOf_state, toExecution_world] using tree)
    (by simpa only [worldOf_state, toExecution_world] using descends)
    (by simpa only [worldOf_state, toExecution_world] using strict)
  simpa only [crossStoreJustifiedEvidence_toExecution, heldStateFinalityEvidence_toExecution,
    historicalDirectSafetyEvidence_toExecution, honestCollision_toExecution] using key

/-- An accepted current-target test has active honest signers with `2 * total + margin ≤ 3 * stake`.

It holds over runs of the rsts framework, through the map.

The original is `Execution.honestTargetVotes_signed_of_checked_or_evidence`. -/
theorem honestTargetVotes_signed_of_checked_or_evidence_of_run
    {preset : Preset} {fork : Fork} {config : Config} {checks : SignatureChecks}
    {sources : BlockSources preset fork} {anchorState : BeaconState preset fork}
    {anchorBlock : BeaconBlock preset fork} {assignment : Assignment preset}
    {genesisTimeMs : UInt64} {anchor : Store preset fork}
    {x : Framework.RealStsMulticastMultisetLog.Exec
      (honestNode config checks sources anchorState anchorBlock assignment genesisTimeMs anchor)}
    (h : Simulable x) {Δ : ℕ} {time : ℕ} {margin : ℕ} (slots : 0 < config.SLOT_DURATION_MS)
    (fits : DelayFits fork config genesisTimeMs Δ) (prompt : PromptOnRun x time)
    (votes : ValidatedDutyVotesOnRun x time) (windows : AssignmentWindowAgreementOnRun x time)
    (fit : config.CommitteeWindowsFit preset) (nonzero : HeldBlockStateRootsNonzeroOnRun x time)
    (anchored : getForkchoiceStore config anchorState anchorBlock = Except.ok anchor)
    (anchorSlot : anchorBlock.slot = anchorState.slot)
    (anchorAtBoundary : isStartSlotAtEpoch preset anchorBlock.slot = Except.ok true)
    {u : ValidatorIndex} (caller : u ∈ honestOf x) {n : ℕ}
    (upToDate : UpToDate config checks sources (timeOf x.lbl n) (viewOf (x.cfg n) u)
        (stateOf (fun _ => anchor) (x.cfg n) u))
    (atSlotStart : ∃ (slot : Slot) (begin : UInt64),
        Store.getCurrentSlot config
              (stateOf (fun _ => anchor) (x.cfg n) u) =
            Except.ok slot ∧
          computeTimeAtSlotMs config genesisTimeMs slot = Except.ok begin ∧
            timeOf x.lbl n = begin.toNat)
    {head : ForkChoiceNode} {target : Checkpoint} {origin : Root} {first : Slot} {nextEpoch : Epoch}
    {begin : UInt64}
    (headOk : Store.getHead config (stateOf (fun _ => anchor) (x.cfg n) u) =
        Except.ok head)
    (justified : Store.willCurrentTargetBeJustified config
          (stateOf (fun _ => anchor) (x.cfg n) u) head.root =
        Except.ok true)
    (count : HonestTargetVotesOnRun x margin u n head.root)
    (targetOk : Store.getCurrentTarget config
          (stateOf (fun _ => anchor) (x.cfg n) u) head.root =
        Except.ok target)
    (originEpochOk : (stateOf (fun _ => anchor) (x.cfg n) u).getBlockEpoch origin =
        Except.ok target.epoch)
    (descends : (stateOf (fun _ => anchor) (x.cfg n) u).isAncestor
          { root := head.root } { root := origin } =
        Except.ok true)
    (nextOk : addChecked target.epoch 1 = Except.ok nextEpoch)
    (firstOk : computeStartSlotAtEpoch preset nextEpoch = Except.ok first)
    (beginOk : computeTimeAtSlotMs config genesisTimeMs first = Except.ok begin)
    (beginLe : begin.toNat ≤ time)
    (covers : HonestHeadsCoverOnRun x origin (timeOf x.lbl n) (begin.toNat + 1))
    (sync : ViewSynchrony x 0 Δ) (admitted : BlocksAdmittedOnRun x 0 Δ time)
    (signed : JustifiedHonestlySignedOnRun x anchor.justifiedCheckpoint.epoch 0 time)
    (absent : AnchorParentAbsentOnRun x time) {horizon : Epoch}
    (bounded : HonestStoreEpochsBoundedOnRun x horizon time)
    (parameters : DirectSafety.Parameters preset) {g : ForkedBeaconState preset}
    (genesis : Genesis config checks g)
    (pre : Run config checks g { fork := fork, state := anchorState })
    (heldEarly : HeldStatesBeforeUpgradeOnRun x time)
    (enough : HeldRunStakeFloorOnRun x pre horizon time)
    (terminal : HeldTerminalStakeFloorOnRun x horizon time)
    (ceiling : CheckpointStakeCeilingOnRun x (2 * 10 ^ 17) time)
    (scoreFits : config.ProposerScoreFits preset (2 * 10 ^ 17))
    (room : Fork.glamsterdam ≤ fork → AnchorRegistryRoom preset anchorState horizon)
    (weights : Fork.glamsterdam ≤ fork → config.HeadWeightsFit preset (2 * 10 ^ 17))
    (supply : Fork.glamsterdam ≤ fork → CheckpointHeadWeightCeilingOnRun x (2 * 10 ^ 17) time) :
    (∃ (state : BeaconState preset fork) (total : Gwei) (voters : Finset ValidatorIndex),
          Store.getPulledUpHeadState config
                (stateOf (fun _ => anchor) (x.cfg n) u) head.root =
              Except.ok state ∧
            getTotalActiveBalance state = Except.ok total ∧
              2 * UInt64.toNat total + margin ≤
                  3 *
                    stake (fun (v : ValidatorIndex) => balanceAt state (UInt64.toNat v)) voters ∧
                ∀ v ∈ voters,
                  v ∈ honestOf x ∧
                    v ∈ activeVoters state ∧ SignsTargetOnRun x v target (begin.toNat - 1)) ∨
        HonestCollisionOnRun x time ∨ HistoricalDirectSafetyEvidenceOnRun x pre time := by
  have key := @Execution.honestTargetVotes_signed_of_checked_or_evidence preset fork config checks
    sources anchorState anchorBlock assignment genesisTimeMs _ (toExecution h) anchor Δ time margin
    slots fits (by simpa only [prompt_toExecution] using prompt)
    (by simpa only [validatedDutyVotes_toExecution] using votes)
    (by simpa only [assignmentWindowAgreement_toExecution] using windows) fit
    (by simpa only [heldBlockStateRootsNonzero_toExecution] using nonzero) anchored anchorSlot
    anchorAtBoundary (fun _ _ => rfl) u caller n
    (by simpa only [worldOf_state, toExecution_world, worldOf_view, worldOf_time] using upToDate)
    (by simpa only [worldOf_time, toExecution_world, worldOf_state] using atSlotStart) head target
    origin first nextEpoch begin (by simpa only [worldOf_state, toExecution_world] using headOk)
    (by simpa only [worldOf_state, toExecution_world] using justified)
    (by simpa only [honestTargetVotes_toExecution] using count)
    (by simpa only [worldOf_state, toExecution_world] using targetOk)
    (by simpa only [worldOf_state, toExecution_world] using originEpochOk)
    (by simpa only [worldOf_state, toExecution_world] using descends) nextOk firstOk beginOk beginLe
    (by simpa only [honestHeadsCover_toExecution, worldOf_time, toExecution_world] using covers)
    (by simpa only [synchronous_iff] using sync)
    (by simpa only [blocksAdmitted_toExecution] using admitted)
    (by simpa only [justifiedHonestlySigned_toExecution] using signed)
    (by simpa only [anchorParentAbsent_toExecution] using absent) horizon
    (by simpa only [honestStoreEpochsBounded_toExecution] using bounded) parameters g genesis pre
    (by simpa only [heldStatesBeforeUpgrade_toExecution] using heldEarly)
    (by simpa only [heldRunStakeFloor_toExecution] using enough)
    (by simpa only [heldTerminalStakeFloor_toExecution] using terminal)
    (by simpa only [checkpointStakeCeiling_toExecution] using ceiling) scoreFits room weights
    (by simpa only [checkpointHeadWeightCeiling_toExecution] using supply)
  simpa only [historicalDirectSafetyEvidence_toExecution, honestCollision_toExecution,
    signsTarget_toExecution, worldOf_state, toExecution_world] using key

/-- An honest duty majority preserves the safe head chain, or bounded stores name a collision.

It holds over runs of the rsts framework, through the map.

The original is `Execution.isAncestor_getHead_of_duty_epoch`. -/
theorem isAncestor_getHead_of_duty_epoch_of_run
    {preset : Preset} {fork : Fork} {config : Config} {checks : SignatureChecks}
    {sources : BlockSources preset fork} {anchorState : BeaconState preset fork}
    {anchorBlock : BeaconBlock preset fork} {assignment : Assignment preset}
    {genesisTimeMs : UInt64} {anchor : Store preset fork}
    {x : Framework.RealStsMulticastMultisetLog.Exec
      (honestNode config checks sources anchorState anchorBlock assignment genesisTimeMs anchor)}
    (h : Simulable x) {Δ : ℕ} (sync : ViewSynchrony x 0 Δ) (slots : 0 < config.SLOT_DURATION_MS)
    {first : ℕ} {time : ℕ} (admitted : BlocksAdmittedOnRun x 0 Δ time)
    (fits : DelayFits fork config genesisTimeMs Δ) (prompt : PromptOnRun x time)
    (anchored : getForkchoiceStore config anchorState anchorBlock = Except.ok anchor)
    (sound : Invariant anchorState) (anchorSlot : anchorBlock.slot = anchorState.slot)
    (anchorBoundary : isStartSlotAtEpoch preset anchorBlock.slot = Except.ok true)
    (started : 0 ≤ first) {horizon : Epoch}
    (chain : ∀ u ∈ honestOf x,
        ∀ w ∈ honestOf x,
          ∀ (n k : ℕ),
            timeOf x.lbl n ≤ time →
              timeOf x.lbl k ≤ time →
                ∀ (checkpoint : Checkpoint),
                  checkpoint =
                        (stateOf (fun _ => anchor) (x.cfg k)
                            w).justifiedCheckpoint ∨
                      checkpoint =
                        (stateOf (fun _ => anchor) (x.cfg k)
                            w).unrealizedJustifiedCheckpoint →
                    (stateOf (fun _ => anchor) (x.cfg n)
                              u).finalizedCheckpoint.epoch ≤
                        checkpoint.epoch →
                      checkpoint.epoch ≤ horizon →
                        (stateOf (fun _ => anchor) (x.cfg k)
                                w).getCheckpointBlock
                            checkpoint.root
                            (stateOf (fun _ => anchor) (x.cfg n)
                                  u).finalizedCheckpoint.epoch =
                          Except.ok
                            (stateOf (fun _ => anchor) (x.cfg n)
                                  u).finalizedCheckpoint.root)
    (inHorizon : ∀ w ∈ honestOf x,
        ∀ (k : ℕ) (epoch : Epoch),
          timeOf x.lbl k ≤ time →
            Store.getCurrentStoreEpoch config
                  (stateOf (fun _ => anchor) (x.cfg k) w) =
                Except.ok epoch →
              epoch ≤ horizon)
    (room : Fork.glamsterdam ≤ fork → AnchorRegistryRoom preset anchorState horizon)
    (nonzero : ∀ w ∈ honestOf x,
        ∀ (k : ℕ),
          timeOf x.lbl k ≤ time →
            ∀ (r : Root) (b : BeaconBlock preset fork),
              (stateOf (fun _ => anchor) (x.cfg k) w).blocks[r]? =
                  some b →
                b.stateRoot ≠ Vector.replicate 32 0)
    (anchorParent : ∀ w ∈ honestOf x,
        ∀ (k : ℕ),
          timeOf x.lbl k ≤ time →
            (stateOf (fun _ => anchor) (x.cfg k)
                    w).blocks[anchorBlock.parentRoot]? =
              none)
    {root : Root}
    (safe : ∀ (earlier : ℕ),
        first ≤ earlier →
          earlier < time →
            ∀ u ∈ honestOf x,
              ∀ (n : ℕ) (head : ForkChoiceNode),
                timeOf x.lbl n = earlier →
                  UpToDate config checks sources (timeOf x.lbl n) (viewOf (x.cfg n) u)
                      (stateOf (fun _ => anchor) (x.cfg n) u) →
                    Store.getHead config
                          (stateOf (fun _ => anchor) (x.cfg n) u) =
                        Except.ok head →
                      (stateOf (fun _ => anchor) (x.cfg n) u).isAncestor
                          head { root := root } =
                        Except.ok true)
    {block : BeaconBlock preset fork}
    (parentSafe : ∀ u ∈ honestOf x,
        ∀ (n : ℕ) (head : ForkChoiceNode),
          timeOf x.lbl n = time →
            UpToDate config checks sources (timeOf x.lbl n) (viewOf (x.cfg n) u)
                (stateOf (fun _ => anchor) (x.cfg n) u) →
              Store.getHead config
                    (stateOf (fun _ => anchor) (x.cfg n) u) =
                  Except.ok head →
                (stateOf (fun _ => anchor) (x.cfg n) u).isAncestor head
                    { root := block.parentRoot } =
                  Except.ok true)
    {w : ValidatorIndex} (receiver : w ∈ honestOf x) {k : ℕ} (atTime : timeOf x.lbl k = time)
    (upToDate : UpToDate config checks sources (timeOf x.lbl k) (viewOf (x.cfg k) w)
        (stateOf (fun _ => anchor) (x.cfg k) w))
    (known : (stateOf (fun _ => anchor) (x.cfg k) w).blocks[root]? = some block)
    {state : BeaconState preset fork} {nodes : List ForkChoiceNode} {head : ForkChoiceNode}
    (stateOk : (stateOf (fun _ => anchor) (x.cfg k) w).checkpointState
          (stateOf (fun _ => anchor) (x.cfg k) w).justifiedCheckpoint =
        Except.ok state)
    (tree : Store.getFilteredNodeTree config
          (stateOf (fun _ => anchor) (x.cfg k) w) =
        Except.ok nodes)
    (coverage : (stateOf (fun _ => anchor) (x.cfg k) w).isAncestor
            {
              root :=
                (stateOf (fun _ => anchor) (x.cfg k)
                      w).justifiedCheckpoint.root }
            { root := root } =
          Except.ok true ∨
        { root := root } ∈ nodes)
    [DecidablePred (· ∈ honestOf x)]
    (margin : ∃ (epoch : Epoch) (begin : Slot) (next : Slot) (beginTime : UInt64) (endTime :
        UInt64),
        computeStartSlotAtEpoch preset epoch = Except.ok begin ∧
          addChecked begin preset.SLOTS_PER_EPOCH = Except.ok next ∧
            computeTimeAtSlotMs config genesisTimeMs begin = Except.ok beginTime ∧
              computeTimeAtSlotMs config genesisTimeMs next = Except.ok endTime ∧
                first ≤ beginTime.toNat ∧
                  endTime.toNat ≤ time ∧
                    VotesInSlotsOnRun x begin next ∧
                      stake (fun (v : ValidatorIndex) => balanceAt state (UInt64.toNat v))
                            (List.map (fun (x : ValidatorIndex × Gwei) => x.1)
                                (unslashedActiveBalances state)).toFinset +
                          (stateOf (fun _ => anchor) (x.cfg k)
                                w).boostScore
                            config <
                        2 *
                          stake
                            (fun (v : ValidatorIndex) => balanceAt state (UInt64.toNat v))
                            ({v ∈
                                (List.map (fun (x : ValidatorIndex × Gwei) => x.1)
                                    (unslashedActiveBalances state)).toFinset |
                              v ∈ honestOf x ∧
                                ∃ (slot : Slot) (committeeIndex : CommitteeIndex),
                                  begin ≤ slot ∧
                                    slot < next ∧
                                      assignment.committee v slot = some committeeIndex}))
    (headOk : Store.getHead config (stateOf (fun _ => anchor) (x.cfg k) w) =
        Except.ok head) : (stateOf (fun _ => anchor) (x.cfg k) w).isAncestor head
            { root := root } =
          Except.ok true ∨
        ∃ u ∈ honestOf x,
          ∃ v ∈ honestOf x,
            ∃ (n : ℕ) (m : ℕ),
              timeOf x.lbl n ≤ time ∧
                timeOf x.lbl m ≤ time ∧
                  ∃ (root : Root) (collision :
                    Root × BeaconBlock preset fork × BeaconBlock preset fork),
                    (stateOf (fun _ => anchor) (x.cfg n) u).findBlockCollision
                        (stateOf (fun _ => anchor) (x.cfg m) v) [root] =
                      some collision := by
  have key := @Execution.isAncestor_getHead_of_duty_epoch preset fork config checks sources
    anchorState anchorBlock assignment genesisTimeMs _ (toExecution h) Δ
    (by simpa only [synchronous_iff] using sync) slots first time
    (by simpa only [blocksAdmitted_toExecution] using admitted) fits
    (by simpa only [prompt_toExecution] using prompt) anchor anchored sound anchorSlot
    anchorBoundary (fun _ _ => rfl) (by simpa only [toExecution_startTime] using started) horizon
    (by simpa only [worldOf_state, toExecution_world, worldOf_time] using chain)
    (by simpa only [worldOf_state, toExecution_world, worldOf_time] using inHorizon) room
    (by simpa only [worldOf_state, toExecution_world, worldOf_time] using nonzero)
    (by simpa only [worldOf_state, toExecution_world, worldOf_time] using anchorParent) root
    (by simpa only [worldOf_state, toExecution_world, worldOf_view, worldOf_time] using safe) block
    (by simpa only [worldOf_state, toExecution_world, worldOf_view, worldOf_time] using parentSafe)
    w receiver k (by simpa only [worldOf_time, toExecution_world] using atTime)
    (by simpa only [worldOf_state, toExecution_world, worldOf_view, worldOf_time] using upToDate)
    (by simpa only [worldOf_state, toExecution_world] using known) state nodes head
    (by simpa only [worldOf_state, toExecution_world] using stateOk)
    (by simpa only [worldOf_state, toExecution_world] using tree)
    (by simpa only [worldOf_state, toExecution_world] using coverage) _
    (by simpa only [worldOf_state, toExecution_world, votesInSlots_toExecution] using margin)
    (by simpa only [worldOf_state, toExecution_world] using headOk)
  simpa only [worldOf_state, toExecution_world, worldOf_time] using key

/-- Honest duties give support or coverage, a store collision, or accountable safety evidence.

It holds over runs of the rsts framework, through the map.

The original is `Execution.mem_supportersOf_of_duty_epoch_or_accountable`. -/
theorem mem_supportersOf_of_duty_epoch_or_accountable_of_run
    {preset : Preset} {fork : Fork} {config : Config} {checks : SignatureChecks}
    {sources : BlockSources preset fork} {anchorState : BeaconState preset fork}
    {anchorBlock : BeaconBlock preset fork} {assignment : Assignment preset}
    {genesisTimeMs : UInt64} {anchor : Store preset fork}
    {x : Framework.RealStsMulticastMultisetLog.Exec
      (honestNode config checks sources anchorState anchorBlock assignment genesisTimeMs anchor)}
    (h : Simulable x) {Δ : ℕ} (sync : ViewSynchrony x 0 Δ) (slots : 0 < config.SLOT_DURATION_MS)
    {first : ℕ} {time : ℕ} (admitted : BlocksAdmittedOnRun x 0 Δ time)
    (fits : DelayFits fork config genesisTimeMs Δ) (prompt : PromptOnRun x time)
    (anchored : getForkchoiceStore config anchorState anchorBlock = Except.ok anchor)
    (sound : Invariant anchorState) (anchorSlot : anchorBlock.slot = anchorState.slot)
    (anchorBoundary : isStartSlotAtEpoch preset anchorBlock.slot = Except.ok true)
    (started : 0 ≤ first) {horizon : Epoch} (parameters : DirectSafety.Parameters preset)
    {g : ForkedBeaconState preset} (genesis : Genesis config checks g)
    (pre : Run config checks g { fork := fork, state := anchorState })
    (early : ∀ w ∈ honestOf x,
        ∀ (k : ℕ),
          timeOf x.lbl k ≤ time →
            ∀ next ∈ config.nextFork fork,
              ∀ (root : Root) (state : BeaconState preset fork),
                (stateOf (fun _ => anchor) (x.cfg k)
                          w).blockStates[root]? =
                    some state →
                  UInt64.toNat state.slot <
                    UInt64.toNat next.2 * UInt64.toNat preset.SLOTS_PER_EPOCH)
    (enough : ∀ w ∈ honestOf x,
        ∀ (k : ℕ),
          timeOf x.lbl k ≤ time →
            ∀ (root : Root) (state : BeaconState preset fork),
              (stateOf (fun _ => anchor) (x.cfg k)
                        w).blockStates[root]? =
                  some state →
                ∀
                  (tail :
                    Run config checks { fork := fork, state := anchorState }
                      { fork := fork, state := state }),
                  DirectSafety.EnoughStake (pre.append tail) (UInt64.toNat horizon))
    (heldEnough : ∀ w ∈ honestOf x,
        ∀ (k : ℕ),
          timeOf x.lbl k ≤ time →
            ∀ (root : Root) (state : BeaconState preset fork),
              (stateOf (fun _ => anchor) (x.cfg k)
                        w).blockStates[root]? =
                  some state →
                UInt64.toNat (getCurrentEpoch state) ≤ UInt64.toNat horizon + 1 →
                  GENESIS_EPOCH + 1 < getCurrentEpoch state →
                    3 * UInt64.toNat preset.EFFECTIVE_BALANCE_INCREMENT <
                      2 *
                        stake (DirectSafety.effectiveWeight state)
                          (DirectSafety.activeKeys state))
    (anchorParent : ∀ w ∈ honestOf x,
        ∀ (k : ℕ),
          timeOf x.lbl k ≤ time →
            (stateOf (fun _ => anchor) (x.cfg k)
                    w).blocks[anchorBlock.parentRoot]? =
              none)
    (inHorizon : ∀ w ∈ honestOf x,
        ∀ (k : ℕ) (epoch : Epoch),
          timeOf x.lbl k ≤ time →
            Store.getCurrentStoreEpoch config
                  (stateOf (fun _ => anchor) (x.cfg k) w) =
                Except.ok epoch →
              epoch ≤ horizon)
    (nonzero : ∀ w ∈ honestOf x,
        ∀ (k : ℕ),
          timeOf x.lbl k ≤ time →
            ∀ (r : Root) (b : BeaconBlock preset fork),
              (stateOf (fun _ => anchor) (x.cfg k) w).blocks[r]? =
                  some b →
                b.stateRoot ≠ Vector.replicate 32 0)
    {epoch : Epoch} {begin : Slot} {next : Slot} {beginTime : UInt64} {endTime : UInt64}
    (votes : VotesInSlotsOnRun x begin next)
    (beginOk : computeStartSlotAtEpoch preset epoch = Except.ok begin)
    (nextOk : addChecked begin preset.SLOTS_PER_EPOCH = Except.ok next)
    (beginTimeOk : computeTimeAtSlotMs config genesisTimeMs begin = Except.ok beginTime)
    (endTimeOk : computeTimeAtSlotMs config genesisTimeMs next = Except.ok endTime)
    (fresh : first ≤ beginTime.toNat) (complete : endTime.toNat ≤ time) {root : Root}
    (safe : ∀ (earlier : ℕ),
        first ≤ earlier →
          earlier < time →
            ∀ u ∈ honestOf x,
              ∀ (n : ℕ) (head : ForkChoiceNode),
                timeOf x.lbl n = earlier →
                  UpToDate config checks sources (timeOf x.lbl n) (viewOf (x.cfg n) u)
                      (stateOf (fun _ => anchor) (x.cfg n) u) →
                    Store.getHead config
                          (stateOf (fun _ => anchor) (x.cfg n) u) =
                        Except.ok head →
                      (stateOf (fun _ => anchor) (x.cfg n) u).isAncestor
                          head { root := root } =
                        Except.ok true)
    {w : ValidatorIndex} (receiver : w ∈ honestOf x) {k : ℕ} (atTime : timeOf x.lbl k = time)
    (upToDate : UpToDate config checks sources (timeOf x.lbl k) (viewOf (x.cfg k) w)
        (stateOf (fun _ => anchor) (x.cfg k) w))
    {rootBlock : BeaconBlock preset fork}
    (known : (stateOf (fun _ => anchor) (x.cfg k) w).blocks[root]? =
        some rootBlock)
    (rootFinal : ∀ k' ≤ k,
        first ≤ timeOf x.lbl k' →
          UpToDate config checks sources (timeOf x.lbl k') (viewOf (x.cfg k') w)
              (stateOf (fun _ => anchor) (x.cfg k') w) →
            (∃ (boundary : Slot),
                computeStartSlotAtEpoch preset
                      (stateOf (fun _ => anchor) (x.cfg k')
                            w).finalizedCheckpoint.epoch =
                    Except.ok boundary ∧
                  boundary ≤ rootBlock.slot ∧
                    (stateOf (fun _ => anchor) (x.cfg k)
                            w).getCheckpointBlock
                        root
                        (stateOf (fun _ => anchor) (x.cfg k')
                              w).finalizedCheckpoint.epoch =
                      Except.ok
                        (stateOf (fun _ => anchor) (x.cfg k')
                              w).finalizedCheckpoint.root) ∨
              (stateOf (fun _ => anchor) (x.cfg k) w).isAncestor
                  {
                    root :=
                      (stateOf (fun _ => anchor) (x.cfg k')
                            w).finalizedCheckpoint.root }
                  { root := root } =
                Except.ok true)
    {state : BeaconState preset fork} {v : ValidatorIndex} (honest : v ∈ honestOf x)
    (active : v ∈
        (List.map (fun (x : ValidatorIndex × Gwei) => x.1)
            (unslashedActiveBalances state)).toFinset)
    (duty : ∃ (slot : Slot) (committeeIndex : CommitteeIndex),
        begin ≤ slot ∧ slot < next ∧ assignment.committee v slot = some committeeIndex) : ((v ∈
              (stateOf (fun _ => anchor) (x.cfg k) w).supportersOf state
                { root := root } ∨
            (stateOf (fun _ => anchor) (x.cfg k) w).isAncestor
                {
                  root :=
                    (stateOf (fun _ => anchor) (x.cfg k)
                          w).justifiedCheckpoint.root }
                { root := root } =
              Except.ok true) ∨
          ∃ u ∈ honestOf x,
            ∃ v ∈ honestOf x,
              ∃ (n : ℕ) (m : ℕ),
                timeOf x.lbl n ≤ time ∧
                  timeOf x.lbl m ≤ time ∧
                    ∃ (root : Root) (collision :
                      Root × BeaconBlock preset fork × BeaconBlock preset fork),
                      (stateOf (fun _ => anchor) (x.cfg n)
                              u).findBlockCollision
                          (stateOf (fun _ => anchor) (x.cfg m) v) [root] =
                        some collision) ∨
        ∃ w ∈ honestOf x,
          ∃ (i : ℕ) (k : ℕ),
            i ≤ k ∧
              timeOf x.lbl k ≤ time ∧
                (stateOf (fun _ => anchor) (x.cfg i)
                          w).finalizedCheckpoint.epoch ≤
                    (stateOf (fun _ => anchor) (x.cfg k)
                          w).justifiedCheckpoint.epoch ∧
                  (stateOf (fun _ => anchor) (x.cfg k) w).getCheckpointBlock
                        (stateOf (fun _ => anchor) (x.cfg k)
                              w).justifiedCheckpoint.root
                        (stateOf (fun _ => anchor) (x.cfg i)
                              w).finalizedCheckpoint.epoch ≠
                      Except.ok
                        (stateOf (fun _ => anchor) (x.cfg i)
                              w).finalizedCheckpoint.root ∧
                    ∃ (stateA : BeaconState preset fork) (stateB : BeaconState preset fork) (left
                      :
                      Run config checks { fork := fork, state := anchorState }
                        { fork := fork, state := stateA })
                      (right :
                      Run config checks { fork := fork, state := anchorState }
                        { fork := fork, state := stateB })
                      (va : DirectSafety.TerminalView { fork := fork, state := stateA }) (vb :
                      DirectSafety.TerminalView { fork := fork, state := stateB }),
                      (∃ (rootA : Root),
                          (stateOf (fun _ => anchor) (x.cfg i)
                                  w).blockStates[rootA]? =
                            some stateA) ∧
                        (∃ (rootB : Root),
                            (stateOf (fun _ => anchor) (x.cfg k)
                                    w).blockStates[rootB]? =
                              some stateB) ∧
                          va.state.finalizedCheckpoint =
                              (stateOf (fun _ => anchor) (x.cfg i)
                                  w).finalizedCheckpoint ∧
                            vb.state.currentJustifiedCheckpoint =
                                (stateOf (fun _ => anchor) (x.cfg k)
                                    w).justifiedCheckpoint ∧
                              DirectSafety.AccountableOrHashEvidence pre left right
                                (UInt64.toNat
                                  (stateOf (fun _ => anchor) (x.cfg k)
                                        w).justifiedCheckpoint.epoch) := by
  have key := @Execution.mem_supportersOf_of_duty_epoch_or_accountable preset fork config checks
    sources anchorState anchorBlock assignment genesisTimeMs _ (toExecution h) Δ
    (by simpa only [synchronous_iff] using sync) slots first time
    (by simpa only [blocksAdmitted_toExecution] using admitted) fits
    (by simpa only [prompt_toExecution] using prompt) anchor anchored sound anchorSlot
    anchorBoundary (fun _ _ => rfl) (by simpa only [toExecution_startTime] using started) horizon
    parameters g genesis pre
    (by simpa only [worldOf_state, toExecution_world, worldOf_time] using early)
    (by simpa only [worldOf_state, toExecution_world, worldOf_time] using enough)
    (by simpa only [worldOf_state, toExecution_world, worldOf_time] using heldEnough)
    (by simpa only [worldOf_state, toExecution_world, worldOf_time] using anchorParent)
    (by simpa only [worldOf_state, toExecution_world, worldOf_time] using inHorizon)
    (by simpa only [worldOf_state, toExecution_world, worldOf_time] using nonzero) epoch begin next
    beginTime endTime (by simpa only [votesInSlots_toExecution] using votes) beginOk nextOk
    beginTimeOk endTimeOk fresh complete root
    (by simpa only [worldOf_state, toExecution_world, worldOf_view, worldOf_time] using safe) w
    receiver k (by simpa only [worldOf_time, toExecution_world] using atTime)
    (by simpa only [worldOf_state, toExecution_world, worldOf_view, worldOf_time] using upToDate)
    rootBlock (by simpa only [worldOf_state, toExecution_world] using known)
    (by simpa only [worldOf_state, toExecution_world, worldOf_view, worldOf_time] using rootFinal)
    state v honest active duty
  simpa only [worldOf_state, toExecution_world, worldOf_time] using key

/-- An epoch of honest votes gives support, justification coverage, or a store collision.

It holds over runs of the rsts framework, through the map.

The original is `Execution.mem_supportersOf_of_duty_epoch`. -/
theorem mem_supportersOf_of_duty_epoch_of_run
    {preset : Preset} {fork : Fork} {config : Config} {checks : SignatureChecks}
    {sources : BlockSources preset fork} {anchorState : BeaconState preset fork}
    {anchorBlock : BeaconBlock preset fork} {assignment : Assignment preset}
    {genesisTimeMs : UInt64} {anchor : Store preset fork}
    {x : Framework.RealStsMulticastMultisetLog.Exec
      (honestNode config checks sources anchorState anchorBlock assignment genesisTimeMs anchor)}
    (h : Simulable x) {Δ : ℕ} (sync : ViewSynchrony x 0 Δ) (slots : 0 < config.SLOT_DURATION_MS)
    {first : ℕ} {time : ℕ} (admitted : BlocksAdmittedOnRun x 0 Δ time)
    (fits : DelayFits fork config genesisTimeMs Δ) (prompt : PromptOnRun x time)
    (anchored : getForkchoiceStore config anchorState anchorBlock = Except.ok anchor)
    (sound : Invariant anchorState) (anchorSlot : anchorBlock.slot = anchorState.slot)
    (anchorBoundary : isStartSlotAtEpoch preset anchorBlock.slot = Except.ok true)
    (started : 0 ≤ first) {horizon : Epoch}
    (chain : ∀ u ∈ honestOf x,
        ∀ w ∈ honestOf x,
          ∀ (n k : ℕ),
            timeOf x.lbl n ≤ time →
              timeOf x.lbl k ≤ time →
                ∀ (checkpoint : Checkpoint),
                  checkpoint =
                        (stateOf (fun _ => anchor) (x.cfg k)
                            w).justifiedCheckpoint ∨
                      checkpoint =
                        (stateOf (fun _ => anchor) (x.cfg k)
                            w).unrealizedJustifiedCheckpoint →
                    (stateOf (fun _ => anchor) (x.cfg n)
                              u).finalizedCheckpoint.epoch ≤
                        checkpoint.epoch →
                      checkpoint.epoch ≤ horizon →
                        (stateOf (fun _ => anchor) (x.cfg k)
                                w).getCheckpointBlock
                            checkpoint.root
                            (stateOf (fun _ => anchor) (x.cfg n)
                                  u).finalizedCheckpoint.epoch =
                          Except.ok
                            (stateOf (fun _ => anchor) (x.cfg n)
                                  u).finalizedCheckpoint.root)
    (inHorizon : ∀ w ∈ honestOf x,
        ∀ (k : ℕ) (epoch : Epoch),
          timeOf x.lbl k ≤ time →
            Store.getCurrentStoreEpoch config
                  (stateOf (fun _ => anchor) (x.cfg k) w) =
                Except.ok epoch →
              epoch ≤ horizon)
    (nonzero : ∀ w ∈ honestOf x,
        ∀ (k : ℕ),
          timeOf x.lbl k ≤ time →
            ∀ (r : Root) (b : BeaconBlock preset fork),
              (stateOf (fun _ => anchor) (x.cfg k) w).blocks[r]? =
                  some b →
                b.stateRoot ≠ Vector.replicate 32 0)
    {epoch : Epoch} {begin : Slot} {next : Slot} {beginTime : UInt64} {endTime : UInt64}
    (votes : VotesInSlotsOnRun x begin next)
    (beginOk : computeStartSlotAtEpoch preset epoch = Except.ok begin)
    (nextOk : addChecked begin preset.SLOTS_PER_EPOCH = Except.ok next)
    (beginTimeOk : computeTimeAtSlotMs config genesisTimeMs begin = Except.ok beginTime)
    (endTimeOk : computeTimeAtSlotMs config genesisTimeMs next = Except.ok endTime)
    (fresh : first ≤ beginTime.toNat) (complete : endTime.toNat ≤ time) {root : Root}
    (safe : ∀ (earlier : ℕ),
        first ≤ earlier →
          earlier < time →
            ∀ u ∈ honestOf x,
              ∀ (n : ℕ) (head : ForkChoiceNode),
                timeOf x.lbl n = earlier →
                  UpToDate config checks sources (timeOf x.lbl n) (viewOf (x.cfg n) u)
                      (stateOf (fun _ => anchor) (x.cfg n) u) →
                    Store.getHead config
                          (stateOf (fun _ => anchor) (x.cfg n) u) =
                        Except.ok head →
                      (stateOf (fun _ => anchor) (x.cfg n) u).isAncestor
                          head { root := root } =
                        Except.ok true)
    {w : ValidatorIndex} (receiver : w ∈ honestOf x) {k : ℕ} (atTime : timeOf x.lbl k = time)
    (upToDate : UpToDate config checks sources (timeOf x.lbl k) (viewOf (x.cfg k) w)
        (stateOf (fun _ => anchor) (x.cfg k) w))
    {rootBlock : BeaconBlock preset fork}
    (known : (stateOf (fun _ => anchor) (x.cfg k) w).blocks[root]? =
        some rootBlock)
    (rootFinal : ∀ k' ≤ k,
        first ≤ timeOf x.lbl k' →
          UpToDate config checks sources (timeOf x.lbl k') (viewOf (x.cfg k') w)
              (stateOf (fun _ => anchor) (x.cfg k') w) →
            (∃ (boundary : Slot),
                computeStartSlotAtEpoch preset
                      (stateOf (fun _ => anchor) (x.cfg k')
                            w).finalizedCheckpoint.epoch =
                    Except.ok boundary ∧
                  boundary ≤ rootBlock.slot ∧
                    (stateOf (fun _ => anchor) (x.cfg k)
                            w).getCheckpointBlock
                        root
                        (stateOf (fun _ => anchor) (x.cfg k')
                              w).finalizedCheckpoint.epoch =
                      Except.ok
                        (stateOf (fun _ => anchor) (x.cfg k')
                              w).finalizedCheckpoint.root) ∨
              (stateOf (fun _ => anchor) (x.cfg k) w).isAncestor
                  {
                    root :=
                      (stateOf (fun _ => anchor) (x.cfg k')
                            w).finalizedCheckpoint.root }
                  { root := root } =
                Except.ok true)
    {state : BeaconState preset fork} {v : ValidatorIndex} (honest : v ∈ honestOf x)
    (active : v ∈
        (List.map (fun (x : ValidatorIndex × Gwei) => x.1)
            (unslashedActiveBalances state)).toFinset)
    (duty : ∃ (slot : Slot) (committeeIndex : CommitteeIndex),
        begin ≤ slot ∧ slot < next ∧ assignment.committee v slot = some committeeIndex) : (v ∈
            (stateOf (fun _ => anchor) (x.cfg k) w).supportersOf state
              { root := root } ∨
          (stateOf (fun _ => anchor) (x.cfg k) w).isAncestor
              {
                root :=
                  (stateOf (fun _ => anchor) (x.cfg k)
                        w).justifiedCheckpoint.root }
              { root := root } =
            Except.ok true) ∨
        ∃ u ∈ honestOf x,
          ∃ v ∈ honestOf x,
            ∃ (n : ℕ) (m : ℕ),
              timeOf x.lbl n ≤ time ∧
                timeOf x.lbl m ≤ time ∧
                  ∃ (root : Root) (collision :
                    Root × BeaconBlock preset fork × BeaconBlock preset fork),
                    (stateOf (fun _ => anchor) (x.cfg n) u).findBlockCollision
                        (stateOf (fun _ => anchor) (x.cfg m) v) [root] =
                      some collision := by
  have key := @Execution.mem_supportersOf_of_duty_epoch preset fork config checks sources
    anchorState anchorBlock assignment genesisTimeMs _ (toExecution h) Δ
    (by simpa only [synchronous_iff] using sync) slots first time
    (by simpa only [blocksAdmitted_toExecution] using admitted) fits
    (by simpa only [prompt_toExecution] using prompt) anchor anchored sound anchorSlot
    anchorBoundary (fun _ _ => rfl) (by simpa only [toExecution_startTime] using started) horizon
    (by simpa only [worldOf_state, toExecution_world, worldOf_time] using chain)
    (by simpa only [worldOf_state, toExecution_world, worldOf_time] using inHorizon)
    (by simpa only [worldOf_state, toExecution_world, worldOf_time] using nonzero) epoch begin next
    beginTime endTime (by simpa only [votesInSlots_toExecution] using votes) beginOk nextOk
    beginTimeOk endTimeOk fresh complete root
    (by simpa only [worldOf_state, toExecution_world, worldOf_view, worldOf_time] using safe) w
    receiver k (by simpa only [worldOf_time, toExecution_world] using atTime)
    (by simpa only [worldOf_state, toExecution_world, worldOf_view, worldOf_time] using upToDate)
    rootBlock (by simpa only [worldOf_state, toExecution_world] using known)
    (by simpa only [worldOf_state, toExecution_world, worldOf_view, worldOf_time] using rootFinal)
    state v honest active duty
  simpa only [worldOf_state, toExecution_world, worldOf_time] using key

/-- From the next slot boundary, a receiver's latest message is a vote from the duty slot or later.

It holds over runs of the rsts framework, through the map.

The original is `Execution.latest_signed_of_duty`. -/
theorem latest_signed_of_duty_of_run
    {preset : Preset} {fork : Fork} {config : Config} {checks : SignatureChecks}
    {sources : BlockSources preset fork} {anchorState : BeaconState preset fork}
    {anchorBlock : BeaconBlock preset fork} {assignment : Assignment preset}
    {genesisTimeMs : UInt64} {anchor : Store preset fork}
    {x : Framework.RealStsMulticastMultisetLog.Exec
      (honestNode config checks sources anchorState anchorBlock assignment genesisTimeMs anchor)}
    (h : Simulable x) {Δ : ℕ} {k : ℕ} (sync : ViewSynchrony x 0 Δ)
    (slots : 0 < config.SLOT_DURATION_MS) (admitted : BlocksAdmittedOnRun x 0 Δ (timeOf x.lbl k))
    (anchored : getForkchoiceStore config anchorState anchorBlock = Except.ok anchor)
    (anchorSlot : anchorBlock.slot = anchorState.slot)
    (anchorBoundary : isStartSlotAtEpoch preset anchorBlock.slot = Except.ok true)
    {v : ValidatorIndex} {w : ValidatorIndex} (hv : v ∈ honestOf x) (hw : w ∈ honestOf x) {s : Slot}
    {next : Slot} {c : CommitteeIndex} {d : ℕ} (nextOk : addChecked s 1 = Except.ok next)
    (deadline : IsAttestationDeadline fork config genesisTimeMs s d) (sound : Invariant anchorState)
    (positive : 0 < UInt64.toNat preset.SLOTS_PER_EPOCH)
    (window : 2 * UInt64.toNat preset.SLOTS_PER_EPOCH ≤
        UInt64.toNat preset.SLOTS_PER_HISTORICAL_ROOT)
    (votes : VotesInSlotsOnRun x s next) (duty : assignment.committee v s = some c)
    (started : 0 ≤ d) {following : UInt64}
    (followingOk : computeTimeAtSlotMs config genesisTimeMs next = Except.ok following)
    (fits : DelayFits fork config genesisTimeMs Δ)
    (boundary : ∃ j ≤ k,
        timeOf x.lbl j = following.toNat ∧
          UpToDate config checks sources (timeOf x.lbl j) (viewOf (x.cfg j) w)
              (stateOf (fun _ => anchor) (x.cfg j) w) ∧
            ∀ (n : ℕ) (a : Attestation preset fork) (i : IndexedAttestation preset fork),
              VoteAtOnRun x v s c d n a i →
                (stateOf (fun _ => anchor) (x.cfg n)
                        v).getCheckpointBlock
                    a.data.beaconBlockRoot
                    (stateOf (fun _ => anchor) (x.cfg j)
                          w).finalizedCheckpoint.epoch =
                  Except.ok
                    (stateOf (fun _ => anchor) (x.cfg j)
                          w).finalizedCheckpoint.root)
    (nonzero : ∀ (n : ℕ) (a : Attestation preset fork) (i : IndexedAttestation preset fork),
        VoteAtOnRun x v s c d n a i →
          ∀ (r : Root) (b : BeaconBlock preset fork),
            (stateOf (fun _ => anchor) (x.cfg n) v).blocks[r]? = some b →
              b.stateRoot ≠ Vector.replicate 32 0) : (∃ (a : Attestation preset fork),
          ∃ m ∈ viewOf (x.cfg k) w,
            (v, a.data) ∈ statements config checks anchorState anchorBlock m ∧
              (stateOf (fun _ => anchor) (x.cfg k) w).latestMessages[v]? =
                  some (LatestMessage.ofAttestation a) ∧
                s ≤ a.data.slot) ∨
        HonestCollisionOnRun x (timeOf x.lbl k) := by
  have key := @Execution.latest_signed_of_duty preset fork config checks sources anchorState
    anchorBlock assignment genesisTimeMs _ (toExecution h) Δ k
    (by simpa only [synchronous_iff] using sync) slots
    (by simpa only [blocksAdmitted_toExecution, worldOf_time, toExecution_world] using admitted)
    anchor anchored anchorSlot anchorBoundary (fun _ _ => rfl) v w hv hw s next c d nextOk deadline
    sound positive window (by simpa only [votesInSlots_toExecution] using votes) duty
    (by simpa only [toExecution_startTime] using started) following followingOk fits
    (by simpa only [worldOf_state, toExecution_world, voteAt_toExecution, worldOf_view,
      worldOf_time] using boundary)
    (by simpa only [worldOf_state, toExecution_world, voteAt_toExecution] using nonzero)
  simpa only [honestCollision_toExecution, worldOf_time, toExecution_world, worldOf_state,
    worldOf_view] using key

/-- From any up-to-date event in the two-epoch window, a receiver's latest message holds the vote.

It holds over runs of the rsts framework, through the map.

The original is `Execution.latest_signed_in_window`. -/
theorem latest_signed_in_window_of_run
    {preset : Preset} {fork : Fork} {config : Config} {checks : SignatureChecks}
    {sources : BlockSources preset fork} {anchorState : BeaconState preset fork}
    {anchorBlock : BeaconBlock preset fork} {assignment : Assignment preset}
    {genesisTimeMs : UInt64} {anchor : Store preset fork}
    {x : Framework.RealStsMulticastMultisetLog.Exec
      (honestNode config checks sources anchorState anchorBlock assignment genesisTimeMs anchor)}
    (h : Simulable x) {Δ : ℕ} {k : ℕ} (sync : ViewSynchrony x 0 Δ)
    (slots : 0 < config.SLOT_DURATION_MS) (admitted : BlocksAdmittedOnRun x 0 Δ (timeOf x.lbl k))
    (anchored : getForkchoiceStore config anchorState anchorBlock = Except.ok anchor)
    (anchorSlot : anchorBlock.slot = anchorState.slot)
    (anchorBoundary : isStartSlotAtEpoch preset anchorBlock.slot = Except.ok true)
    {v : ValidatorIndex} {w : ValidatorIndex} (hv : v ∈ honestOf x) (hw : w ∈ honestOf x) {s : Slot}
    {next : Slot} {c : CommitteeIndex} {d : ℕ} (nextOk : addChecked s 1 = Except.ok next)
    (deadline : IsAttestationDeadline fork config genesisTimeMs s d) (sound : Invariant anchorState)
    (positive : 0 < UInt64.toNat preset.SLOTS_PER_EPOCH)
    (window : 2 * UInt64.toNat preset.SLOTS_PER_EPOCH ≤
        UInt64.toNat preset.SLOTS_PER_HISTORICAL_ROOT)
    (votes : VotesInSlotsOnRun x s next) (duty : assignment.committee v s = some c)
    (started : 0 ≤ d) {following : UInt64}
    (followingOk : computeTimeAtSlotMs config genesisTimeMs next = Except.ok following)
    (fits : DelayFits fork config genesisTimeMs Δ) {curr : Slot} {j : ℕ} (later : j ≤ k)
    (atSlot : Store.getCurrentSlot config
          (stateOf (fun _ => anchor) (x.cfg j) w) =
        Except.ok curr)
    (past : s < curr)
    (recent : computeEpochAtSlot preset s = computeEpochAtSlot preset curr ∨
        computeEpochAtSlot preset s = saturatingSub (computeEpochAtSlot preset curr) 1)
    (late : d + Δ ≤ timeOf x.lbl j)
    (fixed : UpToDate config checks sources (timeOf x.lbl j) (viewOf (x.cfg j) w)
        (stateOf (fun _ => anchor) (x.cfg j) w))
    (compat : ∀ (n : ℕ) (a : Attestation preset fork) (i : IndexedAttestation preset fork),
        VoteAtOnRun x v s c d n a i →
          (stateOf (fun _ => anchor) (x.cfg n) v).getCheckpointBlock
              a.data.beaconBlockRoot
              (stateOf (fun _ => anchor) (x.cfg j)
                    w).finalizedCheckpoint.epoch =
            Except.ok
              (stateOf (fun _ => anchor) (x.cfg j)
                    w).finalizedCheckpoint.root)
    (nonzero : ∀ (n : ℕ) (a : Attestation preset fork) (i : IndexedAttestation preset fork),
        VoteAtOnRun x v s c d n a i →
          ∀ (r : Root) (b : BeaconBlock preset fork),
            (stateOf (fun _ => anchor) (x.cfg n) v).blocks[r]? = some b →
              b.stateRoot ≠ Vector.replicate 32 0) : (∃ (a : Attestation preset fork),
          ∃ m ∈ viewOf (x.cfg k) w,
            (v, a.data) ∈ statements config checks anchorState anchorBlock m ∧
              (stateOf (fun _ => anchor) (x.cfg k) w).latestMessages[v]? =
                  some (LatestMessage.ofAttestation a) ∧
                s ≤ a.data.slot) ∨
        HonestCollisionOnRun x (timeOf x.lbl k) := by
  have key := @Execution.latest_signed_in_window preset fork config checks sources anchorState
    anchorBlock assignment genesisTimeMs _ (toExecution h) Δ k
    (by simpa only [synchronous_iff] using sync) slots
    (by simpa only [blocksAdmitted_toExecution, worldOf_time, toExecution_world] using admitted)
    anchor anchored anchorSlot anchorBoundary (fun _ _ => rfl) v w hv hw s next c d nextOk deadline
    sound positive window (by simpa only [votesInSlots_toExecution] using votes) duty
    (by simpa only [toExecution_startTime] using started) following followingOk fits curr j later
    (by simpa only [worldOf_state, toExecution_world] using atSlot) past recent
    (by simpa only [worldOf_time, toExecution_world] using late)
    (by simpa only [worldOf_state, toExecution_world, worldOf_view, worldOf_time] using fixed)
    (by simpa only [worldOf_state, toExecution_world, voteAt_toExecution] using compat)
    (by simpa only [worldOf_state, toExecution_world, voteAt_toExecution] using nonzero)
  simpa only [honestCollision_toExecution, worldOf_time, toExecution_world, worldOf_state,
    worldOf_view] using key

/-- From the restart through the limit, up-to-date honest heads descend from the observed root.

It holds over runs of the rsts framework, through the map.

The original is `Execution.observedRestart_covers_or_evidence`. -/
theorem observedRestart_covers_or_evidence_of_run
    {preset : Preset} {fork : Fork} {config : Config} {checks : SignatureChecks}
    {sources : BlockSources preset fork} {anchorState : BeaconState preset fork}
    {anchorBlock : BeaconBlock preset fork} {assignment : Assignment preset}
    {genesisTimeMs : UInt64} {anchor : Store preset fork}
    {x : Framework.RealStsMulticastMultisetLog.Exec
      (honestNode config checks sources anchorState anchorBlock assignment genesisTimeMs anchor)}
    (h : Simulable x) {optimistic : ℕ → OptimisticStore preset fork} {Δ : ℕ} {limit : ℕ}
    {horizon : Epoch} {g : ForkedBeaconState preset}
    (pre : Run config checks g { fork := fork, state := anchorState })
    (genesis : Genesis config checks g) (parameters : DirectSafety.Parameters preset)
    (sync : ViewSynchrony x 0 Δ) (admitted : BlocksAdmittedOnRun x 0 Δ limit)
    (fits : DelayFits fork config genesisTimeMs Δ)
    (anchored : getForkchoiceStore config anchorState anchorBlock = Except.ok anchor)
    (anchorSlot : anchorBlock.slot = anchorState.slot)
    (anchorBoundary : isStartSlotAtEpoch preset anchorBlock.slot = Except.ok true)
    (slots : 0 < config.SLOT_DURATION_MS) (long : 1 < preset.SLOTS_PER_EPOCH)
    (roots : HeldBlockStateRootsNonzeroOnRun x limit) (absent : AnchorParentAbsentOnRun x limit)
    (bounded : HonestStoreEpochsBoundedOnRun x horizon limit)
    (heldEarly : HeldStatesBeforeUpgradeOnRun x limit)
    (enough : HeldRunStakeFloorOnRun x pre horizon limit)
    (terminal : HeldTerminalStakeFloorOnRun x horizon limit)
    (signedAll : JustifiedHonestlySignedOnRun x anchor.justifiedCheckpoint.epoch 0 limit)
    {u : ValidatorIndex} (caller : u ∈ honestOf x) {events : List ℕ} {firstSlot : Slot}
    (anchorBefore : getCurrentEpoch anchorState < computeEpochAtSlot preset firstSlot)
    (atSlots : ∀ (i n : ℕ),
        events[i]? = some n →
          ∃ (slot : Slot) (begin : UInt64),
            Store.getCurrentSlot config
                  (stateOf (fun _ => anchor) (x.cfg n) u) =
                Except.ok slot ∧
              UInt64.toNat slot = UInt64.toNat firstSlot + i ∧
                computeTimeAtSlotMs config genesisTimeMs slot = Except.ok begin ∧
                  timeOf x.lbl n = begin.toNat)
    {i : ℕ} {n : ℕ} {fcr : FastConfirmationStore} {after : FastConfirmationStore}
    (calls : CallAtOnRun x u optimistic events (getFastConfirmationStore anchor) i n fcr after)
    (nBound : timeOf x.lbl n ≤ limit) {head : Root} {base : Root} {slot : Slot}
    (slotOk : Store.getCurrentSlot config
          (stateOf (fun _ => anchor) (x.cfg n) u) =
        Except.ok slot)
    (replaces : (stateOf (fun _ => anchor) (x.cfg n) u).ReplacesBase config after
        head base slot) :
    HonestHeadsCoverOnRun x after.currentEpochObservedJustifiedCheckpoint.root (timeOf x.lbl n)
          (limit + 1) ∨
        HonestCollisionOnRun x limit ∨
          CrossStoreDirectSafetyEvidenceOnRun x pre limit ∨
            CrossStoreJustifiedEvidenceOnRun x pre limit := by
  have key := @Execution.observedRestart_covers_or_evidence preset fork config checks sources
    anchorState anchorBlock assignment genesisTimeMs _ (toExecution h) optimistic Δ limit anchor
    horizon g pre genesis parameters (by simpa only [synchronous_iff] using sync)
    (by simpa only [blocksAdmitted_toExecution] using admitted) fits anchored (fun _ _ => rfl)
    anchorSlot anchorBoundary slots long
    (by simpa only [heldBlockStateRootsNonzero_toExecution] using roots)
    (by simpa only [anchorParentAbsent_toExecution] using absent)
    (by simpa only [honestStoreEpochsBounded_toExecution] using bounded)
    (by simpa only [heldStatesBeforeUpgrade_toExecution] using heldEarly)
    (by simpa only [heldRunStakeFloor_toExecution] using enough)
    (by simpa only [heldTerminalStakeFloor_toExecution] using terminal)
    (by simpa only [justifiedHonestlySigned_toExecution] using signedAll) u caller events firstSlot
    anchorBefore (by simpa only [worldOf_time, toExecution_world, worldOf_state] using atSlots) i n
    fcr after (by simpa only [callAt_toExecution] using calls)
    (by simpa only [worldOf_time, toExecution_world] using nBound) head base slot
    (by simpa only [worldOf_state, toExecution_world] using slotOk)
    (by simpa only [worldOf_state, toExecution_world] using replaces)
  simpa only [crossStoreJustifiedEvidence_toExecution, crossStoreDirectSafetyEvidence_toExecution,
    honestCollision_toExecution, honestHeadsCover_toExecution, worldOf_time,
    toExecution_world] using key

/-- From Electra until Gloas, the setting gives the main theorem's pin and held-state fork bound.

It holds over runs of the rsts framework, through the map.

The original is `Execution.justified_eq_currentTarget_of_noConflictingCheckpoint_of_setting`. -/
theorem justified_eq_currentTarget_of_noConflictingCheckpoint_of_setting_of_run
    {preset : Preset} {fork : Fork} {config : Config} {checks : SignatureChecks}
    {sources : BlockSources preset fork} {anchorState : BeaconState preset fork}
    {anchorBlock : BeaconBlock preset fork} {assignment : Assignment preset}
    {genesisTimeMs : UInt64} {anchor : Store preset fork}
    {x : Framework.RealStsMulticastMultisetLog.Exec
      (honestNode config checks sources anchorState anchorBlock assignment genesisTimeMs anchor)}
    (h : Simulable x) {Δ : ℕ} {time : ℕ} {horizon : Epoch} {margin : ℕ}
    {g : ForkedBeaconState preset}
    (anchored : getForkchoiceStore config anchorState anchorBlock = Except.ok anchor)
    (anchorSlot : anchorBlock.slot = anchorState.slot)
    (anchorBoundary : isStartSlotAtEpoch preset anchorBlock.slot = Except.ok true)
    (fits : DelayFits fork config genesisTimeMs Δ) (windows : AssignmentWindowAgreementOnRun x time)
    (params : DirectSafety.Parameters preset) (roots : HeldBlockStateRootsNonzeroOnRun x time)
    (absent : AnchorParentAbsentOnRun x time) (genesis : Genesis config checks g)
    (pre : Run config checks g { fork := fork, state := anchorState })
    (storeBound : HonestStoreEpochsBoundedOnRun x horizon time)
    (enough : HeldRunStakeFloorOnRun x pre horizon time)
    (terminal : HeldTerminalStakeFloorOnRun x horizon time) {u : ValidatorIndex}
    {w : ValidatorIndex} (caller : u ∈ honestOf x) (receiver : w ∈ honestOf x) {n : ℕ} {k : ℕ}
    {head : ForkChoiceNode} {origin : Root} {target : Checkpoint}
    (headOk : Store.getHead config (stateOf (fun _ => anchor) (x.cfg n) u) =
        Except.ok head)
    (check : Store.willNoConflictingCheckpointBeJustified config
          (stateOf (fun _ => anchor) (x.cfg n) u) head.root =
        Except.ok true)
    (targetOk : Store.getCurrentTarget config
          (stateOf (fun _ => anchor) (x.cfg n) u) head.root =
        Except.ok target)
    (reserved : ReservedTargetVotesOnRun x margin u n head.root)
    (afterAnchor : anchor.justifiedCheckpoint.epoch < target.epoch) {callSlot : Slot}
    {callBegin : UInt64}
    (callOk : Store.getCurrentSlot config
          (stateOf (fun _ => anchor) (x.cfg n) u) =
        Except.ok callSlot)
    (callBeginOk : computeTimeAtSlotMs config genesisTimeMs callSlot = Except.ok callBegin)
    (atCall : timeOf x.lbl n = callBegin.toNat)
    (originEpochOk : (stateOf (fun _ => anchor) (x.cfg n) u).getBlockEpoch origin =
        Except.ok target.epoch)
    (descends : (stateOf (fun _ => anchor) (x.cfg n) u).isAncestor
          { root := head.root } { root := origin } =
        Except.ok true)
    {nextEpoch : Epoch} {first : Slot} {begin : UInt64}
    (nextOk : addChecked target.epoch 1 = Except.ok nextEpoch)
    (firstOk : computeStartSlotAtEpoch preset nextEpoch = Except.ok first)
    (beginOk : computeTimeAtSlotMs config genesisTimeMs first = Except.ok begin)
    (covers : HonestHeadsCoverOnRun x origin (timeOf x.lbl n) (begin.toNat + 1))
    (callBound : timeOf x.lbl n ≤ time) (byTime : timeOf x.lbl k ≤ time)
    (ready : UpToDate config checks sources (timeOf x.lbl k) (viewOf (x.cfg k) w)
        (stateOf (fun _ => anchor) (x.cfg k) w))
    (sameEpoch : (stateOf (fun _ => anchor) (x.cfg k) w).justifiedCheckpoint.epoch =
        target.epoch)
    [DecidablePred (· ∈ honestOf x)]
    (bls : checks = SignatureChecks.bls)
    (header : anchorState.latestBlockHeader.slot = anchorBlock.slot ∧
        anchorState.latestBlockHeader.proposerIndex = anchorBlock.proposerIndex ∧
          anchorState.latestBlockHeader.parentRoot = anchorBlock.parentRoot ∧
            SszType.hashTreeRoot anchorBlock.body =
              Except.ok anchorState.latestBlockHeader.bodyRoot)
    (zero : anchorState.latestBlockHeader.stateRoot = Vector.replicate 32 0)
    (delay : preset.InclusionDelayPositive) (unslashed : HonestCountedStatesUnslashedOnRun x time)
    (finality : ∀ a ∈ honestOf x,
        ∀ b ∈ honestOf x,
          ∀ (i j : ℕ),
            timeOf x.lbl i ≤ time →
              timeOf x.lbl j ≤ time →
                (stateOf (fun _ => anchor) (x.cfg i)
                          a).finalizedCheckpoint.epoch ≤
                    (stateOf (fun _ => anchor) (x.cfg j)
                          b).justifiedCheckpoint.epoch →
                  (stateOf (fun _ => anchor) (x.cfg j)
                          b).getCheckpointBlock
                      (stateOf (fun _ => anchor) (x.cfg j)
                            b).justifiedCheckpoint.root
                      (stateOf (fun _ => anchor) (x.cfg i)
                            a).finalizedCheckpoint.epoch =
                    Except.ok
                      (stateOf (fun _ => anchor) (x.cfg i)
                            a).finalizedCheckpoint.root)
    (guarded : PinGuardedOnRun x time) (preGloas : fork < Fork.glamsterdam)
    (electra : Fork.pectra ≤ fork)
    (forkWindow : ∀ next ∈ config.nextFork fork, UInt64.toNat horizon < UInt64.toNat next.2)
    (bands : preset.IncrementWithinUpwardBand) (caps : CapOrder preset)
    (exitWindow : preset.SeedLookaheadAtLeastThree)
    (maxAligned : MaxEffectiveBalancesAligned preset) (long : 1 < preset.SLOTS_PER_EPOCH)
    (facts : PinPresetFacts preset) :
    (stateOf (fun _ => anchor) (x.cfg k) w).justifiedCheckpoint = target ∨
        HonestCollisionOnRun x time ∨ CrossStoreJustifiedEvidenceOnRun x pre time := by
  have key := @Execution.justified_eq_currentTarget_of_noConflictingCheckpoint_of_setting preset
    fork config checks sources anchorState anchorBlock assignment genesisTimeMs _ (toExecution h) Δ
    time anchor horizon margin g anchored (fun _ _ => rfl) anchorSlot anchorBoundary fits
    (by simpa only [assignmentWindowAgreement_toExecution] using windows) params
    (by simpa only [heldBlockStateRootsNonzero_toExecution] using roots)
    (by simpa only [anchorParentAbsent_toExecution] using absent) genesis pre
    (by simpa only [honestStoreEpochsBounded_toExecution] using storeBound)
    (by simpa only [heldRunStakeFloor_toExecution] using enough)
    (by simpa only [heldTerminalStakeFloor_toExecution] using terminal) u w caller receiver n k head
    origin target (by simpa only [worldOf_state, toExecution_world] using headOk)
    (by simpa only [worldOf_state, toExecution_world] using check)
    (by simpa only [worldOf_state, toExecution_world] using targetOk)
    (by simpa only [reservedTargetVotes_toExecution] using reserved) afterAnchor callSlot callBegin
    (by simpa only [worldOf_state, toExecution_world] using callOk) callBeginOk
    (by simpa only [worldOf_time, toExecution_world] using atCall)
    (by simpa only [worldOf_state, toExecution_world] using originEpochOk)
    (by simpa only [worldOf_state, toExecution_world] using descends) nextEpoch first begin nextOk
    firstOk beginOk
    (by simpa only [honestHeadsCover_toExecution, worldOf_time, toExecution_world] using covers)
    (by simpa only [worldOf_time, toExecution_world] using callBound)
    (by simpa only [worldOf_time, toExecution_world] using byTime)
    (by simpa only [worldOf_state, toExecution_world, worldOf_view, worldOf_time] using ready)
    (by simpa only [worldOf_state, toExecution_world] using sameEpoch) _ bls header zero delay
    (by simpa only [honestCountedStatesUnslashed_toExecution] using unslashed)
    (by simpa only [worldOf_state, toExecution_world, worldOf_time] using finality)
    (by simpa only [pinGuarded_toExecution] using guarded) preGloas electra forkWindow bands caps
    exitWindow maxAligned long facts
  simpa only [crossStoreJustifiedEvidence_toExecution, honestCollision_toExecution, worldOf_state,
    toExecution_world] using key

/-- From the next slot, up-to-date honest heads descend from an honest caller's finalized root.

It holds over runs of the rsts framework, through the map.

The original is `Execution.finalized_ancestor_of_heads_or_evidence`. -/
theorem finalized_ancestor_of_heads_or_evidence_of_run
    {preset : Preset} {fork : Fork} {config : Config} {checks : SignatureChecks}
    {sources : BlockSources preset fork} {anchorState : BeaconState preset fork}
    {anchorBlock : BeaconBlock preset fork} {assignment : Assignment preset}
    {genesisTimeMs : UInt64} {anchor : Store preset fork}
    {x : Framework.RealStsMulticastMultisetLog.Exec
      (honestNode config checks sources anchorState anchorBlock assignment genesisTimeMs anchor)}
    (h : Simulable x) {Δ : ℕ} {last : ℕ} {horizon : Epoch} {g : ForkedBeaconState preset}
    (pre : Run config checks g { fork := fork, state := anchorState })
    (genesis : Genesis config checks g) (parameters : DirectSafety.Parameters preset)
    (sync : ViewSynchrony x 0 Δ) (admitted : BlocksAdmittedOnRun x 0 Δ last)
    (fits : DelayFits fork config genesisTimeMs Δ)
    (anchored : getForkchoiceStore config anchorState anchorBlock = Except.ok anchor)
    (anchorSlot : anchorBlock.slot = anchorState.slot)
    (boundary : isStartSlotAtEpoch preset anchorBlock.slot = Except.ok true)
    (slots : 0 < config.SLOT_DURATION_MS) (bounded : HonestStoreEpochsBoundedOnRun x horizon last)
    (roots : HeldBlockStateRootsNonzeroOnRun x last) (absent : AnchorParentAbsentOnRun x last)
    (early : HeldStatesBeforeUpgradeOnRun x last)
    (enough : HeldRunStakeFloorOnRun x pre horizon last)
    (terminal : HeldTerminalStakeFloorOnRun x horizon last) {u : ValidatorIndex}
    {w : ValidatorIndex} (caller : u ∈ honestOf x) (receiver : w ∈ honestOf x) {n : ℕ} {k : ℕ}
    {s : Slot} {next : Slot} {begin : UInt64} {following : UInt64}
    (beginOk : computeTimeAtSlotMs config genesisTimeMs s = Except.ok begin)
    (atStart : timeOf x.lbl n = begin.toNat) (nextOk : addChecked s 1 = Except.ok next)
    (followingOk : computeTimeAtSlotMs config genesisTimeMs next = Except.ok following)
    (afterNext : following.toNat ≤ timeOf x.lbl k) (byLast : timeOf x.lbl k ≤ last)
    (ready : UpToDate config checks sources (timeOf x.lbl k) (viewOf (x.cfg k) w)
        (stateOf (fun _ => anchor) (x.cfg k) w))
    {head : ForkChoiceNode}
    (headOk : Store.getHead config (stateOf (fun _ => anchor) (x.cfg k) w) =
        Except.ok head) : (stateOf (fun _ => anchor) (x.cfg k) w).isAncestor head
            {
              root :=
                (stateOf (fun _ => anchor) (x.cfg n)
                      u).finalizedCheckpoint.root } =
          Except.ok true ∨
        HonestCollisionOnRun x last ∨ CrossStoreDirectSafetyEvidenceOnRun x pre last := by
  have key := @Execution.finalized_ancestor_of_heads_or_evidence preset fork config checks sources
    anchorState anchorBlock assignment genesisTimeMs _ (toExecution h) Δ last anchor horizon g pre
    genesis parameters (by simpa only [synchronous_iff] using sync)
    (by simpa only [blocksAdmitted_toExecution] using admitted) fits anchored (fun _ _ => rfl)
    anchorSlot boundary slots (by simpa only [honestStoreEpochsBounded_toExecution] using bounded)
    (by simpa only [heldBlockStateRootsNonzero_toExecution] using roots)
    (by simpa only [anchorParentAbsent_toExecution] using absent)
    (by simpa only [heldStatesBeforeUpgrade_toExecution] using early)
    (by simpa only [heldRunStakeFloor_toExecution] using enough)
    (by simpa only [heldTerminalStakeFloor_toExecution] using terminal) u w caller receiver n k s
    next begin following beginOk (by simpa only [worldOf_time, toExecution_world] using atStart)
    nextOk followingOk (by simpa only [worldOf_time, toExecution_world] using afterNext)
    (by simpa only [worldOf_time, toExecution_world] using byLast)
    (by simpa only [worldOf_state, toExecution_world, worldOf_view, worldOf_time] using ready) head
    (by simpa only [worldOf_state, toExecution_world] using headOk)
  simpa only [crossStoreDirectSafetyEvidence_toExecution, honestCollision_toExecution,
    worldOf_state, toExecution_world] using key

/-- Before Gloas, under synchrony, a timely honest block heads an honest store, or roots collide.

It holds over runs of the rsts framework, through the map.

The original is `getHead_eq_of_synchronous_proposal`. -/
theorem getHead_eq_of_synchronous_proposal_of_run
    {preset : Preset} {fork : Fork} {config : Config} {checks : SignatureChecks}
    {sources : BlockSources preset fork} {anchorState : BeaconState preset fork}
    {anchorBlock : BeaconBlock preset fork} {assignment : Assignment preset}
    {genesisTimeMs : UInt64} {anchor : Store preset fork}
    {x : Framework.RealStsMulticastMultisetLog.Exec
      (honestNode config checks sources anchorState anchorBlock assignment genesisTimeMs anchor)}
    (h : Simulable x) (before : fork < Fork.glamsterdam)
    (anchored : getForkchoiceStore config anchorState anchorBlock = Except.ok anchor)
    (anchorSlot : anchorBlock.slot ≤ anchorState.slot) {Δ : ℕ} (sync : ViewSynchrony x 0 Δ)
    {v : ValidatorIndex} {u : ValidatorIndex} (honest : v ∈ honestOf x) (receiver : u ∈ honestOf x)
    {slot : Slot} {time : ℕ} {n : ℕ} {signed : SignedBeaconBlock preset fork}
    (proposal : ProposalAtOnRun x v slot time n signed) {root : Root}
    (rooted : SszType.hashTreeRoot signed.message = Except.ok root)
    (nonzero : root ≠ Vector.replicate 32 0) {due : UInt64}
    (dueOk : getAttestationDueMs config fork = Except.ok due)
    (inSlot : due < config.SLOT_DURATION_MS) {k₀ : ℕ} (arrived : time + Δ ≤ timeOf x.lbl k₀)
    (early : timeOf x.lbl k₀ < time + due.toNat)
    (upToDate : UpToDate config checks sources (timeOf x.lbl k₀) (viewOf (x.cfg k₀) u)
        (stateOf (fun _ => anchor) (x.cfg k₀) u))
    (accepted : ∃ (after : Store preset fork),
        Store.onBlock config (stateOf (fun _ => anchor) (x.cfg k₀) u)
            checks sources signed =
          Except.ok after)
    (unique : ∀ (other : Root) (block : BeaconBlock preset fork),
        (stateOf (fun _ => anchor) (x.cfg k₀) u).blocks[other]? =
            some block →
          block.slot = slot → other = root)
    (onDependent : ∀ m ≤ k₀,
        (stateOf (fun _ => anchor) (x.cfg m) u).blocks[root]? = none →
          Store.getCurrentSlot config
                (stateOf (fun _ => anchor) (x.cfg m) u) =
              Except.ok slot →
            ∃ (head : ForkChoiceNode) (dependent : Root),
              Store.getHead config
                    (stateOf (fun _ => anchor) (x.cfg m) u) =
                  Except.ok head ∧
                (stateOf (fun _ => anchor) (x.cfg m)
                          u).getShufflingDependentRoot
                      head.root (computeEpochAtSlot preset slot) =
                    Except.ok dependent ∧
                  (stateOf (fun _ => anchor) (x.cfg m)
                          u).getShufflingDependentRoot
                      signed.message.parentRoot (computeEpochAtSlot preset slot) =
                    Except.ok dependent)
    {k : ℕ} (later : k₀ ≤ k)
    (stays : Store.getCurrentSlot config
          (stateOf (fun _ => anchor) (x.cfg k) u) =
        Except.ok slot)
    (unknown : (stateOf (fun _ => anchor) (x.cfg k)
              u).blocks[anchorBlock.parentRoot]? =
        none)
    {state : BeaconState preset fork} {nodes : List ForkChoiceNode} {score : Gwei}
    (justifiedState : (stateOf (fun _ => anchor) (x.cfg k) u).checkpointState
          (stateOf (fun _ => anchor) (x.cfg k) u).justifiedCheckpoint =
        Except.ok state)
    (tree : Store.getFilteredNodeTree config
          (stateOf (fun _ => anchor) (x.cfg k) u) =
        Except.ok nodes)
    (viable : { root := root } ∈ nodes)
    (proposerScore : Store.getProposerScore config
          (stateOf (fun _ => anchor) (x.cfg k) u) =
        Except.ok score)
    (light : ∀ (lower : (stateOf (fun _ => anchor) (x.cfg k) u).ParentsBelow),
        (stateOf (fun _ => anchor) (x.cfg k) u).stakeAgainst lower state
            root <
          UInt64.toNat score)
    {head : ForkChoiceNode}
    (found : Store.getHead config (stateOf (fun _ => anchor) (x.cfg k) u) =
        Except.ok head) : head = { root := root } ∨
        ∃ (other : BeaconBlock preset fork),
          (stateOf (fun _ => anchor) (x.cfg k₀) u).blocks[root]? = some other ∧
            other ≠ signed.message ∧ SszType.hashTreeRoot other = Except.ok root := by
  have key := @getHead_eq_of_synchronous_proposal preset fork config checks sources anchorState
    anchorBlock assignment genesisTimeMs _ (toExecution h) before anchor anchored anchorSlot
    (fun _ _ => rfl) Δ (by simpa only [synchronous_iff] using sync) v u honest receiver slot time n
    signed (by simpa only [proposalAt_toExecution] using proposal) root rooted nonzero due dueOk
    inSlot k₀ (by simpa only [worldOf_time, toExecution_world] using arrived)
    (by simpa only [worldOf_time, toExecution_world] using early)
    (by simpa only [worldOf_state, toExecution_world, worldOf_view, worldOf_time] using upToDate)
    (by simpa only [worldOf_state, toExecution_world] using accepted)
    (by simpa only [worldOf_state, toExecution_world] using unique)
    (by simpa only [worldOf_state, toExecution_world] using onDependent) k later
    (by simpa only [worldOf_state, toExecution_world] using stays)
    (by simpa only [worldOf_state, toExecution_world] using unknown) state nodes score
    (by simpa only [worldOf_state, toExecution_world] using justifiedState)
    (by simpa only [worldOf_state, toExecution_world] using tree) viable
    (by simpa only [worldOf_state, toExecution_world] using proposerScore)
    (by simpa only [worldOf_state, toExecution_world] using light) head
    (by simpa only [worldOf_state, toExecution_world] using found)
  simpa only [worldOf_state, toExecution_world] using key

/-- On the mainnet preset, the voters of a call pin the justified checkpoints of its epoch.

It holds over runs of the rsts framework, through the map.

The original is `justifiedPinned_of_setting.mainnet`. -/
theorem justifiedPinned_of_setting_of_run.mainnet
    {preset : Preset} {fork : Fork} {config : Config} {checks : SignatureChecks}
    {sources : BlockSources preset fork} {anchorState : BeaconState preset fork}
    {anchorBlock : BeaconBlock preset fork} {assignment : Assignment preset}
    {genesisTimeMs : UInt64} {anchor : Store preset fork}
    {x : Framework.RealStsMulticastMultisetLog.Exec
      (honestNode config checks sources anchorState anchorBlock assignment genesisTimeMs anchor)}
    (h : Simulable x) [DecidablePred (· ∈ honestOf x)]
    {g : ForkedBeaconState preset} {horizon : Epoch} {anchorEpoch : Epoch} {margin : ℕ} {first : ℕ}
    {last : ℕ} (bls : checks = SignatureChecks.bls)
    (anchored : getForkchoiceStore config anchorState anchorBlock = Except.ok anchor)
    (anchorSlot : anchorBlock.slot = anchorState.slot)
    (anchorEpochOk : anchor.justifiedCheckpoint.epoch = anchorEpoch)
    (anchorHeader : anchorState.latestBlockHeader.slot = anchorBlock.slot ∧
        anchorState.latestBlockHeader.proposerIndex = anchorBlock.proposerIndex ∧
          anchorState.latestBlockHeader.parentRoot = anchorBlock.parentRoot ∧
            SszType.hashTreeRoot anchorBlock.body =
              Except.ok anchorState.latestBlockHeader.bodyRoot)
    (anchorZero : anchorState.latestBlockHeader.stateRoot = Vector.replicate 32 0)
    (genesis : Genesis config checks g)
    (pre : Run config checks g { fork := fork, state := anchorState })
    (roots : HeldBlockStateRootsNonzeroOnRun x last) (absent : AnchorParentAbsentOnRun x last)
    (bounded : HonestStoreEpochsBoundedOnRun x horizon last)
    (enough : HeldRunStakeFloorOnRun x pre horizon last)
    (terminal : HeldTerminalStakeFloorOnRun x horizon last)
    (unslashed : HonestCountedStatesUnslashedOnRun x last)
    (finality : ∀ a ∈ honestOf x,
        ∀ b ∈ honestOf x,
          ∀ (i j : ℕ),
            timeOf x.lbl i ≤ last →
              timeOf x.lbl j ≤ last →
                (stateOf (fun _ => anchor) (x.cfg i)
                          a).finalizedCheckpoint.epoch ≤
                    (stateOf (fun _ => anchor) (x.cfg j)
                          b).justifiedCheckpoint.epoch →
                  (stateOf (fun _ => anchor) (x.cfg j)
                          b).getCheckpointBlock
                      (stateOf (fun _ => anchor) (x.cfg j)
                            b).justifiedCheckpoint.root
                      (stateOf (fun _ => anchor) (x.cfg i)
                            a).finalizedCheckpoint.epoch =
                    Except.ok
                      (stateOf (fun _ => anchor) (x.cfg i)
                            a).finalizedCheckpoint.root)
    (guarded : PinGuardedOnRun x last) (preGloas : fork < Fork.glamsterdam)
    (electra : Fork.pectra ≤ fork)
    (forkWindow : ∀ next ∈ config.nextFork fork, UInt64.toNat horizon < UInt64.toNat next.2)
    (mainnet : preset = Preset.mainnet) : JustifiedPinnedOnRun x anchorEpoch margin first last := by
  have key := @justifiedPinned_of_setting.mainnet preset fork config checks sources anchorState
    anchorBlock assignment genesisTimeMs _ (toExecution h) _ anchor g horizon anchorEpoch margin
    first last bls anchored (fun _ _ => rfl) anchorSlot anchorEpochOk anchorHeader anchorZero
    genesis pre (by simpa only [heldBlockStateRootsNonzero_toExecution] using roots)
    (by simpa only [anchorParentAbsent_toExecution] using absent)
    (by simpa only [honestStoreEpochsBounded_toExecution] using bounded)
    (by simpa only [heldRunStakeFloor_toExecution] using enough)
    (by simpa only [heldTerminalStakeFloor_toExecution] using terminal)
    (by simpa only [honestCountedStatesUnslashed_toExecution] using unslashed)
    (by simpa only [worldOf_state, toExecution_world, worldOf_time] using finality)
    (by simpa only [pinGuarded_toExecution] using guarded) preGloas electra forkWindow mainnet
  simpa only [justifiedPinned_toExecution] using key

/-- On the minimal preset, the voters of a call pin the justified checkpoints of its epoch.

It holds over runs of the rsts framework, through the map.

The original is `justifiedPinned_of_setting.minimal`. -/
theorem justifiedPinned_of_setting_of_run.minimal
    {preset : Preset} {fork : Fork} {config : Config} {checks : SignatureChecks}
    {sources : BlockSources preset fork} {anchorState : BeaconState preset fork}
    {anchorBlock : BeaconBlock preset fork} {assignment : Assignment preset}
    {genesisTimeMs : UInt64} {anchor : Store preset fork}
    {x : Framework.RealStsMulticastMultisetLog.Exec
      (honestNode config checks sources anchorState anchorBlock assignment genesisTimeMs anchor)}
    (h : Simulable x) [DecidablePred (· ∈ honestOf x)]
    {g : ForkedBeaconState preset} {horizon : Epoch} {anchorEpoch : Epoch} {margin : ℕ} {first : ℕ}
    {last : ℕ} (bls : checks = SignatureChecks.bls)
    (anchored : getForkchoiceStore config anchorState anchorBlock = Except.ok anchor)
    (anchorSlot : anchorBlock.slot = anchorState.slot)
    (anchorEpochOk : anchor.justifiedCheckpoint.epoch = anchorEpoch)
    (anchorHeader : anchorState.latestBlockHeader.slot = anchorBlock.slot ∧
        anchorState.latestBlockHeader.proposerIndex = anchorBlock.proposerIndex ∧
          anchorState.latestBlockHeader.parentRoot = anchorBlock.parentRoot ∧
            SszType.hashTreeRoot anchorBlock.body =
              Except.ok anchorState.latestBlockHeader.bodyRoot)
    (anchorZero : anchorState.latestBlockHeader.stateRoot = Vector.replicate 32 0)
    (genesis : Genesis config checks g)
    (pre : Run config checks g { fork := fork, state := anchorState })
    (roots : HeldBlockStateRootsNonzeroOnRun x last) (absent : AnchorParentAbsentOnRun x last)
    (bounded : HonestStoreEpochsBoundedOnRun x horizon last)
    (enough : HeldRunStakeFloorOnRun x pre horizon last)
    (terminal : HeldTerminalStakeFloorOnRun x horizon last)
    (unslashed : HonestCountedStatesUnslashedOnRun x last)
    (finality : ∀ a ∈ honestOf x,
        ∀ b ∈ honestOf x,
          ∀ (i j : ℕ),
            timeOf x.lbl i ≤ last →
              timeOf x.lbl j ≤ last →
                (stateOf (fun _ => anchor) (x.cfg i)
                          a).finalizedCheckpoint.epoch ≤
                    (stateOf (fun _ => anchor) (x.cfg j)
                          b).justifiedCheckpoint.epoch →
                  (stateOf (fun _ => anchor) (x.cfg j)
                          b).getCheckpointBlock
                      (stateOf (fun _ => anchor) (x.cfg j)
                            b).justifiedCheckpoint.root
                      (stateOf (fun _ => anchor) (x.cfg i)
                            a).finalizedCheckpoint.epoch =
                    Except.ok
                      (stateOf (fun _ => anchor) (x.cfg i)
                            a).finalizedCheckpoint.root)
    (guarded : PinGuardedOnRun x last) (preGloas : fork < Fork.glamsterdam)
    (electra : Fork.pectra ≤ fork)
    (forkWindow : ∀ next ∈ config.nextFork fork, UInt64.toNat horizon < UInt64.toNat next.2)
    (minimal : preset = Preset.minimal) : JustifiedPinnedOnRun x anchorEpoch margin first last := by
  have key := @justifiedPinned_of_setting.minimal preset fork config checks sources anchorState
    anchorBlock assignment genesisTimeMs _ (toExecution h) _ anchor g horizon anchorEpoch margin
    first last bls anchored (fun _ _ => rfl) anchorSlot anchorEpochOk anchorHeader anchorZero
    genesis pre (by simpa only [heldBlockStateRootsNonzero_toExecution] using roots)
    (by simpa only [anchorParentAbsent_toExecution] using absent)
    (by simpa only [honestStoreEpochsBounded_toExecution] using bounded)
    (by simpa only [heldRunStakeFloor_toExecution] using enough)
    (by simpa only [heldTerminalStakeFloor_toExecution] using terminal)
    (by simpa only [honestCountedStatesUnslashed_toExecution] using unslashed)
    (by simpa only [worldOf_state, toExecution_world, worldOf_time] using finality)
    (by simpa only [pinGuarded_toExecution] using guarded) preGloas electra forkWindow minimal
  simpa only [justifiedPinned_toExecution] using key

/-- A held duty vote is accepted at the next slot, or bounded honest stores name a collision.

It holds over runs of the rsts framework, through the map.

The original is `VoteAt.accepted_at_next_slot`. -/
theorem accepted_at_next_slot_of_run
    {preset : Preset} {fork : Fork} {config : Config} {checks : SignatureChecks}
    {sources : BlockSources preset fork} {anchorState : BeaconState preset fork}
    {anchorBlock : BeaconBlock preset fork} {assignment : Assignment preset}
    {genesisTimeMs : UInt64} {anchor : Store preset fork}
    {x : Framework.RealStsMulticastMultisetLog.Exec
      (honestNode config checks sources anchorState anchorBlock assignment genesisTimeMs anchor)}
    (h : Simulable x) (preGloas : fork < Fork.glamsterdam)
    (anchored : getForkchoiceStore config anchorState anchorBlock = Except.ok anchor) {last : ℕ}
    {v : ValidatorIndex} {w : ValidatorIndex} (honest : v ∈ honestOf x) (receiver : w ∈ honestOf x)
    {slot : Slot} {next : Slot} {committeeIndex : CommitteeIndex} {deadline : ℕ} {n : ℕ}
    {arrival : ℕ} {attestation : Attestation preset fork} {indexed : IndexedAttestation preset fork}
    (vote : VoteAtOnRun x v slot committeeIndex deadline n attestation indexed)
    (committees : ∀ (withTarget : Store preset fork) (targetState : BeaconState preset fork),
        Store.storeTargetCheckpointState config
              (stateOf (fun _ => anchor) (x.cfg n) v) checks
              attestation.data.target =
            Except.ok withTarget →
          withTarget.checkpointState attestation.data.target = Except.ok targetState →
            checkAttestationCommittees targetState attestation = Except.ok ())
    (dataSlot : attestation.data.slot = slot) (nextOk : addChecked slot 1 = Except.ok next)
    (currentOk : Store.getCurrentSlot config
          (stateOf (fun _ => anchor) (x.cfg arrival) w) =
        Except.ok next)
    (arrivalBound : timeOf x.lbl arrival ≤ last) (nBound : timeOf x.lbl n ≤ last)
    {voted : BeaconBlock preset fork}
    (votedKnown : (stateOf (fun _ => anchor) (x.cfg arrival)
              w).blocks[attestation.data.beaconBlockRoot]? =
        some voted)
    (notFuture : voted.slot ≤ slot)
    (checkpoint : (stateOf (fun _ => anchor) (x.cfg arrival) w).getCheckpointBlock
          attestation.data.beaconBlockRoot attestation.data.target.epoch =
        Except.ok attestation.data.target.root) : (∃ (after : Store preset fork),
            Store.onAttestation config
                (stateOf (fun _ => anchor) (x.cfg arrival) w) checks
                attestation false =
              Except.ok after) ∧
          ReadsAttestation config checks
            (stateOf (fun _ => anchor) (x.cfg arrival) w) attestation indexed ∨
        ∃ u ∈ honestOf x,
          ∃ v ∈ honestOf x,
            ∃ (n : ℕ) (m : ℕ),
              timeOf x.lbl n ≤ last ∧
                timeOf x.lbl m ≤ last ∧
                  ∃ (root : Root) (collision :
                    Root × BeaconBlock preset fork × BeaconBlock preset fork),
                    (stateOf (fun _ => anchor) (x.cfg n) u).findBlockCollision
                        (stateOf (fun _ => anchor) (x.cfg m) v) [root] =
                      some collision := by
  have key := @VoteAt.accepted_at_next_slot preset fork config checks sources anchorState
    anchorBlock assignment genesisTimeMs _ (toExecution h) preGloas anchor anchored (fun _ _ => rfl)
    last v w honest receiver slot next committeeIndex deadline n arrival attestation indexed
    (by simpa only [voteAt_toExecution] using vote)
    (by simpa only [worldOf_state, toExecution_world] using committees) dataSlot nextOk
    (by simpa only [worldOf_state, toExecution_world] using currentOk)
    (by simpa only [worldOf_time, toExecution_world] using arrivalBound)
    (by simpa only [worldOf_time, toExecution_world] using nBound) voted
    (by simpa only [worldOf_state, toExecution_world] using votedKnown) notFuture
    (by simpa only [worldOf_state, toExecution_world] using checkpoint)
  simpa only [worldOf_state, toExecution_world, worldOf_time] using key

/-- A property of the state of each honest validator holds along an execution of the protocol.

It holds over runs of the rsts framework, through the map.

The original is `Execution.confirmingInduction`. -/
theorem confirmingInduction_of_run
    {preset : Preset} {fork : Fork} {config : Config} {checks : SignatureChecks}
    {sources : BlockSources preset fork} {genesisTimeMs : UInt64}
    {anchorState : BeaconState preset fork} {anchorBlock : BeaconBlock preset fork}
    {assignment : Assignment preset} {starts : ValidatorIndex → ConfirmingState preset fork}
    {x : Framework.RealStsMulticastMultisetLog.Exec
      (confirmingNode config checks sources genesisTimeMs anchorState anchorBlock assignment
      starts)}
    (h : Simulable x) {I : ValidatorIndex → ConfirmingState preset fork → Prop}
    (start : ∀ v ∈ honestOf x, I v (starts v))
    (handles : ∀ v ∈ honestOf x,
        ∀ (time : ℕ) (view : Set (Message preset fork)) (s : ConfirmingState preset fork)
          (after : Store preset fork),
          I v s →
            Handles config checks sources time view s.store after →
              I v { store := after, fcr := s.fcr, lastSlot := s.lastSlot })
    (confirms : ∀ v ∈ honestOf x,
        ∀ (time : ℕ) (view : Set (Message preset fork)) (s : ConfirmingState preset fork)
          (slot : Slot) (fcr : FastConfirmationStore)
          (optimistic : OptimisticStore preset fork),
          I v s →
            IsSlotStart config genesisTimeMs slot time →
              (∀ (last : Slot), s.lastSlot = some last → last < slot) →
                s.store.genesisTimeMs = genesisTimeMs →
                  UpToDate config checks sources time view s.store →
                    Store.getCurrentSlot config s.store = Except.ok slot →
                      Store.onFastConfirmation config s.store optimistic s.fcr =
                          Except.ok fcr →
                        I v { store := s.store, fcr := fcr, lastSlot := some slot })
    (n : ℕ) (v : ValidatorIndex) (premise_4 : v ∈ honestOf x) :
    I v (stateOf starts (x.cfg n) v) := by
  have key := @Execution.confirmingInduction preset fork config checks sources genesisTimeMs
    anchorState anchorBlock assignment _ (toExecution h) I
    (by simpa only [toExecution_start] using start) handles confirms n v premise_4
  simpa only [worldOf_state, toExecution_world] using key

/-- A store records as timely each held block of the slot of its clock, before the deadline.

It holds over runs of the rsts framework, through the map.

The original is `Execution.blockTimeliness_eq_true`. -/
theorem blockTimeliness_eq_true_of_run
    {preset : Preset} {fork : Fork} {config : Config} {checks : SignatureChecks}
    {sources : BlockSources preset fork} {ν : Type} {κ : Type} [DecidableEq ν]
    {signed : Message preset fork → Set (ν × κ)}
    {sends : ν → ℕ → Set (Message preset fork) → Store preset fork → Message preset fork → Prop}
    {start : ν → Store preset fork}
    {x : Framework.RealStsMulticastMultisetLog.Exec
      ((forkChoice config checks sources signed sends).toRsts start)}
    (h : Simulable x) {u : ν} {n : ℕ} {root : Root} {block : BeaconBlock preset fork}
    {elapsed : UInt64} {due : UInt64} (fresh : (start u).blocks[root]? = none)
    (held : (stateOf start (x.cfg n) u).blocks[root]? = some block)
    (current : Store.getCurrentSlot config (stateOf start (x.cfg n) u) = Except.ok block.slot)
    (into : Store.getTimeIntoSlotMs config (stateOf start (x.cfg n) u) = Except.ok elapsed)
    (dueOk : getAttestationDueMs config fork = Except.ok due) (early : elapsed < due) :
    (stateOf start (x.cfg n) u).blockTimeliness[root]? = some true := by
  have key := @Execution.blockTimeliness_eq_true preset fork config checks sources ν κ _ signed
    sends _ (toExecution h) u n root block elapsed due
    (by simpa only [toExecution_start] using fresh)
    (by simpa only [worldOf_state, toExecution_world] using held)
    (by simpa only [worldOf_state, toExecution_world] using current)
    (by simpa only [worldOf_state, toExecution_world] using into) dueOk early
  simpa only [worldOf_state, toExecution_world] using key

end EthLib.Consensus.Models.Network
