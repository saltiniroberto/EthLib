module

public import EthLib.Consensus.Proofs.ForkChoice.BlockAgreement
public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.CheckpointConsistency
public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.ConfirmedCalls
public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.HistoricalStatements
public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.HonestHeads
public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.PinJustified
public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.QuorumReserve
public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.RootViability
public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.TargetCount
public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.TargetVotes
public import EthLib.Consensus.Proofs.ForkChoice.HonestDuties
public import EthLib.Consensus.Proofs.ForkChoice.RstsDuties
public import EthLib.Consensus.Proofs.ForkChoiceNetworkModel
public import EthLib.Consensus.Proofs.Models.Network.RstsMap

/-!
# Proofs: the premises of the end results over runs, read on runs of the rsts framework

Each definition of the network model that the end results over runs name is read on a run.

The reading says the same sentence, with the time, views, states and messages read off the run.

Each reading is equivalent to the definition at the execution that the map gives.

A script wrote this file from the statements of the definitions, as Lean elaborates them.
-/

@[expose] public section

namespace EthLib.Consensus.Models.Network

open Base Uint64 Models Serialization.Ssz SszType ConfirmedCalls

/-- Honest stores do not hold the parent of the anchor before the deadline.

It is read on a run of the rsts framework. -/
def AnchorParentAbsentOnRun
    {preset : Preset} {fork : Fork} {config : Config} {checks : SignatureChecks}
    {sources : BlockSources preset fork} {anchorState : BeaconState preset fork}
    {anchorBlock : BeaconBlock preset fork} {assignment : Assignment preset}
    {genesisTimeMs : UInt64} {start : ValidatorIndex → Store preset fork}
    (x : Framework.RealStsMulticastMultisetLog.Exec
      ((honestForkChoice config checks sources anchorState anchorBlock assignment
      genesisTimeMs).toRsts start))
    (last : ℕ) : Prop :=
  ∀ a ∈ honestOf x,
    ∀ (i : ℕ),
      timeOf x.lbl i ≤ last → (stateOf start (x.cfg i) a).blocks[anchorBlock.parentRoot]? = none

/-- The premise on the execution that the map gives is the premise read on the run. -/
theorem anchorParentAbsent_toExecution
    {preset : Preset} {fork : Fork} {config : Config} {checks : SignatureChecks}
    {sources : BlockSources preset fork} {anchorState : BeaconState preset fork}
    {anchorBlock : BeaconBlock preset fork} {assignment : Assignment preset}
    {genesisTimeMs : UInt64} {start : ValidatorIndex → Store preset fork}
    {x : Framework.RealStsMulticastMultisetLog.Exec
      ((honestForkChoice config checks sources anchorState anchorBlock assignment
      genesisTimeMs).toRsts start)}
    (h : Simulable x) (last : ℕ) : AnchorParentAbsent (J := honestOf x) (e := toExecution h) last ↔
        AnchorParentAbsentOnRun x last := by
  simp only [AnchorParentAbsent, AnchorParentAbsentOnRun, worldOf_state, toExecution_world,
    worldOf_time]

/-- Honest assignment duties agree with the committee windows read from each eligible head.

It is read on a run of the rsts framework. -/
def AssignmentWindowAgreementOnRun
    {preset : Preset} {fork : Fork} {config : Config} {checks : SignatureChecks}
    {sources : BlockSources preset fork} {anchorState : BeaconState preset fork}
    {anchorBlock : BeaconBlock preset fork} {assignment : Assignment preset}
    {genesisTimeMs : UInt64} {start : ValidatorIndex → Store preset fork}
    (x : Framework.RealStsMulticastMultisetLog.Exec
      ((honestForkChoice config checks sources anchorState anchorBlock assignment
      genesisTimeMs).toRsts start))
    (last : ℕ) : Prop :=
  ∀ w ∈ honestOf x,
    ∀ (k : ℕ),
      timeOf x.lbl k ≤ last →
        ∀ (head : ForkChoiceNode) (current first finish : Slot)
          (participants : Std.TreeSet ValidatorIndex compare),
          Store.getHead config (stateOf start (x.cfg k) w) = Except.ok head →
            Store.getCurrentSlot config (stateOf start (x.cfg k) w) = Except.ok current →
              finish < current →
                (∀ (headState : BeaconState preset fork),
                    (stateOf start (x.cfg k) w).blockState head.root = Except.ok headState →
                      UInt64.toNat (getCurrentEpoch headState) +
                            UInt64.toNat preset.MIN_SEED_LOOKAHEAD +
                          1 <
                        UInt64.toNat (computeEpochAtSlot preset first) +
                          UInt64.toNat preset.EPOCHS_PER_HISTORICAL_VECTOR) →
                  (stateOf start (x.cfg k) w).getCommitteesBetweenSlots head.root first finish =
                      Except.ok participants →
                    ∀ v ∈ honestOf x,
                      v ∈ participants ↔
                        ∃ (slot : Slot) (committeeIndex : CommitteeIndex),
                          first ≤ slot ∧
                            slot ≤ finish ∧ assignment.committee v slot = some committeeIndex

/-- The premise on the execution that the map gives is the premise read on the run. -/
theorem assignmentWindowAgreement_toExecution
    {preset : Preset} {fork : Fork} {config : Config} {checks : SignatureChecks}
    {sources : BlockSources preset fork} {anchorState : BeaconState preset fork}
    {anchorBlock : BeaconBlock preset fork} {assignment : Assignment preset}
    {genesisTimeMs : UInt64} {start : ValidatorIndex → Store preset fork}
    {x : Framework.RealStsMulticastMultisetLog.Exec
      ((honestForkChoice config checks sources anchorState anchorBlock assignment
      genesisTimeMs).toRsts start)}
    (h : Simulable x) (last : ℕ) :
    AssignmentWindowAgreement (J := honestOf x) (e := toExecution h) last ↔
        AssignmentWindowAgreementOnRun x last := by
  simp only [AssignmentWindowAgreement, AssignmentWindowAgreementOnRun, worldOf_state,
    toExecution_world, worldOf_time]

/-- Validated delayed blocks pass the receiver's remaining block-handler checks.

It is read on a run of the rsts framework. -/
def BlocksAdmittedOnRun
    {preset : Preset} {fork : Fork} {config : Config} {checks : SignatureChecks}
    {sources : BlockSources preset fork} {anchorState : BeaconState preset fork}
    {anchorBlock : BeaconBlock preset fork} {assignment : Assignment preset}
    {genesisTimeMs : UInt64} {start : ValidatorIndex → Store preset fork}
    (x : Framework.RealStsMulticastMultisetLog.Exec
      ((honestForkChoice config checks sources anchorState anchorBlock assignment
      genesisTimeMs).toRsts start))
    (GST : ℕ) (Δ : ℕ) (last : ℕ) : Prop :=
  ∀ v ∈ honestOf x,
    ∀ u ∈ honestOf x,
      ∀ (n k : ℕ),
        timeOf x.lbl k ≤ last →
          ∀ (signedBlock : SignedBeaconBlock preset fork) (blockRoot : Vector UInt8 32)
            (state : BeaconState preset fork),
            Message.block signedBlock ∈ viewOf (x.cfg n) v →
              (stateOf start (x.cfg n) v).blocks[blockRoot]? = some signedBlock.message →
                max (timeOf x.lbl n) GST + Δ ≤ timeOf x.lbl k →
                  UpToDate config checks sources (timeOf x.lbl k) (viewOf (x.cfg k) u)
                      (stateOf start (x.cfg k) u) →
                    SszType.hashTreeRoot signedBlock.message = Except.ok blockRoot →
                      Store.validateOnBlock config (stateOf start (x.cfg k) u) checks sources
                            signedBlock blockRoot =
                          Except.ok state →
                        ∃ (after : Store preset fork),
                          Store.onBlock config (stateOf start (x.cfg k) u) checks sources
                              signedBlock =
                            Except.ok after

/-- The premise on the execution that the map gives is the premise read on the run. -/
theorem blocksAdmitted_toExecution
    {preset : Preset} {fork : Fork} {config : Config} {checks : SignatureChecks}
    {sources : BlockSources preset fork} {anchorState : BeaconState preset fork}
    {anchorBlock : BeaconBlock preset fork} {assignment : Assignment preset}
    {genesisTimeMs : UInt64} {start : ValidatorIndex → Store preset fork}
    {x : Framework.RealStsMulticastMultisetLog.Exec
      ((honestForkChoice config checks sources anchorState anchorBlock assignment
      genesisTimeMs).toRsts start)}
    (h : Simulable x) (GST : ℕ) (Δ : ℕ) (last : ℕ) :
    BlocksAdmitted (J := honestOf x) (e := toExecution h) GST Δ last ↔
        BlocksAdmittedOnRun x GST Δ last := by
  simp only [BlocksAdmitted, BlocksAdmittedOnRun, worldOf_state, toExecution_world, worldOf_view,
    worldOf_time]

/-- Byzantine stake is below two thirds of the total in each state that counts later votes.

It is read on a run of the rsts framework. -/
def ByzantineCountedStakeOnRun
    {preset : Preset} {fork : Fork} {config : Config} {checks : SignatureChecks}
    {sources : BlockSources preset fork} {anchorState : BeaconState preset fork}
    {anchorBlock : BeaconBlock preset fork} {assignment : Assignment preset}
    {genesisTimeMs : UInt64} {start : ValidatorIndex → Store preset fork}
    (x : Framework.RealStsMulticastMultisetLog.Exec
      ((honestForkChoice config checks sources anchorState anchorBlock assignment
      genesisTimeMs).toRsts start))
    [DecidablePred (· ∈ honestOf x)] (epoch : Epoch) (first : ℕ)
    (last : ℕ) : Prop :=
  ∀ w ∈ honestOf x,
    ∀ (k : ℕ) (state : BeaconState preset fork) (total : Gwei),
      first ≤ timeOf x.lbl k →
        timeOf x.lbl k ≤ last →
          UpToDate config checks sources (timeOf x.lbl k) (viewOf (x.cfg k) w)
              (stateOf start (x.cfg k) w) →
            CountedState (stateOf start (x.cfg k) w) config state →
              epoch < getCurrentEpoch state →
                getTotalActiveBalance state = Except.ok total →
                  3 *
                      stake (fun (v : ValidatorIndex) => balanceAt state (UInt64.toNat v))
                        ({v ∈ quorumVoters state | v ∉ honestOf x}) <
                    2 * UInt64.toNat total

/-- The premise on the execution that the map gives is the premise read on the run. -/
theorem byzantineCountedStake_toExecution
    {preset : Preset} {fork : Fork} {config : Config} {checks : SignatureChecks}
    {sources : BlockSources preset fork} {anchorState : BeaconState preset fork}
    {anchorBlock : BeaconBlock preset fork} {assignment : Assignment preset}
    {genesisTimeMs : UInt64} {start : ValidatorIndex → Store preset fork}
    {x : Framework.RealStsMulticastMultisetLog.Exec
      ((honestForkChoice config checks sources anchorState anchorBlock assignment
      genesisTimeMs).toRsts start)}
    (h : Simulable x) [DecidablePred (· ∈ honestOf x)] (epoch : Epoch)
    (first : ℕ) (last : ℕ) :
    ByzantineCountedStake (J := honestOf x) (e := toExecution h) epoch first last ↔
        ByzantineCountedStakeOnRun x epoch first last := by
  simp only [ByzantineCountedStake, ByzantineCountedStakeOnRun, worldOf_state, toExecution_world,
    worldOf_view, worldOf_time]

/-- One call of the rule in a run of calls by one validator.

It is read on a run of the rsts framework. -/
def CallAtOnRun
    {preset : Preset} {fork : Fork} {config : Config} {checks : SignatureChecks}
    {sources : BlockSources preset fork} {anchorState : BeaconState preset fork}
    {anchorBlock : BeaconBlock preset fork} {assignment : Assignment preset}
    {genesisTimeMs : UInt64} {start : ValidatorIndex → Store preset fork}
    (x : Framework.RealStsMulticastMultisetLog.Exec
      ((honestForkChoice config checks sources anchorState anchorBlock assignment
      genesisTimeMs).toRsts start))
    (u : ValidatorIndex) (optimistic : ℕ → OptimisticStore preset fork) (events : List ℕ)
    (first : FastConfirmationStore) (i : ℕ) (n : ℕ) (fcr : FastConfirmationStore)
    (after : FastConfirmationStore) : Prop :=
  events[i]? = some n ∧
    List.foldlM
          (fun (fcr : FastConfirmationStore)
              (call : Store preset fork × OptimisticStore preset fork) =>
            Store.onFastConfirmation config call.1 call.2 fcr)
          first
          (List.map (fun (k : ℕ) => (stateOf start (x.cfg k) u, optimistic k))
            (List.take i events)) =
        Except.ok fcr ∧
      Store.onFastConfirmation config (stateOf start (x.cfg n) u) (optimistic n) fcr =
        Except.ok after

/-- The premise on the execution that the map gives is the premise read on the run. -/
theorem callAt_toExecution
    {preset : Preset} {fork : Fork} {config : Config} {checks : SignatureChecks}
    {sources : BlockSources preset fork} {anchorState : BeaconState preset fork}
    {anchorBlock : BeaconBlock preset fork} {assignment : Assignment preset}
    {genesisTimeMs : UInt64} {start : ValidatorIndex → Store preset fork}
    {x : Framework.RealStsMulticastMultisetLog.Exec
      ((honestForkChoice config checks sources anchorState anchorBlock assignment
      genesisTimeMs).toRsts start)}
    (h : Simulable x) (u : ValidatorIndex) (optimistic : ℕ → OptimisticStore preset fork)
    (events : List ℕ) (first : FastConfirmationStore) (i : ℕ) (n : ℕ) (fcr : FastConfirmationStore)
    (after : FastConfirmationStore) :
    CallAt (J := honestOf x) (e := toExecution h) u optimistic events first i n fcr after ↔
        CallAtOnRun x u optimistic events first i n fcr after := by
  simp only [CallAt, CallAtOnRun, worldOf_state, toExecution_world]

/-- Honest justified states up to time `last` bound each weight of the weak-head test by `cap`.

It is read on a run of the rsts framework. -/
def CheckpointHeadWeightCeilingOnRun
    {preset : Preset} {fork : Fork} {config : Config} {checks : SignatureChecks}
    {sources : BlockSources preset fork} {anchorState : BeaconState preset fork}
    {anchorBlock : BeaconBlock preset fork} {assignment : Assignment preset}
    {genesisTimeMs : UInt64} {start : ValidatorIndex → Store preset fork}
    (x : Framework.RealStsMulticastMultisetLog.Exec
      ((honestForkChoice config checks sources anchorState anchorBlock assignment
      genesisTimeMs).toRsts start))
    (cap : ℕ) (last : ℕ) : Prop :=
  ∀ w ∈ honestOf x,
    ∀ (k : ℕ) (state : BeaconState preset fork),
      timeOf x.lbl k ≤ last →
        (stateOf start (x.cfg k) w).checkpointState
              (stateOf start (x.cfg k) w).justifiedCheckpoint =
            Except.ok state →
          (stateOf start (x.cfg k) w).HeadWeightAtMost cap state

/-- The premise on the execution that the map gives is the premise read on the run. -/
theorem checkpointHeadWeightCeiling_toExecution
    {preset : Preset} {fork : Fork} {config : Config} {checks : SignatureChecks}
    {sources : BlockSources preset fork} {anchorState : BeaconState preset fork}
    {anchorBlock : BeaconBlock preset fork} {assignment : Assignment preset}
    {genesisTimeMs : UInt64} {start : ValidatorIndex → Store preset fork}
    {x : Framework.RealStsMulticastMultisetLog.Exec
      ((honestForkChoice config checks sources anchorState anchorBlock assignment
      genesisTimeMs).toRsts start)}
    (h : Simulable x) (cap : ℕ) (last : ℕ) :
    CheckpointHeadWeightCeiling (J := honestOf x) (e := toExecution h) cap last ↔
        CheckpointHeadWeightCeilingOnRun x cap last := by
  simp only [CheckpointHeadWeightCeiling, CheckpointHeadWeightCeilingOnRun, worldOf_state,
    toExecution_world, worldOf_time]

/-- Every honest checkpoint state read before the deadline has active stake at most the cap.

It is read on a run of the rsts framework. -/
def CheckpointStakeCeilingOnRun
    {preset : Preset} {fork : Fork} {config : Config} {checks : SignatureChecks}
    {sources : BlockSources preset fork} {anchorState : BeaconState preset fork}
    {anchorBlock : BeaconBlock preset fork} {assignment : Assignment preset}
    {genesisTimeMs : UInt64} {start : ValidatorIndex → Store preset fork}
    (x : Framework.RealStsMulticastMultisetLog.Exec
      ((honestForkChoice config checks sources anchorState anchorBlock assignment
      genesisTimeMs).toRsts start))
    (cap : ℕ) (last : ℕ) : Prop :=
  ∀ w ∈ honestOf x,
    ∀ (k : ℕ) (checkpoint : Checkpoint) (state : BeaconState preset fork),
      timeOf x.lbl k ≤ last →
        (stateOf start (x.cfg k) w).checkpointState checkpoint = Except.ok state →
          ActiveStakeAtMost cap state

/-- The premise on the execution that the map gives is the premise read on the run. -/
theorem checkpointStakeCeiling_toExecution
    {preset : Preset} {fork : Fork} {config : Config} {checks : SignatureChecks}
    {sources : BlockSources preset fork} {anchorState : BeaconState preset fork}
    {anchorBlock : BeaconBlock preset fork} {assignment : Assignment preset}
    {genesisTimeMs : UInt64} {start : ValidatorIndex → Store preset fork}
    {x : Framework.RealStsMulticastMultisetLog.Exec
      ((honestForkChoice config checks sources anchorState anchorBlock assignment
      genesisTimeMs).toRsts start)}
    (h : Simulable x) (cap : ℕ) (last : ℕ) :
    CheckpointStakeCeiling (J := honestOf x) (e := toExecution h) cap last ↔
        CheckpointStakeCeilingOnRun x cap last := by
  simp only [CheckpointStakeCeiling, CheckpointStakeCeilingOnRun, worldOf_state, toExecution_world,
    worldOf_time]

/-- Two honest stores have two runs from the anchor to held states that give direct-safety evidence.

It is read on a run of the rsts framework. -/
def CrossStoreDirectSafetyEvidenceOnRun
    {preset : Preset} {fork : Fork} {config : Config} {checks : SignatureChecks}
    {sources : BlockSources preset fork} {anchorState : BeaconState preset fork}
    {anchorBlock : BeaconBlock preset fork} {assignment : Assignment preset}
    {genesisTimeMs : UInt64} {start : ValidatorIndex → Store preset fork}
    (x : Framework.RealStsMulticastMultisetLog.Exec
      ((honestForkChoice config checks sources anchorState anchorBlock assignment
      genesisTimeMs).toRsts start))
    {g : ForkedBeaconState preset}
    (pre : Run config checks g { fork := fork, state := anchorState }) (time : ℕ) : Prop :=
  ∃ a ∈ honestOf x,
    ∃ b ∈ honestOf x,
      ∃ (i : ℕ) (j : ℕ),
        timeOf x.lbl i ≤ time ∧
          timeOf x.lbl j ≤ time ∧
            ∃ (second : Checkpoint),
              (second = (stateOf start (x.cfg j) b).justifiedCheckpoint ∨
                  second = (stateOf start (x.cfg j) b).unrealizedJustifiedCheckpoint) ∧
                (stateOf start (x.cfg i) a).finalizedCheckpoint.epoch ≤ second.epoch ∧
                  (stateOf start (x.cfg j) b).getCheckpointBlock second.root
                        (stateOf start (x.cfg i) a).finalizedCheckpoint.epoch ≠
                      Except.ok (stateOf start (x.cfg i) a).finalizedCheckpoint.root ∧
                    ∃ (stateA : BeaconState preset fork) (stateB : BeaconState preset fork) (left
                      :
                      Run config checks { fork := fork, state := anchorState }
                        { fork := fork, state := stateA })
                      (right :
                      Run config checks { fork := fork, state := anchorState }
                        { fork := fork, state := stateB })
                      (va : DirectSafety.TerminalView { fork := fork, state := stateA }) (vb :
                      DirectSafety.TerminalView { fork := fork, state := stateB }),
                      (∃ (r : Root), (stateOf start (x.cfg i) a).blockStates[r]? = some stateA) ∧
                        (∃ (r : Root),
                            (stateOf start (x.cfg j) b).blockStates[r]? = some stateB) ∧
                          va.state.finalizedCheckpoint =
                              (stateOf start (x.cfg i) a).finalizedCheckpoint ∧
                            vb.state.currentJustifiedCheckpoint = second ∧
                              DirectSafety.AccountableOrHashEvidence pre left right
                                (UInt64.toNat second.epoch)

/-- The premise on the execution that the map gives is the premise read on the run. -/
theorem crossStoreDirectSafetyEvidence_toExecution
    {preset : Preset} {fork : Fork} {config : Config} {checks : SignatureChecks}
    {sources : BlockSources preset fork} {anchorState : BeaconState preset fork}
    {anchorBlock : BeaconBlock preset fork} {assignment : Assignment preset}
    {genesisTimeMs : UInt64} {start : ValidatorIndex → Store preset fork}
    {x : Framework.RealStsMulticastMultisetLog.Exec
      ((honestForkChoice config checks sources anchorState anchorBlock assignment
      genesisTimeMs).toRsts start)}
    (h : Simulable x) {g : ForkedBeaconState preset}
    (pre : Run config checks g { fork := fork, state := anchorState }) (time : ℕ) :
    CrossStoreDirectSafetyEvidence (J := honestOf x) (e := toExecution h) (g := g) pre time ↔
        CrossStoreDirectSafetyEvidenceOnRun x (g := g) pre time := by
  simp only [CrossStoreDirectSafetyEvidence, CrossStoreDirectSafetyEvidenceOnRun, worldOf_state,
    toExecution_world, worldOf_time]

/-- Two honest stores hold different justified checkpoints of one epoch, with evidence.

It is read on a run of the rsts framework. -/
def CrossStoreJustifiedEvidenceOnRun
    {preset : Preset} {fork : Fork} {config : Config} {checks : SignatureChecks}
    {sources : BlockSources preset fork} {anchorState : BeaconState preset fork}
    {anchorBlock : BeaconBlock preset fork} {assignment : Assignment preset}
    {genesisTimeMs : UInt64} {start : ValidatorIndex → Store preset fork}
    (x : Framework.RealStsMulticastMultisetLog.Exec
      ((honestForkChoice config checks sources anchorState anchorBlock assignment
      genesisTimeMs).toRsts start))
    {g : ForkedBeaconState preset}
    (pre : Run config checks g { fork := fork, state := anchorState }) (time : ℕ) : Prop :=
  ∃ a ∈ honestOf x,
    ∃ b ∈ honestOf x,
      ∃ (i : ℕ) (j : ℕ),
        timeOf x.lbl i ≤ time ∧
          timeOf x.lbl j ≤ time ∧
            ∃ (first : Checkpoint) (second : Checkpoint),
              (first = (stateOf start (x.cfg i) a).justifiedCheckpoint ∨
                  first = (stateOf start (x.cfg i) a).unrealizedJustifiedCheckpoint) ∧
                (second = (stateOf start (x.cfg j) b).justifiedCheckpoint ∨
                    second = (stateOf start (x.cfg j) b).unrealizedJustifiedCheckpoint) ∧
                  first.epoch = second.epoch ∧
                    first ≠ second ∧
                      ∃ (stateA : BeaconState preset fork) (stateB : BeaconState preset fork)
                        (left :
                        Run config checks { fork := fork, state := anchorState }
                          { fork := fork, state := stateA })
                        (right :
                        Run config checks { fork := fork, state := anchorState }
                          { fork := fork, state := stateB })
                        (va : DirectSafety.TerminalView { fork := fork, state := stateA }) (vb :
                        DirectSafety.TerminalView { fork := fork, state := stateB }),
                        (∃ (r : Root),
                            (stateOf start (x.cfg i) a).blockStates[r]? = some stateA) ∧
                          (∃ (r : Root),
                              (stateOf start (x.cfg j) b).blockStates[r]? = some stateB) ∧
                            va.state.currentJustifiedCheckpoint = first ∧
                              vb.state.currentJustifiedCheckpoint = second ∧
                                DirectSafety.AccountableOrHashEvidence pre left right
                                  (UInt64.toNat first.epoch)

/-- The premise on the execution that the map gives is the premise read on the run. -/
theorem crossStoreJustifiedEvidence_toExecution
    {preset : Preset} {fork : Fork} {config : Config} {checks : SignatureChecks}
    {sources : BlockSources preset fork} {anchorState : BeaconState preset fork}
    {anchorBlock : BeaconBlock preset fork} {assignment : Assignment preset}
    {genesisTimeMs : UInt64} {start : ValidatorIndex → Store preset fork}
    {x : Framework.RealStsMulticastMultisetLog.Exec
      ((honestForkChoice config checks sources anchorState anchorBlock assignment
      genesisTimeMs).toRsts start)}
    (h : Simulable x) {g : ForkedBeaconState preset}
    (pre : Run config checks g { fork := fork, state := anchorState }) (time : ℕ) :
    CrossStoreJustifiedEvidence (J := honestOf x) (e := toExecution h) (g := g) pre time ↔
        CrossStoreJustifiedEvidenceOnRun x (g := g) pre time := by
  simp only [CrossStoreJustifiedEvidence, CrossStoreJustifiedEvidenceOnRun, worldOf_state,
    toExecution_world, worldOf_time]

/-- Each up-to-date honest store with an early justified checkpoint has it comparable with the root.

It is read on a run of the rsts framework. -/
def EarlyJustifiedConsistentOnRun
    {preset : Preset} {fork : Fork} {config : Config} {checks : SignatureChecks}
    {sources : BlockSources preset fork} {anchorState : BeaconState preset fork}
    {anchorBlock : BeaconBlock preset fork} {assignment : Assignment preset}
    {genesisTimeMs : UInt64} {start : ValidatorIndex → Store preset fork}
    (x : Framework.RealStsMulticastMultisetLog.Exec
      ((honestForkChoice config checks sources anchorState anchorBlock assignment
      genesisTimeMs).toRsts start))
    (root : Root) (epoch : Epoch) (first : ℕ) (last : ℕ) : Prop :=
  ∀ w ∈ honestOf x,
    ∀ (k : ℕ),
      first ≤ timeOf x.lbl k →
        timeOf x.lbl k ≤ last →
          UpToDate config checks sources (timeOf x.lbl k) (viewOf (x.cfg k) w)
              (stateOf start (x.cfg k) w) →
            (stateOf start (x.cfg k) w).justifiedCheckpoint.epoch ≤ epoch →
              (stateOf start (x.cfg k) w).isAncestor
                    { root := (stateOf start (x.cfg k) w).justifiedCheckpoint.root }
                    { root := root } =
                  Except.ok true ∨
                (stateOf start (x.cfg k) w).isAncestor { root := root }
                    { root := (stateOf start (x.cfg k) w).justifiedCheckpoint.root } =
                  Except.ok true

/-- The premise on the execution that the map gives is the premise read on the run. -/
theorem earlyJustifiedConsistent_toExecution
    {preset : Preset} {fork : Fork} {config : Config} {checks : SignatureChecks}
    {sources : BlockSources preset fork} {anchorState : BeaconState preset fork}
    {anchorBlock : BeaconBlock preset fork} {assignment : Assignment preset}
    {genesisTimeMs : UInt64} {start : ValidatorIndex → Store preset fork}
    {x : Framework.RealStsMulticastMultisetLog.Exec
      ((honestForkChoice config checks sources anchorState anchorBlock assignment
      genesisTimeMs).toRsts start)}
    (h : Simulable x) (root : Root) (epoch : Epoch) (first : ℕ) (last : ℕ) :
    EarlyJustifiedConsistent (J := honestOf x) (e := toExecution h) root epoch first last ↔
        EarlyJustifiedConsistentOnRun x root epoch first last := by
  simp only [EarlyJustifiedConsistent, EarlyJustifiedConsistentOnRun, worldOf_state,
    toExecution_world, worldOf_view, worldOf_time]

/-- All honest stores hold only blocks with nonzero state roots through the horizon.

It is read on a run of the rsts framework. -/
def HeldBlockStateRootsNonzeroOnRun
    {preset : Preset} {fork : Fork} {config : Config} {checks : SignatureChecks}
    {sources : BlockSources preset fork} {anchorState : BeaconState preset fork}
    {anchorBlock : BeaconBlock preset fork} {assignment : Assignment preset}
    {genesisTimeMs : UInt64} {start : ValidatorIndex → Store preset fork}
    (x : Framework.RealStsMulticastMultisetLog.Exec
      ((honestForkChoice config checks sources anchorState anchorBlock assignment
      genesisTimeMs).toRsts start))
    (last : ℕ) : Prop :=
  ∀ w ∈ honestOf x,
    ∀ (k : ℕ), timeOf x.lbl k ≤ last → HeldStateRootsNonzero (stateOf start (x.cfg k) w)

/-- The premise on the execution that the map gives is the premise read on the run. -/
theorem heldBlockStateRootsNonzero_toExecution
    {preset : Preset} {fork : Fork} {config : Config} {checks : SignatureChecks}
    {sources : BlockSources preset fork} {anchorState : BeaconState preset fork}
    {anchorBlock : BeaconBlock preset fork} {assignment : Assignment preset}
    {genesisTimeMs : UInt64} {start : ValidatorIndex → Store preset fork}
    {x : Framework.RealStsMulticastMultisetLog.Exec
      ((honestForkChoice config checks sources anchorState anchorBlock assignment
      genesisTimeMs).toRsts start)}
    (h : Simulable x) (last : ℕ) :
    HeldBlockStateRootsNonzero (J := honestOf x) (e := toExecution h) last ↔
        HeldBlockStateRootsNonzeroOnRun x last := by
  simp only [HeldBlockStateRootsNonzero, HeldBlockStateRootsNonzeroOnRun, worldOf_state,
    toExecution_world, worldOf_time]

/-- Every run to a held state meets direct safety's stake floor at the selected epoch horizon.

It is read on a run of the rsts framework. -/
def HeldRunStakeFloorOnRun
    {preset : Preset} {fork : Fork} {config : Config} {checks : SignatureChecks}
    {sources : BlockSources preset fork} {anchorState : BeaconState preset fork}
    {anchorBlock : BeaconBlock preset fork} {assignment : Assignment preset}
    {genesisTimeMs : UInt64} {start : ValidatorIndex → Store preset fork}
    (x : Framework.RealStsMulticastMultisetLog.Exec
      ((honestForkChoice config checks sources anchorState anchorBlock assignment
      genesisTimeMs).toRsts start))
    {g : ForkedBeaconState preset}
    (pre : Run config checks g { fork := fork, state := anchorState }) (horizon : Epoch) (last : ℕ)
    : Prop :=
  ∀ w ∈ honestOf x,
    ∀ (k : ℕ),
      timeOf x.lbl k ≤ last →
        ∀ (root : Root) (state : BeaconState preset fork),
          (stateOf start (x.cfg k) w).blockStates[root]? = some state →
            ∀
              (tail :
                Run config checks { fork := fork, state := anchorState }
                  { fork := fork, state := state }),
              DirectSafety.EnoughStake (pre.append tail) (UInt64.toNat horizon)

/-- The premise on the execution that the map gives is the premise read on the run. -/
theorem heldRunStakeFloor_toExecution
    {preset : Preset} {fork : Fork} {config : Config} {checks : SignatureChecks}
    {sources : BlockSources preset fork} {anchorState : BeaconState preset fork}
    {anchorBlock : BeaconBlock preset fork} {assignment : Assignment preset}
    {genesisTimeMs : UInt64} {start : ValidatorIndex → Store preset fork}
    {x : Framework.RealStsMulticastMultisetLog.Exec
      ((honestForkChoice config checks sources anchorState anchorBlock assignment
      genesisTimeMs).toRsts start)}
    (h : Simulable x) {g : ForkedBeaconState preset}
    (pre : Run config checks g { fork := fork, state := anchorState }) (horizon : Epoch) (last : ℕ)
    : HeldRunStakeFloor (J := honestOf x) (e := toExecution h) (g := g) pre horizon last ↔
        HeldRunStakeFloorOnRun x (g := g) pre horizon last := by
  simp only [HeldRunStakeFloor, HeldRunStakeFloorOnRun, worldOf_state, toExecution_world,
    worldOf_time]

/-- An honest finality conflicts with a held state's justification, with evidence from two runs.

It is read on a run of the rsts framework. -/
def HeldStateFinalityEvidenceOnRun
    {preset : Preset} {fork : Fork} {config : Config} {checks : SignatureChecks}
    {sources : BlockSources preset fork} {anchorState : BeaconState preset fork}
    {anchorBlock : BeaconBlock preset fork} {assignment : Assignment preset}
    {genesisTimeMs : UInt64} {start : ValidatorIndex → Store preset fork}
    (x : Framework.RealStsMulticastMultisetLog.Exec
      ((honestForkChoice config checks sources anchorState anchorBlock assignment
      genesisTimeMs).toRsts start))
    {g : ForkedBeaconState preset}
    (pre : Run config checks g { fork := fork, state := anchorState }) (time : ℕ) : Prop :=
  ∃ a ∈ honestOf x,
    ∃ b ∈ honestOf x,
      ∃ (i : ℕ) (j : ℕ),
        timeOf x.lbl i ≤ time ∧
          timeOf x.lbl j ≤ time ∧
            ∃ (stateA : BeaconState preset fork) (stateB : BeaconState preset fork) (left :
              Run config checks { fork := fork, state := anchorState }
                { fork := fork, state := stateA })
              (right :
              Run config checks { fork := fork, state := anchorState }
                { fork := fork, state := stateB })
              (va : DirectSafety.TerminalView { fork := fork, state := stateA }) (vb :
              DirectSafety.TerminalView { fork := fork, state := stateB }),
              (∃ (r : Root), (stateOf start (x.cfg i) a).blockStates[r]? = some stateA) ∧
                (∃ (r : Root), (stateOf start (x.cfg j) b).blockStates[r]? = some stateB) ∧
                  va.state.finalizedCheckpoint = (stateOf start (x.cfg i) a).finalizedCheckpoint ∧
                    vb.state.currentJustifiedCheckpoint = stateB.currentJustifiedCheckpoint ∧
                      (stateOf start (x.cfg i) a).finalizedCheckpoint.epoch ≤
                          stateB.currentJustifiedCheckpoint.epoch ∧
                        (stateOf start (x.cfg j) b).getCheckpointBlock
                              stateB.currentJustifiedCheckpoint.root
                              (stateOf start (x.cfg i) a).finalizedCheckpoint.epoch ≠
                            Except.ok (stateOf start (x.cfg i) a).finalizedCheckpoint.root ∧
                          DirectSafety.AccountableOrHashEvidence pre left right
                            (UInt64.toNat stateB.currentJustifiedCheckpoint.epoch)

/-- The premise on the execution that the map gives is the premise read on the run. -/
theorem heldStateFinalityEvidence_toExecution
    {preset : Preset} {fork : Fork} {config : Config} {checks : SignatureChecks}
    {sources : BlockSources preset fork} {anchorState : BeaconState preset fork}
    {anchorBlock : BeaconBlock preset fork} {assignment : Assignment preset}
    {genesisTimeMs : UInt64} {start : ValidatorIndex → Store preset fork}
    {x : Framework.RealStsMulticastMultisetLog.Exec
      ((honestForkChoice config checks sources anchorState anchorBlock assignment
      genesisTimeMs).toRsts start)}
    (h : Simulable x) {g : ForkedBeaconState preset}
    (pre : Run config checks g { fork := fork, state := anchorState }) (time : ℕ) :
    HeldStateFinalityEvidence (J := honestOf x) (e := toExecution h) (g := g) pre time ↔
        HeldStateFinalityEvidenceOnRun x (g := g) pre time := by
  simp only [HeldStateFinalityEvidence, HeldStateFinalityEvidenceOnRun, worldOf_state,
    toExecution_world, worldOf_time]

/-- Every held honest state remains before the next configured fork through the horizon.

It is read on a run of the rsts framework. -/
def HeldStatesBeforeUpgradeOnRun
    {preset : Preset} {fork : Fork} {config : Config} {checks : SignatureChecks}
    {sources : BlockSources preset fork} {anchorState : BeaconState preset fork}
    {anchorBlock : BeaconBlock preset fork} {assignment : Assignment preset}
    {genesisTimeMs : UInt64} {start : ValidatorIndex → Store preset fork}
    (x : Framework.RealStsMulticastMultisetLog.Exec
      ((honestForkChoice config checks sources anchorState anchorBlock assignment
      genesisTimeMs).toRsts start))
    (last : ℕ) : Prop :=
  ∀ w ∈ honestOf x,
    ∀ (k : ℕ),
      timeOf x.lbl k ≤ last →
        ∀ next ∈ config.nextFork fork,
          ∀ (root : Root) (state : BeaconState preset fork),
            (stateOf start (x.cfg k) w).blockStates[root]? = some state →
              UInt64.toNat state.slot < UInt64.toNat next.2 * UInt64.toNat preset.SLOTS_PER_EPOCH

/-- The premise on the execution that the map gives is the premise read on the run. -/
theorem heldStatesBeforeUpgrade_toExecution
    {preset : Preset} {fork : Fork} {config : Config} {checks : SignatureChecks}
    {sources : BlockSources preset fork} {anchorState : BeaconState preset fork}
    {anchorBlock : BeaconBlock preset fork} {assignment : Assignment preset}
    {genesisTimeMs : UInt64} {start : ValidatorIndex → Store preset fork}
    {x : Framework.RealStsMulticastMultisetLog.Exec
      ((honestForkChoice config checks sources anchorState anchorBlock assignment
      genesisTimeMs).toRsts start)}
    (h : Simulable x) (last : ℕ) :
    HeldStatesBeforeUpgrade (J := honestOf x) (e := toExecution h) last ↔
        HeldStatesBeforeUpgradeOnRun x last := by
  simp only [HeldStatesBeforeUpgrade, HeldStatesBeforeUpgradeOnRun, worldOf_state,
    toExecution_world, worldOf_time]

/-- Eligible held terminal states have more than three halves of one balance increment in stake.

It is read on a run of the rsts framework. -/
def HeldTerminalStakeFloorOnRun
    {preset : Preset} {fork : Fork} {config : Config} {checks : SignatureChecks}
    {sources : BlockSources preset fork} {anchorState : BeaconState preset fork}
    {anchorBlock : BeaconBlock preset fork} {assignment : Assignment preset}
    {genesisTimeMs : UInt64} {start : ValidatorIndex → Store preset fork}
    (x : Framework.RealStsMulticastMultisetLog.Exec
      ((honestForkChoice config checks sources anchorState anchorBlock assignment
      genesisTimeMs).toRsts start))
    (horizon : Epoch) (last : ℕ) : Prop :=
  ∀ w ∈ honestOf x,
    ∀ (k : ℕ),
      timeOf x.lbl k ≤ last →
        ∀ (root : Root) (state : BeaconState preset fork),
          (stateOf start (x.cfg k) w).blockStates[root]? = some state →
            UInt64.toNat (getCurrentEpoch state) ≤ UInt64.toNat horizon + 1 →
              GENESIS_EPOCH + 1 < getCurrentEpoch state →
                3 * UInt64.toNat preset.EFFECTIVE_BALANCE_INCREMENT <
                  2 * stake (DirectSafety.effectiveWeight state) (DirectSafety.activeKeys state)

/-- The premise on the execution that the map gives is the premise read on the run. -/
theorem heldTerminalStakeFloor_toExecution
    {preset : Preset} {fork : Fork} {config : Config} {checks : SignatureChecks}
    {sources : BlockSources preset fork} {anchorState : BeaconState preset fork}
    {anchorBlock : BeaconBlock preset fork} {assignment : Assignment preset}
    {genesisTimeMs : UInt64} {start : ValidatorIndex → Store preset fork}
    {x : Framework.RealStsMulticastMultisetLog.Exec
      ((honestForkChoice config checks sources anchorState anchorBlock assignment
      genesisTimeMs).toRsts start)}
    (h : Simulable x) (horizon : Epoch) (last : ℕ) :
    HeldTerminalStakeFloor (J := honestOf x) (e := toExecution h) horizon last ↔
        HeldTerminalStakeFloorOnRun x horizon last := by
  simp only [HeldTerminalStakeFloor, HeldTerminalStakeFloorOnRun, worldOf_state, toExecution_world,
    worldOf_time]

/-- An honest store has two runs from the anchor to held states that give direct-safety evidence.

It is read on a run of the rsts framework. -/
def HistoricalDirectSafetyEvidenceOnRun
    {preset : Preset} {fork : Fork} {config : Config} {checks : SignatureChecks}
    {sources : BlockSources preset fork} {anchorState : BeaconState preset fork}
    {anchorBlock : BeaconBlock preset fork} {assignment : Assignment preset}
    {genesisTimeMs : UInt64} {start : ValidatorIndex → Store preset fork}
    (x : Framework.RealStsMulticastMultisetLog.Exec
      ((honestForkChoice config checks sources anchorState anchorBlock assignment
      genesisTimeMs).toRsts start))
    {g : ForkedBeaconState preset}
    (pre : Run config checks g { fork := fork, state := anchorState }) (time : ℕ) : Prop :=
  ∃ w ∈ honestOf x,
    ∃ (i : ℕ) (k : ℕ),
      i ≤ k ∧
        timeOf x.lbl k ≤ time ∧
          (stateOf start (x.cfg i) w).finalizedCheckpoint.epoch ≤
              (stateOf start (x.cfg k) w).justifiedCheckpoint.epoch ∧
            (stateOf start (x.cfg k) w).getCheckpointBlock
                  (stateOf start (x.cfg k) w).justifiedCheckpoint.root
                  (stateOf start (x.cfg i) w).finalizedCheckpoint.epoch ≠
                Except.ok (stateOf start (x.cfg i) w).finalizedCheckpoint.root ∧
              ∃ (stateA : BeaconState preset fork) (stateB : BeaconState preset fork) (left :
                Run config checks { fork := fork, state := anchorState }
                  { fork := fork, state := stateA })
                (right :
                Run config checks { fork := fork, state := anchorState }
                  { fork := fork, state := stateB })
                (va : DirectSafety.TerminalView { fork := fork, state := stateA }) (vb :
                DirectSafety.TerminalView { fork := fork, state := stateB }),
                (∃ (r : Root), (stateOf start (x.cfg i) w).blockStates[r]? = some stateA) ∧
                  (∃ (r : Root), (stateOf start (x.cfg k) w).blockStates[r]? = some stateB) ∧
                    va.state.finalizedCheckpoint =
                        (stateOf start (x.cfg i) w).finalizedCheckpoint ∧
                      vb.state.currentJustifiedCheckpoint =
                          (stateOf start (x.cfg k) w).justifiedCheckpoint ∧
                        DirectSafety.AccountableOrHashEvidence pre left right
                          (UInt64.toNat (stateOf start (x.cfg k) w).justifiedCheckpoint.epoch)

/-- The premise on the execution that the map gives is the premise read on the run. -/
theorem historicalDirectSafetyEvidence_toExecution
    {preset : Preset} {fork : Fork} {config : Config} {checks : SignatureChecks}
    {sources : BlockSources preset fork} {anchorState : BeaconState preset fork}
    {anchorBlock : BeaconBlock preset fork} {assignment : Assignment preset}
    {genesisTimeMs : UInt64} {start : ValidatorIndex → Store preset fork}
    {x : Framework.RealStsMulticastMultisetLog.Exec
      ((honestForkChoice config checks sources anchorState anchorBlock assignment
      genesisTimeMs).toRsts start)}
    (h : Simulable x) {g : ForkedBeaconState preset}
    (pre : Run config checks g { fork := fork, state := anchorState }) (time : ℕ) :
    HistoricalDirectSafetyEvidence (J := honestOf x) (e := toExecution h) (g := g) pre time ↔
        HistoricalDirectSafetyEvidenceOnRun x (g := g) pre time := by
  simp only [HistoricalDirectSafetyEvidence, HistoricalDirectSafetyEvidenceOnRun, worldOf_state,
    toExecution_world, worldOf_time]

/-- Two honest stores collide on one root, by a time.

It is read on a run of the rsts framework. -/
def HonestCollisionOnRun
    {preset : Preset} {fork : Fork} {config : Config} {checks : SignatureChecks}
    {sources : BlockSources preset fork} {anchorState : BeaconState preset fork}
    {anchorBlock : BeaconBlock preset fork} {assignment : Assignment preset}
    {genesisTimeMs : UInt64} {start : ValidatorIndex → Store preset fork}
    (x : Framework.RealStsMulticastMultisetLog.Exec
      ((honestForkChoice config checks sources anchorState anchorBlock assignment
      genesisTimeMs).toRsts start))
    (time : ℕ) : Prop :=
  ∃ a ∈ honestOf x,
    ∃ b ∈ honestOf x,
      ∃ (i : ℕ) (j : ℕ),
        timeOf x.lbl i ≤ time ∧
          timeOf x.lbl j ≤ time ∧
            ∃ (r : Root) (evidence : Root × BeaconBlock preset fork × BeaconBlock preset fork),
              (stateOf start (x.cfg i) a).findBlockCollision (stateOf start (x.cfg j) b) [r] =
                some evidence

/-- The premise on the execution that the map gives is the premise read on the run. -/
theorem honestCollision_toExecution
    {preset : Preset} {fork : Fork} {config : Config} {checks : SignatureChecks}
    {sources : BlockSources preset fork} {anchorState : BeaconState preset fork}
    {anchorBlock : BeaconBlock preset fork} {assignment : Assignment preset}
    {genesisTimeMs : UInt64} {start : ValidatorIndex → Store preset fork}
    {x : Framework.RealStsMulticastMultisetLog.Exec
      ((honestForkChoice config checks sources anchorState anchorBlock assignment
      genesisTimeMs).toRsts start)}
    (h : Simulable x) (time : ℕ) : HonestCollision (J := honestOf x) (e := toExecution h) time ↔
        HonestCollisionOnRun x time := by
  simp only [HonestCollision, HonestCollisionOnRun, worldOf_state, toExecution_world, worldOf_time]

/-- No honest validator has a true slashed flag in a counted state through the horizon.

It is read on a run of the rsts framework. -/
def HonestCountedStatesUnslashedOnRun
    {preset : Preset} {fork : Fork} {config : Config} {checks : SignatureChecks}
    {sources : BlockSources preset fork} {anchorState : BeaconState preset fork}
    {anchorBlock : BeaconBlock preset fork} {assignment : Assignment preset}
    {genesisTimeMs : UInt64} {start : ValidatorIndex → Store preset fork}
    (x : Framework.RealStsMulticastMultisetLog.Exec
      ((honestForkChoice config checks sources anchorState anchorBlock assignment
      genesisTimeMs).toRsts start))
    (last : ℕ) : Prop :=
  ∀ w ∈ honestOf x,
    ∀ (k : ℕ) (state : BeaconState preset fork),
      timeOf x.lbl k ≤ last →
        CountedState (stateOf start (x.cfg k) w) config state →
          ∀ v ∈ honestOf x, (slashedFlagAt state (UInt64.toNat v)).getD false = false

/-- The premise on the execution that the map gives is the premise read on the run. -/
theorem honestCountedStatesUnslashed_toExecution
    {preset : Preset} {fork : Fork} {config : Config} {checks : SignatureChecks}
    {sources : BlockSources preset fork} {anchorState : BeaconState preset fork}
    {anchorBlock : BeaconBlock preset fork} {assignment : Assignment preset}
    {genesisTimeMs : UInt64} {start : ValidatorIndex → Store preset fork}
    {x : Framework.RealStsMulticastMultisetLog.Exec
      ((honestForkChoice config checks sources anchorState anchorBlock assignment
      genesisTimeMs).toRsts start)}
    (h : Simulable x) (last : ℕ) :
    HonestCountedStatesUnslashed (J := honestOf x) (e := toExecution h) last ↔
        HonestCountedStatesUnslashedOnRun x last := by
  simp only [HonestCountedStatesUnslashed, HonestCountedStatesUnslashedOnRun, worldOf_state,
    toExecution_world, worldOf_time]

/-- Every up-to-date honest head descends from the root throughout the half-open time interval.

It is read on a run of the rsts framework. -/
def HonestHeadsCoverOnRun
    {preset : Preset} {fork : Fork} {config : Config} {checks : SignatureChecks}
    {sources : BlockSources preset fork} {anchorState : BeaconState preset fork}
    {anchorBlock : BeaconBlock preset fork} {assignment : Assignment preset}
    {genesisTimeMs : UInt64} {start : ValidatorIndex → Store preset fork}
    (x : Framework.RealStsMulticastMultisetLog.Exec
      ((honestForkChoice config checks sources anchorState anchorBlock assignment
      genesisTimeMs).toRsts start))
    (root : Root) (first : ℕ) (last : ℕ) : Prop :=
  ∀ (earlier : ℕ),
    first ≤ earlier →
      earlier < last →
        ∀ a ∈ honestOf x,
          ∀ (i : ℕ) (hd : ForkChoiceNode),
            timeOf x.lbl i = earlier →
              UpToDate config checks sources (timeOf x.lbl i) (viewOf (x.cfg i) a)
                  (stateOf start (x.cfg i) a) →
                Store.getHead config (stateOf start (x.cfg i) a) = Except.ok hd →
                  (stateOf start (x.cfg i) a).isAncestor hd { root := root } = Except.ok true

/-- The premise on the execution that the map gives is the premise read on the run. -/
theorem honestHeadsCover_toExecution
    {preset : Preset} {fork : Fork} {config : Config} {checks : SignatureChecks}
    {sources : BlockSources preset fork} {anchorState : BeaconState preset fork}
    {anchorBlock : BeaconBlock preset fork} {assignment : Assignment preset}
    {genesisTimeMs : UInt64} {start : ValidatorIndex → Store preset fork}
    {x : Framework.RealStsMulticastMultisetLog.Exec
      ((honestForkChoice config checks sources anchorState anchorBlock assignment
      genesisTimeMs).toRsts start)}
    (h : Simulable x) (root : Root) (first : ℕ) (last : ℕ) :
    HonestHeadsCover (J := honestOf x) (e := toExecution h) root first last ↔
        HonestHeadsCoverOnRun x root first last := by
  simp only [HonestHeadsCover, HonestHeadsCoverOnRun, worldOf_state, toExecution_world,
    worldOf_view, worldOf_time]

/-- Honest stores have current epochs within the approved horizon.

It is read on a run of the rsts framework. -/
def HonestStoreEpochsBoundedOnRun
    {preset : Preset} {fork : Fork} {config : Config} {checks : SignatureChecks}
    {sources : BlockSources preset fork} {anchorState : BeaconState preset fork}
    {anchorBlock : BeaconBlock preset fork} {assignment : Assignment preset}
    {genesisTimeMs : UInt64} {start : ValidatorIndex → Store preset fork}
    (x : Framework.RealStsMulticastMultisetLog.Exec
      ((honestForkChoice config checks sources anchorState anchorBlock assignment
      genesisTimeMs).toRsts start))
    (horizon : Epoch) (last : ℕ) : Prop :=
  ∀ w ∈ honestOf x,
    ∀ (k : ℕ) (epoch : Epoch),
      timeOf x.lbl k ≤ last →
        Store.getCurrentStoreEpoch config (stateOf start (x.cfg k) w) = Except.ok epoch →
          epoch ≤ horizon

/-- The premise on the execution that the map gives is the premise read on the run. -/
theorem honestStoreEpochsBounded_toExecution
    {preset : Preset} {fork : Fork} {config : Config} {checks : SignatureChecks}
    {sources : BlockSources preset fork} {anchorState : BeaconState preset fork}
    {anchorBlock : BeaconBlock preset fork} {assignment : Assignment preset}
    {genesisTimeMs : UInt64} {start : ValidatorIndex → Store preset fork}
    {x : Framework.RealStsMulticastMultisetLog.Exec
      ((honestForkChoice config checks sources anchorState anchorBlock assignment
      genesisTimeMs).toRsts start)}
    (h : Simulable x) (horizon : Epoch) (last : ℕ) :
    HonestStoreEpochsBounded (J := honestOf x) (e := toExecution h) horizon last ↔
        HonestStoreEpochsBoundedOnRun x horizon last := by
  simp only [HonestStoreEpochsBounded, HonestStoreEpochsBoundedOnRun, worldOf_state,
    toExecution_world, worldOf_time]

/-- Each up-to-date honest store whose justified checkpoint is after an epoch has an honest signer.

It is read on a run of the rsts framework. -/
def JustifiedHonestlySignedOnRun
    {preset : Preset} {fork : Fork} {config : Config} {checks : SignatureChecks}
    {sources : BlockSources preset fork} {anchorState : BeaconState preset fork}
    {anchorBlock : BeaconBlock preset fork} {assignment : Assignment preset}
    {genesisTimeMs : UInt64} {start : ValidatorIndex → Store preset fork}
    (x : Framework.RealStsMulticastMultisetLog.Exec
      ((honestForkChoice config checks sources anchorState anchorBlock assignment
      genesisTimeMs).toRsts start))
    (epoch : Epoch) (first : ℕ) (last : ℕ) : Prop :=
  ∀ w ∈ honestOf x,
    ∀ (k : ℕ) (slot : Slot),
      first ≤ timeOf x.lbl k →
        timeOf x.lbl k ≤ last →
          UpToDate config checks sources (timeOf x.lbl k) (viewOf (x.cfg k) w)
              (stateOf start (x.cfg k) w) →
            Store.getCurrentSlot config (stateOf start (x.cfg k) w) = Except.ok slot →
              epoch < (stateOf start (x.cfg k) w).justifiedCheckpoint.epoch →
                ∃ v ∈ honestOf x,
                  ∃ (i : ℕ),
                    timeOf x.lbl i ≤ timeOf x.lbl k ∧
                      ∃ m ∈ sentOf (x.cfg i),
                        ∃ (data : AttestationData),
                          (v, data) ∈ statements config checks anchorState anchorBlock m ∧
                            data.target = (stateOf start (x.cfg k) w).justifiedCheckpoint ∧
                              data.slot < slot

/-- The premise on the execution that the map gives is the premise read on the run. -/
theorem justifiedHonestlySigned_toExecution
    {preset : Preset} {fork : Fork} {config : Config} {checks : SignatureChecks}
    {sources : BlockSources preset fork} {anchorState : BeaconState preset fork}
    {anchorBlock : BeaconBlock preset fork} {assignment : Assignment preset}
    {genesisTimeMs : UInt64} {start : ValidatorIndex → Store preset fork}
    {x : Framework.RealStsMulticastMultisetLog.Exec
      ((honestForkChoice config checks sources anchorState anchorBlock assignment
      genesisTimeMs).toRsts start)}
    (h : Simulable x) (epoch : Epoch) (first : ℕ) (last : ℕ) :
    JustifiedHonestlySigned (J := honestOf x) (e := toExecution h) epoch first last ↔
        JustifiedHonestlySignedOnRun x epoch first last := by
  simp only [JustifiedHonestlySigned, JustifiedHonestlySignedOnRun, worldOf_state,
    toExecution_world, worldOf_sent, worldOf_time, worldOf_view]

/-- Honest stores more than two epochs past the parent's epoch have the late majority.

It is read on a run of the rsts framework. -/
def LateDutyMajorityOnRun
    {preset : Preset} {fork : Fork} {config : Config} {checks : SignatureChecks}
    {sources : BlockSources preset fork} {anchorState : BeaconState preset fork}
    {anchorBlock : BeaconBlock preset fork} {assignment : Assignment preset}
    {genesisTimeMs : UInt64} {start : ValidatorIndex → Store preset fork}
    (x : Framework.RealStsMulticastMultisetLog.Exec
      ((honestForkChoice config checks sources anchorState anchorBlock assignment
      genesisTimeMs).toRsts start))
    [DecidablePred (· ∈ honestOf x)] (parentEpoch : Epoch) (first : ℕ)
    (last : ℕ) : Prop :=
  ∀ w ∈ honestOf x,
    ∀ (k : ℕ) (epoch : Epoch) (state : BeaconState preset fork),
      first ≤ timeOf x.lbl k →
        timeOf x.lbl k ≤ last →
          UpToDate config checks sources (timeOf x.lbl k) (viewOf (x.cfg k) w)
              (stateOf start (x.cfg k) w) →
            Store.getCurrentStoreEpoch config (stateOf start (x.cfg k) w) = Except.ok epoch →
              UInt64.toNat parentEpoch + 2 < UInt64.toNat epoch →
                (stateOf start (x.cfg k) w).checkpointState
                      (stateOf start (x.cfg k) w).justifiedCheckpoint =
                    Except.ok state →
                  LateMargin preset config genesisTimeMs assignment (honestOf x) first
                    (timeOf x.lbl k) state ((stateOf start (x.cfg k) w).boostScore config)

/-- The premise on the execution that the map gives is the premise read on the run. -/
theorem lateDutyMajority_toExecution
    {preset : Preset} {fork : Fork} {config : Config} {checks : SignatureChecks}
    {sources : BlockSources preset fork} {anchorState : BeaconState preset fork}
    {anchorBlock : BeaconBlock preset fork} {assignment : Assignment preset}
    {genesisTimeMs : UInt64} {start : ValidatorIndex → Store preset fork}
    {x : Framework.RealStsMulticastMultisetLog.Exec
      ((honestForkChoice config checks sources anchorState anchorBlock assignment
      genesisTimeMs).toRsts start)}
    (h : Simulable x) [DecidablePred (· ∈ honestOf x)]
    (parentEpoch : Epoch) (first : ℕ) (last : ℕ) :
    LateDutyMajority (J := honestOf x) (e := toExecution h) parentEpoch first last ↔
        LateDutyMajorityOnRun x parentEpoch first last := by
  simp only [LateDutyMajority, LateDutyMajorityOnRun, worldOf_state, toExecution_world,
    worldOf_time, worldOf_view]

/-- The voters activated at the target of a vote two epochs after the parent are in the window.

It is read on a run of the rsts framework. -/
def NewlyActiveVotersInHeadWindowOnRun
    {preset : Preset} {fork : Fork} {config : Config} {checks : SignatureChecks}
    {sources : BlockSources preset fork} {anchorState : BeaconState preset fork}
    {anchorBlock : BeaconBlock preset fork} {assignment : Assignment preset}
    {genesisTimeMs : UInt64} {start : ValidatorIndex → Store preset fork}
    (x : Framework.RealStsMulticastMultisetLog.Exec
      ((honestForkChoice config checks sources anchorState anchorBlock assignment
      genesisTimeMs).toRsts start))
    (parentRoot : Root) (first : ℕ) (last : ℕ) : Prop :=
  ∀ w ∈ honestOf x,
    ∀ (k : ℕ),
      first ≤ timeOf x.lbl k →
        timeOf x.lbl k ≤ last →
          ∀ (parent : BeaconBlock preset fork) (members : Std.TreeSet ValidatorIndex compare)
            (v : ValidatorIndex) (attestation : Attestation preset fork)
            (targetState : BeaconState preset fork) (voter : Validator),
            VoteInHeadWindow config (stateOf start (x.cfg k) w) parentRoot parent members v
                attestation →
              UInt64.toNat (computeEpochAtSlot preset parent.slot) + 2 =
                  UInt64.toNat attestation.data.target.epoch →
                (stateOf start (x.cfg k) w).checkpointStates[attestation.data.target]? =
                    some targetState →
                  targetState.validators.data[UInt64.toNat v]? = some voter →
                    voter.activationEpoch = attestation.data.target.epoch → v ∈ members

/-- The premise on the execution that the map gives is the premise read on the run. -/
theorem newlyActiveVotersInHeadWindow_toExecution
    {preset : Preset} {fork : Fork} {config : Config} {checks : SignatureChecks}
    {sources : BlockSources preset fork} {anchorState : BeaconState preset fork}
    {anchorBlock : BeaconBlock preset fork} {assignment : Assignment preset}
    {genesisTimeMs : UInt64} {start : ValidatorIndex → Store preset fork}
    {x : Framework.RealStsMulticastMultisetLog.Exec
      ((honestForkChoice config checks sources anchorState anchorBlock assignment
      genesisTimeMs).toRsts start)}
    (h : Simulable x) (parentRoot : Root) (first : ℕ) (last : ℕ) :
    NewlyActiveVotersInHeadWindow (J := honestOf x) (e := toExecution h) parentRoot first last ↔
        NewlyActiveVotersInHeadWindowOnRun x parentRoot first last := by
  simp only [NewlyActiveVotersInHeadWindow, NewlyActiveVotersInHeadWindowOnRun, worldOf_state,
    toExecution_world, worldOf_time]

/-- The a priori guard holds at the finalized state for the head selected by each honest store.

It is read on a run of the rsts framework. -/
def PinGuardedOnRun
    {preset : Preset} {fork : Fork} {config : Config} {checks : SignatureChecks}
    {sources : BlockSources preset fork} {anchorState : BeaconState preset fork}
    {anchorBlock : BeaconBlock preset fork} {assignment : Assignment preset}
    {genesisTimeMs : UInt64} {start : ValidatorIndex → Store preset fork}
    (x : Framework.RealStsMulticastMultisetLog.Exec
      ((honestForkChoice config checks sources anchorState anchorBlock assignment
      genesisTimeMs).toRsts start))
    (last : ℕ) : Prop :=
  ∀ u ∈ honestOf x,
    ∀ (n : ℕ) (node : ForkChoiceNode) (pulled anc fin : BeaconState preset fork)
      (target : Checkpoint),
      timeOf x.lbl n ≤ last →
        Store.getHead config (stateOf start (x.cfg n) u) = Except.ok node →
          Store.getPulledUpHeadState config (stateOf start (x.cfg n) u) node.root =
              Except.ok pulled →
            Store.getCurrentTarget config (stateOf start (x.cfg n) u) node.root =
                Except.ok target →
              (stateOf start (x.cfg n) u).blockStates[target.root]? = some anc →
                (getCurrentEpoch anchorState < anc.finalizedCheckpoint.epoch →
                    (stateOf start (x.cfg n) u).blockStates[anc.finalizedCheckpoint.root]? =
                      some fin) →
                  (anc.finalizedCheckpoint.epoch ≤ getCurrentEpoch anchorState →
                      fin = anchorState) →
                    UInt64.toNat (getCurrentEpoch pulled) + 2 -
                          UInt64.toNat (getCurrentEpoch fin) ≤
                        UInt64.toNat config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY →
                      DirectSafety.Apriori.aprioriGuardAt config { fork := fork, state := fin }
                        (UInt64.toNat (getCurrentEpoch pulled))

/-- The premise on the execution that the map gives is the premise read on the run. -/
theorem pinGuarded_toExecution
    {preset : Preset} {fork : Fork} {config : Config} {checks : SignatureChecks}
    {sources : BlockSources preset fork} {anchorState : BeaconState preset fork}
    {anchorBlock : BeaconBlock preset fork} {assignment : Assignment preset}
    {genesisTimeMs : UInt64} {start : ValidatorIndex → Store preset fork}
    {x : Framework.RealStsMulticastMultisetLog.Exec
      ((honestForkChoice config checks sources anchorState anchorBlock assignment
      genesisTimeMs).toRsts start)}
    (h : Simulable x) (last : ℕ) : PinGuarded (J := honestOf x) (e := toExecution h) last ↔
        PinGuardedOnRun x last := by
  simp only [PinGuarded, PinGuardedOnRun, worldOf_state, toExecution_world, worldOf_time]

/-- Honest receivers process messages immediately before and at slot boundaries up to `last`.

It is read on a run of the rsts framework. -/
def PromptOnRun
    {preset : Preset} {fork : Fork} {config : Config} {checks : SignatureChecks}
    {sources : BlockSources preset fork} {anchorState : BeaconState preset fork}
    {anchorBlock : BeaconBlock preset fork} {assignment : Assignment preset}
    {genesisTimeMs : UInt64} {start : ValidatorIndex → Store preset fork}
    (x : Framework.RealStsMulticastMultisetLog.Exec
      ((honestForkChoice config checks sources anchorState anchorBlock assignment
      genesisTimeMs).toRsts start))
    (last : ℕ) : Prop :=
  ∀ w ∈ honestOf x,
    ∀ (slot : Slot) (start_1 : UInt64),
      computeTimeAtSlotMs config genesisTimeMs slot = Except.ok start_1 →
        0 ≤ start_1.toNat →
          start_1.toNat ≤ last →
            (∃ (k : ℕ),
                timeOf x.lbl k = start_1.toNat ∧
                  UpToDate config checks sources (timeOf x.lbl k) (viewOf (x.cfg k) w)
                    (stateOf start (x.cfg k) w)) ∧
              (0 < start_1.toNat →
                ∃ (k : ℕ),
                  timeOf x.lbl k + 1 = start_1.toNat ∧
                    UpToDate config checks sources (timeOf x.lbl k) (viewOf (x.cfg k) w)
                      (stateOf start (x.cfg k) w))

/-- The premise on the execution that the map gives is the premise read on the run. -/
theorem prompt_toExecution
    {preset : Preset} {fork : Fork} {config : Config} {checks : SignatureChecks}
    {sources : BlockSources preset fork} {anchorState : BeaconState preset fork}
    {anchorBlock : BeaconBlock preset fork} {assignment : Assignment preset}
    {genesisTimeMs : UInt64} {start : ValidatorIndex → Store preset fork}
    {x : Framework.RealStsMulticastMultisetLog.Exec
      ((honestForkChoice config checks sources anchorState anchorBlock assignment
      genesisTimeMs).toRsts start)}
    (h : Simulable x) (last : ℕ) : Prompt (J := honestOf x) (e := toExecution h) last ↔
        PromptOnRun x last := by
  simp only [Prompt, PromptOnRun, worldOf_state, toExecution_world, worldOf_view, worldOf_time,
    toExecution_startTime]

/-- The receiver can relate the root to each earlier finalized checkpoint in its current store.

It is read on a run of the rsts framework. -/
def ReceiverFinalityCoversOnRun
    {preset : Preset} {fork : Fork} {config : Config} {checks : SignatureChecks}
    {sources : BlockSources preset fork} {anchorState : BeaconState preset fork}
    {anchorBlock : BeaconBlock preset fork} {assignment : Assignment preset}
    {genesisTimeMs : UInt64} {start : ValidatorIndex → Store preset fork}
    (x : Framework.RealStsMulticastMultisetLog.Exec
      ((honestForkChoice config checks sources anchorState anchorBlock assignment
      genesisTimeMs).toRsts start))
    (w : ValidatorIndex) (k : ℕ) (root : Root) (block : BeaconBlock preset fork) : Prop :=
  ∀ k' ≤ k,
    UpToDate config checks sources (timeOf x.lbl k') (viewOf (x.cfg k') w)
        (stateOf start (x.cfg k') w) →
      (∃ (boundary : Slot),
          computeStartSlotAtEpoch preset (stateOf start (x.cfg k') w).finalizedCheckpoint.epoch =
              Except.ok boundary ∧
            boundary ≤ block.slot ∧
              (stateOf start (x.cfg k) w).getCheckpointBlock root
                  (stateOf start (x.cfg k') w).finalizedCheckpoint.epoch =
                Except.ok (stateOf start (x.cfg k') w).finalizedCheckpoint.root) ∨
        (stateOf start (x.cfg k) w).isAncestor
            { root := (stateOf start (x.cfg k') w).finalizedCheckpoint.root } { root := root } =
          Except.ok true

/-- The premise on the execution that the map gives is the premise read on the run. -/
theorem receiverFinalityCovers_toExecution
    {preset : Preset} {fork : Fork} {config : Config} {checks : SignatureChecks}
    {sources : BlockSources preset fork} {anchorState : BeaconState preset fork}
    {anchorBlock : BeaconBlock preset fork} {assignment : Assignment preset}
    {genesisTimeMs : UInt64} {start : ValidatorIndex → Store preset fork}
    {x : Framework.RealStsMulticastMultisetLog.Exec
      ((honestForkChoice config checks sources anchorState anchorBlock assignment
      genesisTimeMs).toRsts start)}
    (h : Simulable x) (w : ValidatorIndex) (k : ℕ) (root : Root) (block : BeaconBlock preset fork) :
    ReceiverFinalityCovers (J := honestOf x) (e := toExecution h) w k root block ↔
        ReceiverFinalityCoversOnRun x w k root block := by
  simp only [ReceiverFinalityCovers, ReceiverFinalityCoversOnRun, worldOf_state, toExecution_world,
    worldOf_view, worldOf_time]

/-- Each near honest head of the interval omits at most the reserve per full window epoch.

It is read on a run of the rsts framework. -/
def ReceiverWindowExitsNearWithOnRun
    {preset : Preset} {fork : Fork} {config : Config} {checks : SignatureChecks}
    {sources : BlockSources preset fork} {anchorState : BeaconState preset fork}
    {anchorBlock : BeaconBlock preset fork} {assignment : Assignment preset}
    {genesisTimeMs : UInt64} {start : ValidatorIndex → Store preset fork}
    (x : Framework.RealStsMulticastMultisetLog.Exec
      ((honestForkChoice config checks sources anchorState anchorBlock assignment
      genesisTimeMs).toRsts start))
    (parentEpoch : Epoch) (source : BeaconState preset fork) (firstSlot : Slot) (first : ℕ)
    (last : ℕ) (reserve : ℕ) : Prop :=
  ∀ w ∈ honestOf x,
    ∀ (k : ℕ) (head : ForkChoiceNode) (current finish : Slot) (receiverEpoch : Epoch),
      first ≤ timeOf x.lbl k →
        timeOf x.lbl k ≤ last →
          UpToDate config checks sources (timeOf x.lbl k) (viewOf (x.cfg k) w)
              (stateOf start (x.cfg k) w) →
            Store.getHead config (stateOf start (x.cfg k) w) = Except.ok head →
              Store.getCurrentSlot config (stateOf start (x.cfg k) w) = Except.ok current →
                subChecked current 1 = Except.ok finish →
                  Store.getCurrentStoreEpoch config (stateOf start (x.cfg k) w) =
                      Except.ok receiverEpoch →
                    UInt64.toNat receiverEpoch ≤ UInt64.toNat parentEpoch + 2 →
                      WindowExitBoundWith (stateOf start (x.cfg k) w) source head.root firstSlot
                        finish reserve

/-- The premise on the execution that the map gives is the premise read on the run. -/
theorem receiverWindowExitsNearWith_toExecution
    {preset : Preset} {fork : Fork} {config : Config} {checks : SignatureChecks}
    {sources : BlockSources preset fork} {anchorState : BeaconState preset fork}
    {anchorBlock : BeaconBlock preset fork} {assignment : Assignment preset}
    {genesisTimeMs : UInt64} {start : ValidatorIndex → Store preset fork}
    {x : Framework.RealStsMulticastMultisetLog.Exec
      ((honestForkChoice config checks sources anchorState anchorBlock assignment
      genesisTimeMs).toRsts start)}
    (h : Simulable x) (parentEpoch : Epoch) (source : BeaconState preset fork) (firstSlot : Slot)
    (first : ℕ) (last : ℕ) (reserve : ℕ) :
    ReceiverWindowExitsNearWith (J := honestOf x) (e := toExecution h) parentEpoch source firstSlot
        first last reserve ↔
        ReceiverWindowExitsNearWithOnRun x parentEpoch source firstSlot first last reserve := by
  simp only [ReceiverWindowExitsNearWith, ReceiverWindowExitsNearWithOnRun, worldOf_state,
    toExecution_world, worldOf_view, worldOf_time]

/-- Each up-to-date honest store keeps a root that strictly descends from its justified block.

It is read on a run of the rsts framework. -/
def RootKeepsViableLeafOnRun
    {preset : Preset} {fork : Fork} {config : Config} {checks : SignatureChecks}
    {sources : BlockSources preset fork} {anchorState : BeaconState preset fork}
    {anchorBlock : BeaconBlock preset fork} {assignment : Assignment preset}
    {genesisTimeMs : UInt64} {start : ValidatorIndex → Store preset fork}
    (x : Framework.RealStsMulticastMultisetLog.Exec
      ((honestForkChoice config checks sources anchorState anchorBlock assignment
      genesisTimeMs).toRsts start))
    (root : Root) (first : ℕ) (last : ℕ) : Prop :=
  ∀ w ∈ honestOf x,
    ∀ (k : ℕ) (nodes : List ForkChoiceNode),
      first ≤ timeOf x.lbl k →
        timeOf x.lbl k ≤ last →
          UpToDate config checks sources (timeOf x.lbl k) (viewOf (x.cfg k) w)
              (stateOf start (x.cfg k) w) →
            Store.getFilteredNodeTree config (stateOf start (x.cfg k) w) = Except.ok nodes →
              (stateOf start (x.cfg k) w).isAncestor { root := root }
                    { root := (stateOf start (x.cfg k) w).justifiedCheckpoint.root } =
                  Except.ok true →
                root ≠ (stateOf start (x.cfg k) w).justifiedCheckpoint.root →
                  { root := root } ∈ nodes

/-- The premise on the execution that the map gives is the premise read on the run. -/
theorem rootKeepsViableLeaf_toExecution
    {preset : Preset} {fork : Fork} {config : Config} {checks : SignatureChecks}
    {sources : BlockSources preset fork} {anchorState : BeaconState preset fork}
    {anchorBlock : BeaconBlock preset fork} {assignment : Assignment preset}
    {genesisTimeMs : UInt64} {start : ValidatorIndex → Store preset fork}
    {x : Framework.RealStsMulticastMultisetLog.Exec
      ((honestForkChoice config checks sources anchorState anchorBlock assignment
      genesisTimeMs).toRsts start)}
    (h : Simulable x) (root : Root) (first : ℕ) (last : ℕ) :
    RootKeepsViableLeaf (J := honestOf x) (e := toExecution h) root first last ↔
        RootKeepsViableLeafOnRun x root first last := by
  simp only [RootKeepsViableLeaf, RootKeepsViableLeafOnRun, worldOf_state, toExecution_world,
    worldOf_view, worldOf_time]

/-- Each up-to-date honest store has the root in its filtered tree or below its justified block.

It is read on a run of the rsts framework. -/
def RootViableOnRun
    {preset : Preset} {fork : Fork} {config : Config} {checks : SignatureChecks}
    {sources : BlockSources preset fork} {anchorState : BeaconState preset fork}
    {anchorBlock : BeaconBlock preset fork} {assignment : Assignment preset}
    {genesisTimeMs : UInt64} {start : ValidatorIndex → Store preset fork}
    (x : Framework.RealStsMulticastMultisetLog.Exec
      ((honestForkChoice config checks sources anchorState anchorBlock assignment
      genesisTimeMs).toRsts start))
    (root : Root) (first : ℕ) (last : ℕ) : Prop :=
  ∀ w ∈ honestOf x,
    ∀ (k : ℕ) (nodes : List ForkChoiceNode),
      first ≤ timeOf x.lbl k →
        timeOf x.lbl k ≤ last →
          UpToDate config checks sources (timeOf x.lbl k) (viewOf (x.cfg k) w)
              (stateOf start (x.cfg k) w) →
            Store.getFilteredNodeTree config (stateOf start (x.cfg k) w) = Except.ok nodes →
              (stateOf start (x.cfg k) w).isAncestor
                    { root := (stateOf start (x.cfg k) w).justifiedCheckpoint.root }
                    { root := root } =
                  Except.ok true ∨
                { root := root } ∈ nodes

/-- The premise on the execution that the map gives is the premise read on the run. -/
theorem rootViable_toExecution
    {preset : Preset} {fork : Fork} {config : Config} {checks : SignatureChecks}
    {sources : BlockSources preset fork} {anchorState : BeaconState preset fork}
    {anchorBlock : BeaconBlock preset fork} {assignment : Assignment preset}
    {genesisTimeMs : UInt64} {start : ValidatorIndex → Store preset fork}
    {x : Framework.RealStsMulticastMultisetLog.Exec
      ((honestForkChoice config checks sources anchorState anchorBlock assignment
      genesisTimeMs).toRsts start)}
    (h : Simulable x) (root : Root) (first : ℕ) (last : ℕ) :
    RootViable (J := honestOf x) (e := toExecution h) root first last ↔
        RootViableOnRun x root first last := by
  simp only [RootViable, RootViableOnRun, worldOf_state, toExecution_world, worldOf_view,
    worldOf_time]

/-- A validator signs a vote with a target, in a message sent by the time `last`.

It is read on a run of the rsts framework. -/
def SignsTargetOnRun
    {preset : Preset} {fork : Fork} {config : Config} {checks : SignatureChecks}
    {sources : BlockSources preset fork} {anchorState : BeaconState preset fork}
    {anchorBlock : BeaconBlock preset fork} {assignment : Assignment preset}
    {genesisTimeMs : UInt64} {start : ValidatorIndex → Store preset fork}
    (x : Framework.RealStsMulticastMultisetLog.Exec
      ((honestForkChoice config checks sources anchorState anchorBlock assignment
      genesisTimeMs).toRsts start))
    (v : ValidatorIndex) (target : Checkpoint) (last : ℕ) : Prop :=
  ∃ (k : ℕ),
    timeOf x.lbl k ≤ last ∧
      ∃ m ∈ sentOf (x.cfg k),
        ∃ (data : AttestationData),
          (v, data) ∈ statements config checks anchorState anchorBlock m ∧ data.target = target

/-- The premise on the execution that the map gives is the premise read on the run. -/
theorem signsTarget_toExecution
    {preset : Preset} {fork : Fork} {config : Config} {checks : SignatureChecks}
    {sources : BlockSources preset fork} {anchorState : BeaconState preset fork}
    {anchorBlock : BeaconBlock preset fork} {assignment : Assignment preset}
    {genesisTimeMs : UInt64} {start : ValidatorIndex → Store preset fork}
    {x : Framework.RealStsMulticastMultisetLog.Exec
      ((honestForkChoice config checks sources anchorState anchorBlock assignment
      genesisTimeMs).toRsts start)}
    (h : Simulable x) (v : ValidatorIndex) (target : Checkpoint) (last : ℕ) :
    SignsTarget (J := honestOf x) (e := toExecution h) v target last ↔
        SignsTargetOnRun x v target last := by
  simp only [SignsTarget, SignsTargetOnRun, worldOf_sent, toExecution_world, worldOf_time]

/-- Each later window weight read above a parent also succeeds with the source state's balances.

It is read on a run of the rsts framework. -/
def SourceWindowReadsAboveOnRun
    {preset : Preset} {fork : Fork} {config : Config} {checks : SignatureChecks}
    {sources : BlockSources preset fork} {anchorState : BeaconState preset fork}
    {anchorBlock : BeaconBlock preset fork} {assignment : Assignment preset}
    {genesisTimeMs : UInt64} {start : ValidatorIndex → Store preset fork}
    (x : Framework.RealStsMulticastMultisetLog.Exec
      ((honestForkChoice config checks sources anchorState anchorBlock assignment
      genesisTimeMs).toRsts start))
    (parentRoot : Root) (parent : BeaconBlock preset fork) (call : ℕ) (last : ℕ)
    (source : BeaconState preset fork) : Prop :=
  ∀ w ∈ honestOf x,
    ∀ (k : ℕ) (head : ForkChoiceNode) (state : BeaconState preset fork) (current : Slot)
      (first finish : UInt64) (maximum : Gwei),
      timeOf x.lbl call ≤ timeOf x.lbl k →
        timeOf x.lbl k ≤ last →
          Store.getHead config (stateOf start (x.cfg k) w) = Except.ok head →
            (stateOf start (x.cfg k) w).isAncestor head { root := parentRoot } = Except.ok true →
              Store.getCurrentSlot config (stateOf start (x.cfg k) w) = Except.ok current →
                addChecked parent.slot 1 = Except.ok first →
                  subChecked current 1 = Except.ok finish →
                    (stateOf start (x.cfg k) w).checkpointState
                          (stateOf start (x.cfg k) w).justifiedCheckpoint =
                        Except.ok state →
                      (stateOf start (x.cfg k) w).computeCommitteeWeightBetweenSlots head.root
                            state first finish =
                          Except.ok maximum →
                        ∃ (sourceMaximum : Gwei),
                          (stateOf start (x.cfg k) w).computeCommitteeWeightBetweenSlots head.root
                              source first finish =
                            Except.ok sourceMaximum

/-- The premise on the execution that the map gives is the premise read on the run. -/
theorem sourceWindowReadsAbove_toExecution
    {preset : Preset} {fork : Fork} {config : Config} {checks : SignatureChecks}
    {sources : BlockSources preset fork} {anchorState : BeaconState preset fork}
    {anchorBlock : BeaconBlock preset fork} {assignment : Assignment preset}
    {genesisTimeMs : UInt64} {start : ValidatorIndex → Store preset fork}
    {x : Framework.RealStsMulticastMultisetLog.Exec
      ((honestForkChoice config checks sources anchorState anchorBlock assignment
      genesisTimeMs).toRsts start)}
    (h : Simulable x) (parentRoot : Root) (parent : BeaconBlock preset fork) (call : ℕ) (last : ℕ)
    (source : BeaconState preset fork) :
    SourceWindowReadsAbove (J := honestOf x) (e := toExecution h) parentRoot parent call last source
        ↔
        SourceWindowReadsAboveOnRun x parentRoot parent call last source := by
  simp only [SourceWindowReadsAbove, SourceWindowReadsAboveOnRun, worldOf_state, toExecution_world,
    worldOf_time]

/-- A voter for the target of the current epoch is in the committees that the rule reads.

It is read on a run of the rsts framework. -/
def StaleHeadVotersInWindowOnRun
    {preset : Preset} {fork : Fork} {config : Config} {checks : SignatureChecks}
    {sources : BlockSources preset fork} {anchorState : BeaconState preset fork}
    {anchorBlock : BeaconBlock preset fork} {assignment : Assignment preset}
    {genesisTimeMs : UInt64} {start : ValidatorIndex → Store preset fork}
    (x : Framework.RealStsMulticastMultisetLog.Exec
      ((honestForkChoice config checks sources anchorState anchorBlock assignment
      genesisTimeMs).toRsts start))
    (last : ℕ) : Prop :=
  ∀ w ∈ honestOf x,
    ∀ (k : ℕ),
      timeOf x.lbl k ≤ last →
        ∀ (head : ForkChoiceNode) (headBlock : BeaconBlock preset fork)
          (slot first lastSlot : Slot) (participants : Std.TreeSet ValidatorIndex compare)
          (v : ValidatorIndex) (attestation : Attestation preset fork),
          Store.getHead config (stateOf start (x.cfg k) w) = Except.ok head →
            (stateOf start (x.cfg k) w).blocks[head.root]? = some headBlock →
              Store.getCurrentSlot config (stateOf start (x.cfg k) w) = Except.ok slot →
                computeStartSlotAtEpoch preset (computeEpochAtSlot preset slot) =
                    Except.ok first →
                  headBlock.slot < first →
                    UInt64.toNat (computeEpochAtSlot preset headBlock.slot) + 1 <
                        UInt64.toNat (computeEpochAtSlot preset slot) →
                      subChecked slot 1 = Except.ok lastSlot →
                        (stateOf start (x.cfg k) w).getCommitteesBetweenSlots head.root first
                              lastSlot =
                            Except.ok participants →
                          Store.getCurrentTarget config (stateOf start (x.cfg k) w) head.root =
                              Except.ok attestation.data.target →
                            Store.VoteOrigin config (stateOf start (x.cfg k) w) v attestation →
                              v ∈ participants

/-- The premise on the execution that the map gives is the premise read on the run. -/
theorem staleHeadVotersInWindow_toExecution
    {preset : Preset} {fork : Fork} {config : Config} {checks : SignatureChecks}
    {sources : BlockSources preset fork} {anchorState : BeaconState preset fork}
    {anchorBlock : BeaconBlock preset fork} {assignment : Assignment preset}
    {genesisTimeMs : UInt64} {start : ValidatorIndex → Store preset fork}
    {x : Framework.RealStsMulticastMultisetLog.Exec
      ((honestForkChoice config checks sources anchorState anchorBlock assignment
      genesisTimeMs).toRsts start)}
    (h : Simulable x) (last : ℕ) :
    StaleHeadVotersInWindow (J := honestOf x) (e := toExecution h) last ↔
        StaleHeadVotersInWindowOnRun x last := by
  simp only [StaleHeadVotersInWindow, StaleHeadVotersInWindowOnRun, worldOf_state,
    toExecution_world, worldOf_time]

/-- The Byzantine stake that the count of a call assumes, for the reads of one head at one event.

It is read on a run of the rsts framework. -/
def TargetCountBoundsOnRun
    {preset : Preset} {fork : Fork} {config : Config} {checks : SignatureChecks}
    {sources : BlockSources preset fork} {anchorState : BeaconState preset fork}
    {anchorBlock : BeaconBlock preset fork} {assignment : Assignment preset}
    {genesisTimeMs : UInt64} {start : ValidatorIndex → Store preset fork}
    (x : Framework.RealStsMulticastMultisetLog.Exec
      ((honestForkChoice config checks sources anchorState anchorBlock assignment
      genesisTimeMs).toRsts start))
    [DecidablePred (· ∈ honestOf x)] (margin : ℕ) (u : ValidatorIndex)
    (n : ℕ) (head : Root) : Prop :=
  ∀ (state : BeaconState preset fork) (total soFar : Gwei) (slot epochStart lastSlot : Slot)
    (participants : Std.TreeSet ValidatorIndex compare),
    Store.getPulledUpHeadState config (stateOf start (x.cfg n) u) head = Except.ok state →
      getTotalActiveBalance state = Except.ok total →
        Store.getCurrentSlot config (stateOf start (x.cfg n) u) = Except.ok slot →
          computeStartSlotAtEpoch preset (computeEpochAtSlot preset slot) = Except.ok epochStart →
            subChecked slot 1 = Except.ok lastSlot →
              (stateOf start (x.cfg n) u).computeCommitteeWeightBetweenSlots head state epochStart
                    lastSlot =
                  Except.ok soFar →
                (stateOf start (x.cfg n) u).getCommitteesBetweenSlots head epochStart lastSlot =
                    Except.ok participants →
                  ByzantineStakeAtMost
                      (fun (v : ValidatorIndex) => balanceAt state (UInt64.toNat v))
                      (Store.activeMembers state participants) (honestOf x)
                      config.CONFIRMATION_BYZANTINE_THRESHOLD.toNat 100 ∧
                    3 *
                          ((UInt64.toNat total - UInt64.toNat soFar) / 100 *
                            (100 - config.CONFIRMATION_BYZANTINE_THRESHOLD.toNat)) +
                        margin ≤
                      3 *
                        stake (fun (v : ValidatorIndex) => balanceAt state (UInt64.toNat v))
                          ({v ∈
                              (List.map (fun (x : ValidatorIndex × Gwei) => x.1)
                                  (unslashedActiveBalances state)).toFinset |
                            v ∉ participants ∧ v ∈ honestOf x})

/-- The premise on the execution that the map gives is the premise read on the run. -/
theorem targetCountBounds_toExecution
    {preset : Preset} {fork : Fork} {config : Config} {checks : SignatureChecks}
    {sources : BlockSources preset fork} {anchorState : BeaconState preset fork}
    {anchorBlock : BeaconBlock preset fork} {assignment : Assignment preset}
    {genesisTimeMs : UInt64} {start : ValidatorIndex → Store preset fork}
    {x : Framework.RealStsMulticastMultisetLog.Exec
      ((honestForkChoice config checks sources anchorState anchorBlock assignment
      genesisTimeMs).toRsts start)}
    (h : Simulable x) [DecidablePred (· ∈ honestOf x)] (margin : ℕ)
    (u : ValidatorIndex) (n : ℕ) (head : Root) :
    TargetCountBounds (J := honestOf x) (e := toExecution h) margin u n head ↔
        TargetCountBoundsOnRun x margin u n head := by
  simp only [TargetCountBounds, TargetCountBoundsOnRun, worldOf_state, toExecution_world]

/-- Honest duties due by the horizon produce votes that pass their target-state committee check.

It is read on a run of the rsts framework. -/
def ValidatedDutyVotesOnRun
    {preset : Preset} {fork : Fork} {config : Config} {checks : SignatureChecks}
    {sources : BlockSources preset fork} {anchorState : BeaconState preset fork}
    {anchorBlock : BeaconBlock preset fork} {assignment : Assignment preset}
    {genesisTimeMs : UInt64} {start : ValidatorIndex → Store preset fork}
    (x : Framework.RealStsMulticastMultisetLog.Exec
      ((honestForkChoice config checks sources anchorState anchorBlock assignment
      genesisTimeMs).toRsts start))
    (last : ℕ) : Prop :=
  ∀ v ∈ honestOf x,
    ∀ (slot : Slot) (committeeIndex : CommitteeIndex) (deadline : ℕ),
      assignment.committee v slot = some committeeIndex →
        IsAttestationDeadline fork config genesisTimeMs slot deadline →
          0 ≤ deadline →
            deadline ≤ last →
              ∃ (n : ℕ) (attestation : Attestation preset fork) (indexed :
                IndexedAttestation preset fork),
                VoteAtOnRun x v slot committeeIndex deadline n attestation indexed ∧
                  ∀ (withTarget : Store preset fork) (targetState : BeaconState preset fork),
                    Store.storeTargetCheckpointState config (stateOf start (x.cfg n) v) checks
                          attestation.data.target =
                        Except.ok withTarget →
                      withTarget.checkpointState attestation.data.target = Except.ok targetState →
                        checkAttestationCommittees targetState attestation = Except.ok ()

/-- The premise on the execution that the map gives is the premise read on the run. -/
theorem validatedDutyVotes_toExecution
    {preset : Preset} {fork : Fork} {config : Config} {checks : SignatureChecks}
    {sources : BlockSources preset fork} {anchorState : BeaconState preset fork}
    {anchorBlock : BeaconBlock preset fork} {assignment : Assignment preset}
    {genesisTimeMs : UInt64} {start : ValidatorIndex → Store preset fork}
    {x : Framework.RealStsMulticastMultisetLog.Exec
      ((honestForkChoice config checks sources anchorState anchorBlock assignment
      genesisTimeMs).toRsts start)}
    (h : Simulable x) (last : ℕ) : ValidatedDutyVotes (J := honestOf x) (e := toExecution h) last ↔
        ValidatedDutyVotesOnRun x last := by
  simp only [ValidatedDutyVotes, ValidatedDutyVotesOnRun, worldOf_state, toExecution_world,
    voteAt_toExecution, toExecution_startTime]

/-- From the first time to the last, each voter below the parent is in each honest head's window.

It is read on a run of the rsts framework. -/
def VotersInHeadWindowOnRun
    {preset : Preset} {fork : Fork} {config : Config} {checks : SignatureChecks}
    {sources : BlockSources preset fork} {anchorState : BeaconState preset fork}
    {anchorBlock : BeaconBlock preset fork} {assignment : Assignment preset}
    {genesisTimeMs : UInt64} {start : ValidatorIndex → Store preset fork}
    (x : Framework.RealStsMulticastMultisetLog.Exec
      ((honestForkChoice config checks sources anchorState anchorBlock assignment
      genesisTimeMs).toRsts start))
    (parentRoot : Root) (first : ℕ) (last : ℕ) : Prop :=
  ∀ w ∈ honestOf x,
    ∀ (k : ℕ),
      first ≤ timeOf x.lbl k →
        timeOf x.lbl k ≤ last →
          ∀ (parent : BeaconBlock preset fork) (members : Std.TreeSet ValidatorIndex compare)
            (v : ValidatorIndex) (attestation : Attestation preset fork),
            VoteInHeadWindow config (stateOf start (x.cfg k) w) parentRoot parent members v
                attestation →
              v ∈ members

/-- The premise on the execution that the map gives is the premise read on the run. -/
theorem votersInHeadWindow_toExecution
    {preset : Preset} {fork : Fork} {config : Config} {checks : SignatureChecks}
    {sources : BlockSources preset fork} {anchorState : BeaconState preset fork}
    {anchorBlock : BeaconBlock preset fork} {assignment : Assignment preset}
    {genesisTimeMs : UInt64} {start : ValidatorIndex → Store preset fork}
    {x : Framework.RealStsMulticastMultisetLog.Exec
      ((honestForkChoice config checks sources anchorState anchorBlock assignment
      genesisTimeMs).toRsts start)}
    (h : Simulable x) (parentRoot : Root) (first : ℕ) (last : ℕ) :
    VotersInHeadWindow (J := honestOf x) (e := toExecution h) parentRoot first last ↔
        VotersInHeadWindowOnRun x parentRoot first last := by
  simp only [VotersInHeadWindow, VotersInHeadWindowOnRun, worldOf_state, toExecution_world,
    worldOf_time]

/-- Assigned honest validators vote in the half-open slot interval `[first, last)`.

It is read on a run of the rsts framework. -/
def VotesInSlotsOnRun
    {preset : Preset} {fork : Fork} {config : Config} {checks : SignatureChecks}
    {sources : BlockSources preset fork} {anchorState : BeaconState preset fork}
    {anchorBlock : BeaconBlock preset fork} {assignment : Assignment preset}
    {genesisTimeMs : UInt64} {start : ValidatorIndex → Store preset fork}
    (x : Framework.RealStsMulticastMultisetLog.Exec
      ((honestForkChoice config checks sources anchorState anchorBlock assignment
      genesisTimeMs).toRsts start))
    (first : Slot) (last : Slot) : Prop :=
  ∀ v ∈ honestOf x,
    ∀ (slot : Slot) (committeeIndex : CommitteeIndex) (deadline : ℕ),
      first ≤ slot →
        slot < last →
          assignment.committee v slot = some committeeIndex →
            IsAttestationDeadline fork config genesisTimeMs slot deadline →
              0 ≤ deadline →
                ∃ (n : ℕ) (attestation : Attestation preset fork) (indexed :
                  IndexedAttestation preset fork),
                  VoteAtOnRun x v slot committeeIndex deadline n attestation indexed ∧
                    VoteCommittees (config := config) (checks := checks)
                      (stateOf start (x.cfg n) v) attestation

/-- The premise on the execution that the map gives is the premise read on the run. -/
theorem votesInSlots_toExecution
    {preset : Preset} {fork : Fork} {config : Config} {checks : SignatureChecks}
    {sources : BlockSources preset fork} {anchorState : BeaconState preset fork}
    {anchorBlock : BeaconBlock preset fork} {assignment : Assignment preset}
    {genesisTimeMs : UInt64} {start : ValidatorIndex → Store preset fork}
    {x : Framework.RealStsMulticastMultisetLog.Exec
      ((honestForkChoice config checks sources anchorState anchorBlock assignment
      genesisTimeMs).toRsts start)}
    (h : Simulable x) (first : Slot) (last : Slot) :
    VotesInSlots (J := honestOf x) (e := toExecution h) first last ↔
        VotesInSlotsOnRun x first last := by
  simp only [VotesInSlots, VotesInSlotsOnRun, worldOf_state, toExecution_world, voteAt_toExecution,
    toExecution_startTime]

/-- The drift bound compares honest source and receiver stakes in the windows after a parent.

It is read on a run of the rsts framework. -/
def WindowMarginDriftNearOnRun
    {preset : Preset} {fork : Fork} {config : Config} {checks : SignatureChecks}
    {sources : BlockSources preset fork} {anchorState : BeaconState preset fork}
    {anchorBlock : BeaconBlock preset fork} {assignment : Assignment preset}
    {genesisTimeMs : UInt64} {start : ValidatorIndex → Store preset fork}
    (x : Framework.RealStsMulticastMultisetLog.Exec
      ((honestForkChoice config checks sources anchorState anchorBlock assignment
      genesisTimeMs).toRsts start))
    (parentRoot : Root) (parent : BeaconBlock preset fork) (call : ℕ) (last : ℕ)
    (checkpoint : Checkpoint) (source : BeaconState preset fork) (shift : ℕ) : Prop :=
  ∀ w ∈ honestOf x,
    ∀ (k : ℕ) (head : ForkChoiceNode) (state : BeaconState preset fork) (score sourceScore : Gwei)
      (current : Slot) (epoch : Epoch) (first finish : UInt64) (maximum sourceMaximum : Gwei),
      timeOf x.lbl call ≤ timeOf x.lbl k →
        timeOf x.lbl k ≤ last →
          UpToDate config checks sources (timeOf x.lbl k) (viewOf (x.cfg k) w)
              (stateOf start (x.cfg k) w) →
            Store.getHead config (stateOf start (x.cfg k) w) = Except.ok head →
              (stateOf start (x.cfg k) w).blocks[parentRoot]? = some parent →
                (stateOf start (x.cfg k) w).isAncestor head { root := parentRoot } =
                    Except.ok true →
                  Store.getCurrentSlot config (stateOf start (x.cfg k) w) = Except.ok current →
                    Store.getCurrentStoreEpoch config (stateOf start (x.cfg k) w) =
                        Except.ok epoch →
                      UInt64.toNat epoch ≤
                        UInt64.toNat (computeEpochAtSlot preset parent.slot) + 2 →
                        checkpoint.epoch ≤ (stateOf start (x.cfg k) w).justifiedCheckpoint.epoch →
                        (stateOf start (x.cfg k) w).getCheckpointBlock
                          (stateOf start (x.cfg k) w).justifiedCheckpoint.root
                          checkpoint.epoch =
                          Except.ok checkpoint.root →
                         addChecked parent.slot 1 = Except.ok first →
                          subChecked current 1 = Except.ok finish →
                          (stateOf start (x.cfg k) w).checkpointState
                            (stateOf start (x.cfg k) w).justifiedCheckpoint =
                            Except.ok state →
                           computeProposerScore config state = Except.ok score →
                            computeProposerScore config source = Except.ok sourceScore →
                            (stateOf start (x.cfg k)
                                w).computeCommitteeWeightBetweenSlots
                              head.root state first finish =
                              Except.ok maximum →
                             (stateOf start (x.cfg k)
                                w).computeCommitteeWeightBetweenSlots
                               head.root source first finish =
                              Except.ok sourceMaximum →
                              ∀ (p q : Finset ValidatorIndex),
                              (∀ v ∈ p, v ∈ honestOf x) →
                               (∀ v ∈ q, v ∈ honestOf x) →
                                have sourceWeight := fun (v : ValidatorIndex) =>
                                if
                                  v ∈
                                  (List.map
                                    (fun (x : ValidatorIndex × Gwei) =>
                                    x.1)
                                    (unslashedActiveBalances
                                    source)).toFinset then
                                 balanceAt source (UInt64.toNat v)
                                else 0;
                                have receiverWeight := fun (v : ValidatorIndex) =>
                                if
                                  v ∈
                                  (List.map
                                    (fun (x : ValidatorIndex × Gwei) =>
                                    x.1)
                                    (unslashedActiveBalances
                                    state)).toFinset then
                                 balanceAt state (UInt64.toNat v)
                                else 0;
                                2 * stake sourceWeight p + stake sourceWeight q +
                                  UInt64.toNat maximum +
                                 UInt64.toNat score ≤
                                2 * stake receiverWeight p +
                                   stake receiverWeight q +
                                  UInt64.toNat sourceMaximum +
                                  UInt64.toNat sourceScore +
                                 shift

/-- The premise on the execution that the map gives is the premise read on the run. -/
theorem windowMarginDriftNear_toExecution
    {preset : Preset} {fork : Fork} {config : Config} {checks : SignatureChecks}
    {sources : BlockSources preset fork} {anchorState : BeaconState preset fork}
    {anchorBlock : BeaconBlock preset fork} {assignment : Assignment preset}
    {genesisTimeMs : UInt64} {start : ValidatorIndex → Store preset fork}
    {x : Framework.RealStsMulticastMultisetLog.Exec
      ((honestForkChoice config checks sources anchorState anchorBlock assignment
      genesisTimeMs).toRsts start)}
    (h : Simulable x) (parentRoot : Root) (parent : BeaconBlock preset fork) (call : ℕ) (last : ℕ)
    (checkpoint : Checkpoint) (source : BeaconState preset fork) (shift : ℕ) :
    WindowMarginDriftNear (J := honestOf x) (e := toExecution h) parentRoot parent call last
        checkpoint source shift ↔
        WindowMarginDriftNearOnRun x parentRoot parent call last checkpoint source shift := by
  simp only [WindowMarginDriftNear, WindowMarginDriftNearOnRun, worldOf_state, toExecution_world,
    worldOf_view, worldOf_time]

/-- An assumption on the run: a near receiver justified after a call's source reads the source.

It is read on a run of the rsts framework. -/
def EarlyJustifiedReadsSourceOnRun
    {preset : Preset} {fork : Fork} {config : Config} {checks : SignatureChecks}
    {sources : BlockSources preset fork} {anchorState : BeaconState preset fork}
    {anchorBlock : BeaconBlock preset fork} {assignment : Assignment preset}
    {genesisTimeMs : UInt64} {start : ValidatorIndex → Store preset fork}
    (x : Framework.RealStsMulticastMultisetLog.Exec
      ((honestForkChoice config checks sources anchorState anchorBlock assignment
      genesisTimeMs).toRsts start))
    (parentRoot : Root) (parent : BeaconBlock preset fork) (call : ℕ) (last : ℕ)
    (checkpoint : Checkpoint) (target : Checkpoint) : Prop :=
  ∀ w ∈ honestOf x,
    ∀ (k : ℕ) (head : ForkChoiceNode) (epoch : Epoch),
      timeOf x.lbl call ≤ timeOf x.lbl k →
        timeOf x.lbl k ≤ last →
          UpToDate config checks sources (timeOf x.lbl k) (viewOf (x.cfg k) w)
              (stateOf start (x.cfg k) w) →
            Store.getHead config (stateOf start (x.cfg k) w) = Except.ok head →
              (stateOf start (x.cfg k) w).blocks[parentRoot]? = some parent →
                (stateOf start (x.cfg k) w).isAncestor head { root := parentRoot } =
                    Except.ok true →
                  Store.getCurrentStoreEpoch config (stateOf start (x.cfg k) w) =
                      Except.ok epoch →
                    UInt64.toNat epoch ≤
                        UInt64.toNat (computeEpochAtSlot preset parent.slot) + 2 →
                      checkpoint.epoch < (stateOf start (x.cfg k) w).justifiedCheckpoint.epoch →
                        (stateOf start (x.cfg k) w).justifiedCheckpoint.epoch ≤ target.epoch →
                          (stateOf start (x.cfg k) w).justifiedCheckpoint ≠ target →
                            (stateOf start (x.cfg k) w).getCheckpointBlock
                                  (stateOf start (x.cfg k) w).justifiedCheckpoint.root
                                  checkpoint.epoch =
                                Except.ok checkpoint.root ∨
                              HonestCollisionOnRun x last

/-- The premise on the execution that the map gives is the premise read on the run. -/
theorem earlyJustifiedReadsSource_toExecution
    {preset : Preset} {fork : Fork} {config : Config} {checks : SignatureChecks}
    {sources : BlockSources preset fork} {anchorState : BeaconState preset fork}
    {anchorBlock : BeaconBlock preset fork} {assignment : Assignment preset}
    {genesisTimeMs : UInt64} {start : ValidatorIndex → Store preset fork}
    {x : Framework.RealStsMulticastMultisetLog.Exec
      ((honestForkChoice config checks sources anchorState anchorBlock assignment
      genesisTimeMs).toRsts start)}
    (h : Simulable x) (parentRoot : Root) (parent : BeaconBlock preset fork) (call : ℕ) (last : ℕ)
    (checkpoint : Checkpoint) (target : Checkpoint) :
    EarlyJustifiedReadsSource (J := honestOf x) (e := toExecution h) parentRoot parent call last
        checkpoint target ↔
        EarlyJustifiedReadsSourceOnRun x parentRoot parent call last checkpoint target := by
  simp only [EarlyJustifiedReadsSource, EarlyJustifiedReadsSourceOnRun, honestCollision_toExecution,
    worldOf_state, toExecution_world, worldOf_view, worldOf_time]

/-- The assumed honest count for a head, measured in its pulled-up state.

It is read on a run of the rsts framework. -/
def HonestTargetVotesOnRun
    {preset : Preset} {fork : Fork} {config : Config} {checks : SignatureChecks}
    {sources : BlockSources preset fork} {anchorState : BeaconState preset fork}
    {anchorBlock : BeaconBlock preset fork} {assignment : Assignment preset}
    {genesisTimeMs : UInt64} {start : ValidatorIndex → Store preset fork}
    (x : Framework.RealStsMulticastMultisetLog.Exec
      ((honestForkChoice config checks sources anchorState anchorBlock assignment
      genesisTimeMs).toRsts start))
    (margin : ℕ) (u : ValidatorIndex) (n : ℕ) (head : Root) : Prop :=
  ∀ (state : BeaconState preset fork) (support : Gwei) (target : Checkpoint)
    (slot epochStart : Slot) (lastSlot : UInt64)
    (participants : Std.TreeSet ValidatorIndex compare),
    Store.getPulledUpHeadState config (stateOf start (x.cfg n) u) head = Except.ok state →
      Store.computeHonestFfgSupportForCurrentTarget config (stateOf start (x.cfg n) u) head =
          Except.ok support →
        Store.getCurrentTarget config (stateOf start (x.cfg n) u) head = Except.ok target →
          Store.getCurrentSlot config (stateOf start (x.cfg n) u) = Except.ok slot →
            computeStartSlotAtEpoch preset (computeEpochAtSlot preset slot) =
                Except.ok epochStart →
              subChecked slot 1 = Except.ok lastSlot →
                (stateOf start (x.cfg n) u).getCommitteesBetweenSlots head epochStart lastSlot =
                    Except.ok participants →
                  ∃ (voters : Finset ValidatorIndex),
                    (∀ v ∈ voters,
                        v ∈ honestOf x ∧
                          v ∈ (getActiveValidatorIndices state (getCurrentEpoch state)).toFinset ∧
                            (SignsTargetOnRun x v target (timeOf x.lbl n) ∨ v ∉ participants)) ∧
                      3 * UInt64.toNat support + margin ≤
                        3 *
                          stake (fun (v : ValidatorIndex) => balanceAt state (UInt64.toNat v))
                            voters

/-- The premise on the execution that the map gives is the premise read on the run. -/
theorem honestTargetVotes_toExecution
    {preset : Preset} {fork : Fork} {config : Config} {checks : SignatureChecks}
    {sources : BlockSources preset fork} {anchorState : BeaconState preset fork}
    {anchorBlock : BeaconBlock preset fork} {assignment : Assignment preset}
    {genesisTimeMs : UInt64} {start : ValidatorIndex → Store preset fork}
    {x : Framework.RealStsMulticastMultisetLog.Exec
      ((honestForkChoice config checks sources anchorState anchorBlock assignment
      genesisTimeMs).toRsts start)}
    (h : Simulable x) (margin : ℕ) (u : ValidatorIndex) (n : ℕ) (head : Root) :
    HonestTargetVotes (J := honestOf x) (e := toExecution h) margin u n head ↔
        HonestTargetVotesOnRun x margin u n head := by
  simp only [HonestTargetVotes, HonestTargetVotesOnRun, signsTarget_toExecution, worldOf_time,
    toExecution_world, worldOf_state]

/-- An honest set of a call's voters pins the justified checkpoints of the call's epoch.

It is read on a run of the rsts framework. -/
def JustifiedPinnedOnRun
    {preset : Preset} {fork : Fork} {config : Config} {checks : SignatureChecks}
    {sources : BlockSources preset fork} {anchorState : BeaconState preset fork}
    {anchorBlock : BeaconBlock preset fork} {assignment : Assignment preset}
    {genesisTimeMs : UInt64} {start : ValidatorIndex → Store preset fork}
    (x : Framework.RealStsMulticastMultisetLog.Exec
      ((honestForkChoice config checks sources anchorState anchorBlock assignment
      genesisTimeMs).toRsts start))
    (anchorEpoch : Epoch) (margin : ℕ) (first : ℕ) (last : ℕ) : Prop :=
  ∀ u ∈ honestOf x,
    ∀ (n : ℕ) (head : Root) (state : BeaconState preset fork) (total : Gwei) (epoch : Epoch)
      (voters : Finset ValidatorIndex),
      timeOf x.lbl n ≤ last →
        (∃ (node : ForkChoiceNode),
            Store.getHead config (stateOf start (x.cfg n) u) = Except.ok node ∧
              node.root = head) →
          Store.getPulledUpHeadState config (stateOf start (x.cfg n) u) head = Except.ok state →
            getTotalActiveBalance state = Except.ok total →
              Store.getCurrentStoreEpoch config (stateOf start (x.cfg n) u) = Except.ok epoch →
                ∀ (target : Checkpoint) (anc fin : BeaconState preset fork),
                  Store.getCurrentTarget config (stateOf start (x.cfg n) u) head =
                      Except.ok target →
                    (stateOf start (x.cfg n) u).blockStates[target.root]? = some anc →
                      (getCurrentEpoch anchorState < anc.finalizedCheckpoint.epoch →
                        (stateOf start (x.cfg n) u).blockStates[anc.finalizedCheckpoint.root]? =
                         some fin) →
                        (anc.finalizedCheckpoint.epoch ≤ getCurrentEpoch anchorState →
                         fin = anchorState) →
                        (∀ v ∈ voters, v ∈ honestOf x ∧ v ∈ activeVoters state) →
                         UInt64.toNat total + (margin + pinReserve config state anc fin) <
                          3 *
                           stake
                            (fun (v : ValidatorIndex) => balanceAt state (UInt64.toNat v))
                            voters →
                          ∀ w ∈ honestOf x,
                          ∀ (k : ℕ) (slot : Slot),
                           first ≤ timeOf x.lbl k →
                            timeOf x.lbl k ≤ last →
                            UpToDate config checks sources (timeOf x.lbl k)
                              (viewOf (x.cfg k) w) (stateOf start (x.cfg k) w) →
                             Store.getCurrentSlot config (stateOf start (x.cfg k) w) =
                              Except.ok slot →
                              (stateOf start (x.cfg k) w).justifiedCheckpoint.epoch =
                               epoch →
                              anchorEpoch < epoch →
                               (∃ v ∈ voters,
                                ∃ (i : ℕ),
                                 timeOf x.lbl i ≤ timeOf x.lbl k ∧
                                  ∃ m ∈ sentOf (x.cfg i),
                                  ∃ (data : AttestationData),
                                   (v, data) ∈
                                    statements config checks anchorState
                                     anchorBlock m ∧
                                    data.target =
                                     (stateOf start (x.cfg k)
                                      w).justifiedCheckpoint ∧
                                    data.slot < slot) ∨
                                HonestCollisionOnRun x last

/-- The premise on the execution that the map gives is the premise read on the run. -/
theorem justifiedPinned_toExecution
    {preset : Preset} {fork : Fork} {config : Config} {checks : SignatureChecks}
    {sources : BlockSources preset fork} {anchorState : BeaconState preset fork}
    {anchorBlock : BeaconBlock preset fork} {assignment : Assignment preset}
    {genesisTimeMs : UInt64} {start : ValidatorIndex → Store preset fork}
    {x : Framework.RealStsMulticastMultisetLog.Exec
      ((honestForkChoice config checks sources anchorState anchorBlock assignment
      genesisTimeMs).toRsts start)}
    (h : Simulable x) (anchorEpoch : Epoch) (margin : ℕ) (first : ℕ) (last : ℕ) :
    JustifiedPinned (J := honestOf x) (e := toExecution h) anchorEpoch margin first last ↔
        JustifiedPinnedOnRun x anchorEpoch margin first last := by
  simp only [JustifiedPinned, JustifiedPinnedOnRun, honestCollision_toExecution, worldOf_state,
    toExecution_world, worldOf_sent, worldOf_time, worldOf_view]

/-- A near receiver justified at most at the bound reads the source checkpoint.

It is read on a run of the rsts framework. -/
def NearJustifiedReadsSourceOnRun
    {preset : Preset} {fork : Fork} {config : Config} {checks : SignatureChecks}
    {sources : BlockSources preset fork} {anchorState : BeaconState preset fork}
    {anchorBlock : BeaconBlock preset fork} {assignment : Assignment preset}
    {genesisTimeMs : UInt64} {start : ValidatorIndex → Store preset fork}
    (x : Framework.RealStsMulticastMultisetLog.Exec
      ((honestForkChoice config checks sources anchorState anchorBlock assignment
      genesisTimeMs).toRsts start))
    (parentRoot : Root) (parent : BeaconBlock preset fork) (call : ℕ) (last : ℕ)
    (checkpoint : Checkpoint) (bound : Epoch) : Prop :=
  ∀ w ∈ honestOf x,
    ∀ (k : ℕ) (head : ForkChoiceNode) (epoch : Epoch),
      timeOf x.lbl call ≤ timeOf x.lbl k →
        timeOf x.lbl k ≤ last →
          UpToDate config checks sources (timeOf x.lbl k) (viewOf (x.cfg k) w)
              (stateOf start (x.cfg k) w) →
            Store.getHead config (stateOf start (x.cfg k) w) = Except.ok head →
              (stateOf start (x.cfg k) w).blocks[parentRoot]? = some parent →
                (stateOf start (x.cfg k) w).isAncestor head { root := parentRoot } =
                    Except.ok true →
                  Store.getCurrentStoreEpoch config (stateOf start (x.cfg k) w) =
                      Except.ok epoch →
                    UInt64.toNat epoch ≤
                        UInt64.toNat (computeEpochAtSlot preset parent.slot) + 2 →
                      (stateOf start (x.cfg k) w).justifiedCheckpoint.epoch ≤ bound →
                        checkpoint.epoch ≤ (stateOf start (x.cfg k) w).justifiedCheckpoint.epoch ∧
                            (stateOf start (x.cfg k) w).getCheckpointBlock
                                (stateOf start (x.cfg k) w).justifiedCheckpoint.root
                                checkpoint.epoch =
                              Except.ok checkpoint.root ∨
                          HonestCollisionOnRun x last

/-- The premise on the execution that the map gives is the premise read on the run. -/
theorem nearJustifiedReadsSource_toExecution
    {preset : Preset} {fork : Fork} {config : Config} {checks : SignatureChecks}
    {sources : BlockSources preset fork} {anchorState : BeaconState preset fork}
    {anchorBlock : BeaconBlock preset fork} {assignment : Assignment preset}
    {genesisTimeMs : UInt64} {start : ValidatorIndex → Store preset fork}
    {x : Framework.RealStsMulticastMultisetLog.Exec
      ((honestForkChoice config checks sources anchorState anchorBlock assignment
      genesisTimeMs).toRsts start)}
    (h : Simulable x) (parentRoot : Root) (parent : BeaconBlock preset fork) (call : ℕ) (last : ℕ)
    (checkpoint : Checkpoint) (bound : Epoch) :
    NearJustifiedReadsSource (J := honestOf x) (e := toExecution h) parentRoot parent call last
        checkpoint bound ↔
        NearJustifiedReadsSourceOnRun x parentRoot parent call last checkpoint bound := by
  simp only [NearJustifiedReadsSource, NearJustifiedReadsSourceOnRun, honestCollision_toExecution,
    worldOf_state, toExecution_world, worldOf_view, worldOf_time]

/-- An honest voter set of a call keeps its stake in each counting state, up to the quorum reserve.

It is read on a run of the rsts framework. -/
def QuorumDriftWithinOnRun
    {preset : Preset} {fork : Fork} {config : Config} {checks : SignatureChecks}
    {sources : BlockSources preset fork} {anchorState : BeaconState preset fork}
    {anchorBlock : BeaconBlock preset fork} {assignment : Assignment preset}
    {genesisTimeMs : UInt64} {start : ValidatorIndex → Store preset fork}
    (x : Framework.RealStsMulticastMultisetLog.Exec
      ((honestForkChoice config checks sources anchorState anchorBlock assignment
      genesisTimeMs).toRsts start))
    (horizon : Epoch) (last : ℕ) : Prop :=
  ∀ u ∈ honestOf x,
    ∀ (n : ℕ) (head : Root) (pulled anc : BeaconState preset fork) (target : Checkpoint),
      timeOf x.lbl n ≤ last →
        Store.getPulledUpHeadState config (stateOf start (x.cfg n) u) head = Except.ok pulled →
          Store.getCurrentTarget config (stateOf start (x.cfg n) u) head = Except.ok target →
            (stateOf start (x.cfg n) u).blockStates[target.root]? = some anc →
              ∀ w ∈ honestOf x,
                ∀ (k : ℕ) (root : Root) (rootState state : BeaconState preset fork),
                  timeOf x.lbl k ≤ last →
                    (stateOf start (x.cfg k) w).blockStates[root]? = some rootState →
                      (stateOf start (x.cfg k) w).getCheckpointBlock root target.epoch =
                          Except.ok target.root →
                        (state = rootState ∨
                            ∃ (slot : Slot),
                              processSlots config checks rootState slot = Except.ok state) →
                          target.epoch ≤ getCurrentEpoch state →
                            UInt64.toNat (getCurrentEpoch state) ≤ UInt64.toNat target.epoch + 1 →
                              getCurrentEpoch state ≤ horizon →
                                ∀ (voters : Finset ValidatorIndex) (total pulledTotal : Gwei),
                                  (∀ v ∈ voters,
                                      v ∈ activeVoters pulled ∧
                                        (slashedFlagAt state (UInt64.toNat v)).getD false =
                                          false) →
                                    getTotalActiveBalance state = Except.ok total →
                                      getTotalActiveBalance pulled = Except.ok pulledTotal →
                                        2 * UInt64.toNat total +
                                              3 *
                                                stake
                                                  (fun (v : ValidatorIndex) =>
                                                    balanceAt pulled (UInt64.toNat v))
                                                  voters ≤
                                            2 * UInt64.toNat pulledTotal +
                                                3 *
                                                  stake
                                                    (fun (v : ValidatorIndex) =>
                                                      balanceAt state (UInt64.toNat v))
                                                    voters +
                                              quorumReserve config pulled anc ∨
                                          HonestCollisionOnRun x last

/-- The premise on the execution that the map gives is the premise read on the run. -/
theorem quorumDriftWithin_toExecution
    {preset : Preset} {fork : Fork} {config : Config} {checks : SignatureChecks}
    {sources : BlockSources preset fork} {anchorState : BeaconState preset fork}
    {anchorBlock : BeaconBlock preset fork} {assignment : Assignment preset}
    {genesisTimeMs : UInt64} {start : ValidatorIndex → Store preset fork}
    {x : Framework.RealStsMulticastMultisetLog.Exec
      ((honestForkChoice config checks sources anchorState anchorBlock assignment
      genesisTimeMs).toRsts start)}
    (h : Simulable x) (horizon : Epoch) (last : ℕ) :
    QuorumDriftWithin (J := honestOf x) (e := toExecution h) horizon last ↔
        QuorumDriftWithinOnRun x horizon last := by
  simp only [QuorumDriftWithin, QuorumDriftWithinOnRun, honestCollision_toExecution, worldOf_state,
    toExecution_world, worldOf_time]

/-- Each near honest head of the interval omits at most the exit reserve per full window epoch.

It is read on a run of the rsts framework. -/
def ReceiverWindowExitsNearOnRun
    {preset : Preset} {fork : Fork} {config : Config} {checks : SignatureChecks}
    {sources : BlockSources preset fork} {anchorState : BeaconState preset fork}
    {anchorBlock : BeaconBlock preset fork} {assignment : Assignment preset}
    {genesisTimeMs : UInt64} {start : ValidatorIndex → Store preset fork}
    (x : Framework.RealStsMulticastMultisetLog.Exec
      ((honestForkChoice config checks sources anchorState anchorBlock assignment
      genesisTimeMs).toRsts start))
    (parentEpoch : Epoch) (source : BeaconState preset fork) (firstSlot : Slot) (first : ℕ)
    (last : ℕ) : Prop :=
  ReceiverWindowExitsNearWithOnRun x parentEpoch source firstSlot first last
    (exitReserve config source)

/-- The premise on the execution that the map gives is the premise read on the run. -/
theorem receiverWindowExitsNear_toExecution
    {preset : Preset} {fork : Fork} {config : Config} {checks : SignatureChecks}
    {sources : BlockSources preset fork} {anchorState : BeaconState preset fork}
    {anchorBlock : BeaconBlock preset fork} {assignment : Assignment preset}
    {genesisTimeMs : UInt64} {start : ValidatorIndex → Store preset fork}
    {x : Framework.RealStsMulticastMultisetLog.Exec
      ((honestForkChoice config checks sources anchorState anchorBlock assignment
      genesisTimeMs).toRsts start)}
    (h : Simulable x) (parentEpoch : Epoch) (source : BeaconState preset fork) (firstSlot : Slot)
    (first : ℕ) (last : ℕ) :
    ReceiverWindowExitsNear (J := honestOf x) (e := toExecution h) parentEpoch source firstSlot
        first last ↔
        ReceiverWindowExitsNearOnRun x parentEpoch source firstSlot first last := by
  simp only [ReceiverWindowExitsNear, ReceiverWindowExitsNearOnRun,
    receiverWindowExitsNearWith_toExecution]

/-- A target with an honest quorum at a call is included by the start of the epoch after next.

It is read on a run of the rsts framework. -/
def TargetIncludedOnRun
    {preset : Preset} {fork : Fork} {config : Config} {checks : SignatureChecks}
    {sources : BlockSources preset fork} {anchorState : BeaconState preset fork}
    {anchorBlock : BeaconBlock preset fork} {assignment : Assignment preset}
    {genesisTimeMs : UInt64} {start : ValidatorIndex → Store preset fork}
    (x : Framework.RealStsMulticastMultisetLog.Exec
      ((honestForkChoice config checks sources anchorState anchorBlock assignment
      genesisTimeMs).toRsts start))
    (limit : ℕ) : Prop :=
  ∀ u ∈ honestOf x,
    ∀ (q n : ℕ),
      q ≤ n →
        timeOf x.lbl n ≤ limit →
          ∀ (head : ForkChoiceNode) (state : BeaconState preset fork) (total : Gwei)
            (target : Checkpoint) (voters : Finset ValidatorIndex),
            Store.getHead config (stateOf start (x.cfg q) u) = Except.ok head →
              Store.getPulledUpHeadState config (stateOf start (x.cfg q) u) head.root =
                  Except.ok state →
                Store.getCurrentTarget config (stateOf start (x.cfg q) u) head.root =
                    Except.ok target →
                  getTotalActiveBalance state = Except.ok total →
                    Store.getCurrentStoreEpoch config (stateOf start (x.cfg q) u) =
                        Except.ok target.epoch →
                      Store.getCurrentStoreEpoch config (stateOf start (x.cfg n) u) =
                        Except.ok target.epoch →
                        2 * UInt64.toNat total ≤
                         3 *
                          stake (fun (v : ValidatorIndex) => balanceAt state (UInt64.toNat v))
                          voters →
                        ∀ (next : UInt64) (first : Slot) (begin : UInt64),
                         addChecked target.epoch 1 = Except.ok next →
                          computeStartSlotAtEpoch preset next = Except.ok first →
                          computeTimeAtSlotMs config genesisTimeMs first = Except.ok begin →
                           (∀ v ∈ voters,
                            v ∈ honestOf x ∧
                             SignsTargetOnRun x v target (begin.toNat - 1)) →
                            ∀ w ∈ honestOf x,
                            ∀ (k : ℕ) (current : Epoch),
                             timeOf x.lbl k ≤ limit →
                              timeOf x.lbl n ≤ timeOf x.lbl k →
                              UpToDate config checks sources (timeOf x.lbl k)
                                (viewOf (x.cfg k) w) (stateOf start (x.cfg k) w) →
                               Store.getCurrentStoreEpoch config
                                 (stateOf start (x.cfg k) w) =
                                Except.ok current →
                                UInt64.toNat target.epoch + 2 ≤
                                 UInt64.toNat current →
                                ∀ (root : Root) (rootEpoch : Epoch),
                                 (stateOf start (x.cfg k) w).getBlockEpoch
                                   root =
                                  Except.ok rootEpoch →
                                  rootEpoch ≤ target.epoch →
                                  (stateOf start (x.cfg k)
                                      w).getCheckpointBlock
                                    root target.epoch =
                                    Except.ok target.root →
                                   HonestHeadsCoverOnRun x root
                                    (timeOf x.lbl n) (timeOf x.lbl k) →
                                    (∃ (seed : Root) (seedBlock :
                                     BeaconBlock preset fork)
                                     (seedState :
                                     BeaconState preset fork),
                                     (stateOf start (x.cfg k)
                                        w).blocks[seed]? =
                                      some seedBlock ∧
                                      (stateOf start (x.cfg k)
                                         w).blockStates[seed]? =
                                       some seedState ∧
                                      (stateOf start (x.cfg k)
                                          w).isAncestor
                                        { root := seed }
                                        { root := root } =
                                        Except.ok true ∧
                                       target.epoch ≤
                                        computeEpochAtSlot
                                         preset
                                         seedBlock.slot ∧
                                        UInt64.toNat
                                          (computeEpochAtSlot
                                          preset
                                          seedBlock.slot) <
                                         UInt64.toNat
                                          target.epoch +
                                          2 ∧
                                        getBlockRoot seedState
                                          target.epoch =
                                          Except.ok
                                          target.root ∧
                                         (target.epoch ≤
                                          seedState.currentJustifiedCheckpoint.epoch ∨
                                          (∃ (altair :
                                           Fork.altair ≤
                                            fork),
                                           ∀ v ∈ voters,
                                            TargetFlagAt
                                            (recentParticipation
                                             seedState
                                             altair
                                             (decide
                                              (computeEpochAtSlot
                                               preset
                                               seedBlock.slot =
                                              target.epoch)))
                                            (UInt64.toNat
                                             v)) ∨
                                          ∃ (before :
                                           fork <
                                            Fork.altair),
                                           ∀ v ∈ voters,
                                            ∃
                                            pending ∈
                                             recentPending
                                              seedState
                                              before
                                              (decide
                                              (computeEpochAtSlot
                                                preset
                                                seedBlock.slot =
                                               target.epoch)),
                                            pending.data.target =
                                              target ∧
                                             ∃ (indices
                                              :
                                              List
                                              ValidatorIndex),
                                              getPendingAttestingIndices
                                                seedState
                                                pending =
                                               Except.ok
                                                indices ∧
                                              v ∈
                                               indices)) ∨
                                    HonestCollisionOnRun x limit

/-- The premise on the execution that the map gives is the premise read on the run. -/
theorem targetIncluded_toExecution
    {preset : Preset} {fork : Fork} {config : Config} {checks : SignatureChecks}
    {sources : BlockSources preset fork} {anchorState : BeaconState preset fork}
    {anchorBlock : BeaconBlock preset fork} {assignment : Assignment preset}
    {genesisTimeMs : UInt64} {start : ValidatorIndex → Store preset fork}
    {x : Framework.RealStsMulticastMultisetLog.Exec
      ((honestForkChoice config checks sources anchorState anchorBlock assignment
      genesisTimeMs).toRsts start)}
    (h : Simulable x) (limit : ℕ) : TargetIncluded (J := honestOf x) (e := toExecution h) limit ↔
        TargetIncludedOnRun x limit := by
  simp only [TargetIncluded, TargetIncludedOnRun, honestCollision_toExecution, worldOf_state,
    toExecution_world, honestHeadsCover_toExecution, worldOf_time, worldOf_view,
    signsTarget_toExecution]

/-- The inputs of the coverage step for one walked member of one call.

It is read on a run of the rsts framework. -/
def MemberObligationsOnRun
    {preset : Preset} {fork : Fork} {config : Config} {checks : SignatureChecks}
    {sources : BlockSources preset fork} {anchorState : BeaconState preset fork}
    {anchorBlock : BeaconBlock preset fork} {assignment : Assignment preset}
    {genesisTimeMs : UInt64} {start : ValidatorIndex → Store preset fork}
    (x : Framework.RealStsMulticastMultisetLog.Exec
      ((honestForkChoice config checks sources anchorState anchorBlock assignment
      genesisTimeMs).toRsts start))
    [DecidablePred (· ∈ honestOf x)] (u : ValidatorIndex) (n : ℕ)
    (head : Root) (checkpoint : Checkpoint) (source : BeaconState preset fork) (slot : Slot)
    (member : Root) (limit : ℕ) : Prop :=
  ∀ (block parent : BeaconBlock preset fork) (first last beforeBlock : Slot)
    (boost maximum support discount adversary : Gwei)
    (parentParticipants : Std.TreeSet ValidatorIndex compare),
    (stateOf start (x.cfg n) u).block member = Except.ok block →
      (stateOf start (x.cfg n) u).block block.parentRoot = Except.ok parent →
        computeProposerScore config source = Except.ok boost →
          addChecked parent.slot 1 = Except.ok first →
            subChecked slot 1 = Except.ok last →
              subChecked block.slot 1 = Except.ok beforeBlock →
                (stateOf start (x.cfg n) u).computeCommitteeWeightBetweenSlots head source first
                      last =
                    Except.ok maximum →
                  (stateOf start (x.cfg n) u).getCommitteesBetweenSlots head first beforeBlock =
                      Except.ok parentParticipants →
                    (stateOf start (x.cfg n) u).scoreFromTally
                          ((stateOf start (x.cfg n) u).tallyVotes source)
                          { root := member : ForkChoiceNode } =
                        Except.ok support →
                      Store.computeEmptySlotSupportDiscount config (stateOf start (x.cfg n) u)
                            head source member =
                          Except.ok discount →
                        Store.getAdversarialWeight config (stateOf start (x.cfg n) u) head source
                              member =
                            Except.ok adversary →
                          ∃ (shift : ℕ),
                            UInt64.toNat maximum + UInt64.toNat boost +
                                    2 * UInt64.toNat adversary +
                                  shift <
                                UInt64.toNat discount + 2 * UInt64.toNat support ∧
                              RunDriftReserve (config := config) (checks := checks) (J :=
                                  honestOf x) source shift ∧
                                (∀ (target : Checkpoint),
                                    Store.getCurrentTarget config (stateOf start (x.cfg n) u)
                                          head =
                                        Except.ok target →
                                      EarlyJustifiedReadsSourceOnRun x block.parentRoot parent n
                                        limit checkpoint target) ∧
                                  (∀ x_1 ∈ honestOf x,
                                      ∀ (m : ℕ) (referenceSlot finish : Slot),
                                        limit ≤ timeOf x.lbl m →
                                          UpToDate config checks sources (timeOf x.lbl m)
                                              (viewOf (x.cfg m) x_1)
                                              (stateOf start (x.cfg m) x_1) →
                                            Store.getCurrentSlot config
                                                  (stateOf start (x.cfg m) x_1) =
                                                Except.ok referenceSlot →
                                              subChecked referenceSlot 1 = Except.ok finish →
                                                SourceWindowReserveWith (config := config) (J :=
                                                  honestOf x) (stateOf start (x.cfg n) u) head
                                                  source first finish (exitReserveNear source)) ∧
                                    LateDutyMajorityOnRun x
                                        (computeEpochAtSlot preset parent.slot) (timeOf x.lbl n)
                                        limit ∧
                                      NewlyActiveVotersInHeadWindowOnRun x block.parentRoot
                                        (timeOf x.lbl n) limit

/-- The premise on the execution that the map gives is the premise read on the run. -/
theorem memberObligations_toExecution
    {preset : Preset} {fork : Fork} {config : Config} {checks : SignatureChecks}
    {sources : BlockSources preset fork} {anchorState : BeaconState preset fork}
    {anchorBlock : BeaconBlock preset fork} {assignment : Assignment preset}
    {genesisTimeMs : UInt64} {start : ValidatorIndex → Store preset fork}
    {x : Framework.RealStsMulticastMultisetLog.Exec
      ((honestForkChoice config checks sources anchorState anchorBlock assignment
      genesisTimeMs).toRsts start)}
    (h : Simulable x) [DecidablePred (· ∈ honestOf x)]
    (u : ValidatorIndex) (n : ℕ) (head : Root) (checkpoint : Checkpoint)
    (source : BeaconState preset fork) (slot : Slot) (member : Root) (limit : ℕ) :
    MemberObligations (J := honestOf x) (e := toExecution h) u n head checkpoint source slot member
        limit ↔
        MemberObligationsOnRun x u n head checkpoint source slot member limit := by
  simp only [MemberObligations, MemberObligationsOnRun, newlyActiveVotersInHeadWindow_toExecution,
    worldOf_time, toExecution_world, lateDutyMajority_toExecution, worldOf_state, worldOf_view,
    earlyJustifiedReadsSource_toExecution]

/-- The honest count of a call, with the call's pin reserve on top of `margin`.

It is read on a run of the rsts framework. -/
def ReservedTargetVotesOnRun
    {preset : Preset} {fork : Fork} {config : Config} {checks : SignatureChecks}
    {sources : BlockSources preset fork} {anchorState : BeaconState preset fork}
    {anchorBlock : BeaconBlock preset fork} {assignment : Assignment preset}
    {genesisTimeMs : UInt64} {start : ValidatorIndex → Store preset fork}
    (x : Framework.RealStsMulticastMultisetLog.Exec
      ((honestForkChoice config checks sources anchorState anchorBlock assignment
      genesisTimeMs).toRsts start))
    (margin : ℕ) (u : ValidatorIndex) (n : ℕ) (head : Root) : Prop :=
  ∀ (pulled anc fin : BeaconState preset fork) (target : Checkpoint),
    Store.getPulledUpHeadState config (stateOf start (x.cfg n) u) head = Except.ok pulled →
      Store.getCurrentTarget config (stateOf start (x.cfg n) u) head = Except.ok target →
        (stateOf start (x.cfg n) u).blockStates[target.root]? = some anc →
          (getCurrentEpoch anchorState < anc.finalizedCheckpoint.epoch →
              (stateOf start (x.cfg n) u).blockStates[anc.finalizedCheckpoint.root]? = some fin) →
            (anc.finalizedCheckpoint.epoch ≤ getCurrentEpoch anchorState → fin = anchorState) →
              HonestTargetVotesOnRun x (margin + pinReserve config pulled anc fin) u n head

/-- The premise on the execution that the map gives is the premise read on the run. -/
theorem reservedTargetVotes_toExecution
    {preset : Preset} {fork : Fork} {config : Config} {checks : SignatureChecks}
    {sources : BlockSources preset fork} {anchorState : BeaconState preset fork}
    {anchorBlock : BeaconBlock preset fork} {assignment : Assignment preset}
    {genesisTimeMs : UInt64} {start : ValidatorIndex → Store preset fork}
    {x : Framework.RealStsMulticastMultisetLog.Exec
      ((honestForkChoice config checks sources anchorState anchorBlock assignment
      genesisTimeMs).toRsts start)}
    (h : Simulable x) (margin : ℕ) (u : ValidatorIndex) (n : ℕ) (head : Root) :
    ReservedTargetVotes (J := honestOf x) (e := toExecution h) margin u n head ↔
        ReservedTargetVotesOnRun x margin u n head := by
  simp only [ReservedTargetVotes, ReservedTargetVotesOnRun, honestTargetVotes_toExecution,
    worldOf_state, toExecution_world]

/-- The inputs of one confirming call that the call step assumes.

It is read on a run of the rsts framework. -/
def CallObligationsOnRun
    {preset : Preset} {fork : Fork} {config : Config} {checks : SignatureChecks}
    {sources : BlockSources preset fork} {anchorState : BeaconState preset fork}
    {anchorBlock : BeaconBlock preset fork} {assignment : Assignment preset}
    {genesisTimeMs : UInt64} {start : ValidatorIndex → Store preset fork}
    (x : Framework.RealStsMulticastMultisetLog.Exec
      ((honestForkChoice config checks sources anchorState anchorBlock assignment
      genesisTimeMs).toRsts start))
    [DecidablePred (· ∈ honestOf x)] (margin : ℕ) (limit : ℕ)
    (u : ValidatorIndex) (optimistic : ℕ → OptimisticStore preset fork) (n : ℕ)
    (fcr : FastConfirmationStore) (after : FastConfirmationStore) : Prop :=
  ∀ (head : ForkChoiceNode) (slot : Slot) (start_1 : Root) (source : BeaconState preset fork)
    (chain later : List Root),
    Store.getHead config (stateOf start (x.cfg n) u) = Except.ok head →
      Store.getCurrentSlot config (stateOf start (x.cfg n) u) = Except.ok slot →
        (stateOf start (x.cfg n) u).SelectsStart config (optimistic n) after fcr.confirmedRoot
            head.root slot start_1 →
          (stateOf start (x.cfg n) u).checkpointState
                after.currentEpochObservedJustifiedCheckpoint =
              Except.ok source →
            (stateOf start (x.cfg n) u).getAncestorRoots head.root start_1 =
                Except.ok (chain ++ after.confirmedRoot :: later) →
              (∀ (slot : Slot) (pulled anc fin : BeaconState preset fork) (target : Checkpoint),
                  Store.getCurrentSlot config (stateOf start (x.cfg n) u) = Except.ok slot →
                    isStartSlotAtEpoch preset slot = Except.ok false →
                      Store.getPulledUpHeadState config (stateOf start (x.cfg n) u) head.root =
                          Except.ok pulled →
                        Store.getCurrentTarget config (stateOf start (x.cfg n) u) head.root =
                            Except.ok target →
                          (stateOf start (x.cfg n) u).blockStates[target.root]? = some anc →
                            (getCurrentEpoch anchorState < anc.finalizedCheckpoint.epoch →
                                (stateOf start (x.cfg n)
                                        u).blockStates[anc.finalizedCheckpoint.root]? =
                                  some fin) →
                              (anc.finalizedCheckpoint.epoch ≤ getCurrentEpoch anchorState →
                                  fin = anchorState) →
                                TargetCountBoundsOnRun x
                                  (margin + pinReserve config pulled anc fin) u n head.root) ∧
                AcceptedRealizedRecent (stateOf start (x.cfg n) u)
                    (chain ++ [after.confirmedRoot]) ∧
                  AcceptedRealizedHead (stateOf start (x.cfg n) u) config head.root
                      (chain ++ [after.confirmedRoot]) ∧
                    ∀ member ∈ chain ++ [after.confirmedRoot],
                      MemberObligationsOnRun x u n head.root
                        after.currentEpochObservedJustifiedCheckpoint source slot member limit

/-- The premise on the execution that the map gives is the premise read on the run. -/
theorem callObligations_toExecution
    {preset : Preset} {fork : Fork} {config : Config} {checks : SignatureChecks}
    {sources : BlockSources preset fork} {anchorState : BeaconState preset fork}
    {anchorBlock : BeaconBlock preset fork} {assignment : Assignment preset}
    {genesisTimeMs : UInt64} {start : ValidatorIndex → Store preset fork}
    {x : Framework.RealStsMulticastMultisetLog.Exec
      ((honestForkChoice config checks sources anchorState anchorBlock assignment
      genesisTimeMs).toRsts start)}
    (h : Simulable x) [DecidablePred (· ∈ honestOf x)] (margin : ℕ)
    (limit : ℕ) (u : ValidatorIndex) (optimistic : ℕ → OptimisticStore preset fork) (n : ℕ)
    (fcr : FastConfirmationStore) (after : FastConfirmationStore) :
    CallObligations (J := honestOf x) (e := toExecution h) margin limit u optimistic n fcr after ↔
        CallObligationsOnRun x margin limit u optimistic n fcr after := by
  simp only [CallObligations, CallObligationsOnRun, memberObligations_toExecution, worldOf_state,
    toExecution_world, targetCountBounds_toExecution]

/-- An earlier call checked the target of a block's epoch.

It is read on a run of the rsts framework. -/
def TargetCheckedOnRun
    {preset : Preset} {fork : Fork} {config : Config} {checks : SignatureChecks}
    {sources : BlockSources preset fork} {anchorState : BeaconState preset fork}
    {anchorBlock : BeaconBlock preset fork} {assignment : Assignment preset}
    {genesisTimeMs : UInt64} {start : ValidatorIndex → Store preset fork}
    (x : Framework.RealStsMulticastMultisetLog.Exec
      ((honestForkChoice config checks sources anchorState anchorBlock assignment
      genesisTimeMs).toRsts start))
    (margin : ℕ) (anchorRoot : Root) (u : ValidatorIndex) (n : ℕ) (epoch : Epoch) (root : Root)
    (coveredUntil : ℕ) : Prop :=
  ∃ k ≤ n,
    ∃ (origin : Root),
      (stateOf start (x.cfg n) u).getBlockEpoch root = Except.ok epoch ∧
        (stateOf start (x.cfg n) u).getBlockEpoch origin = Except.ok epoch ∧
          (stateOf start (x.cfg n) u).isAncestor { root := root } { root := origin } =
              Except.ok true ∧
            (origin = anchorRoot ∨
                ∃ (head : ForkChoiceNode),
                  UpToDate config checks sources (timeOf x.lbl k) (viewOf (x.cfg k) u)
                      (stateOf start (x.cfg k) u) ∧
                    Store.getCurrentStoreEpoch config (stateOf start (x.cfg k) u) =
                        Except.ok epoch ∧
                      Store.getHead config (stateOf start (x.cfg k) u) = Except.ok head ∧
                        Store.willCurrentTargetBeJustified config (stateOf start (x.cfg k) u)
                              head.root =
                            Except.ok true ∧
                          (stateOf start (x.cfg k) u).isAncestor { root := head.root }
                                { root := origin } =
                              Except.ok true ∧
                            ReservedTargetVotesOnRun x margin u k head.root ∧
                              ∃ (slot : Slot) (begin : UInt64),
                                Store.getCurrentSlot config (stateOf start (x.cfg k) u) =
                                    Except.ok slot ∧
                                  computeTimeAtSlotMs config genesisTimeMs slot =
                                      Except.ok begin ∧
                                    timeOf x.lbl k = begin.toNat) ∧
              HonestHeadsCoverOnRun x origin (timeOf x.lbl k) coveredUntil

/-- The premise on the execution that the map gives is the premise read on the run. -/
theorem targetChecked_toExecution
    {preset : Preset} {fork : Fork} {config : Config} {checks : SignatureChecks}
    {sources : BlockSources preset fork} {anchorState : BeaconState preset fork}
    {anchorBlock : BeaconBlock preset fork} {assignment : Assignment preset}
    {genesisTimeMs : UInt64} {start : ValidatorIndex → Store preset fork}
    {x : Framework.RealStsMulticastMultisetLog.Exec
      ((honestForkChoice config checks sources anchorState anchorBlock assignment
      genesisTimeMs).toRsts start)}
    (h : Simulable x) (margin : ℕ) (anchorRoot : Root) (u : ValidatorIndex) (n : ℕ) (epoch : Epoch)
    (root : Root) (coveredUntil : ℕ) :
    TargetChecked (J := honestOf x) (e := toExecution h) margin anchorRoot u n epoch root
        coveredUntil ↔
        TargetCheckedOnRun x margin anchorRoot u n epoch root coveredUntil := by
  simp only [TargetChecked, TargetCheckedOnRun, honestHeadsCover_toExecution, worldOf_time,
    toExecution_world, worldOf_state, reservedTargetVotes_toExecution, worldOf_view]

/-- The checkpoint inputs of one call of the rule that confirmed `root` from `start`.

It is read on a run of the rsts framework. -/
def CallCheckpointInputsOnRun
    {preset : Preset} {fork : Fork} {config : Config} {checks : SignatureChecks}
    {sources : BlockSources preset fork} {anchorState : BeaconState preset fork}
    {anchorBlock : BeaconBlock preset fork} {assignment : Assignment preset}
    {genesisTimeMs : UInt64} {starts : ValidatorIndex → Store preset fork}
    (x : Framework.RealStsMulticastMultisetLog.Exec
      ((honestForkChoice config checks sources anchorState anchorBlock assignment
      genesisTimeMs).toRsts starts))
    (margin : ℕ) (anchorRoot : Root) (u : ValidatorIndex) (n : ℕ) (fcr : FastConfirmationStore)
    (head : ForkChoiceNode) (start : Root) (root : Root) : Prop :=
  (stateOf starts (x.cfg n) u).FastConfirmationChecked config fcr head.root start root ∧
    (stateOf starts (x.cfg n) u).isAncestor { root := head.root } { root := root } =
        Except.ok true ∧
      (∀ (slot : Slot),
          Store.getCurrentSlot config (stateOf starts (x.cfg n) u) = Except.ok slot →
            isStartSlotAtEpoch preset slot = Except.ok false →
              ReservedTargetVotesOnRun x margin u n head.root) ∧
        (∀ (epoch : Epoch),
            Store.getCurrentStoreEpoch config (stateOf starts (x.cfg n) u) = Except.ok epoch →
              (stateOf starts (x.cfg n) u).getBlockEpoch start = Except.ok epoch →
                TargetCheckedOnRun x margin anchorRoot u n epoch start (timeOf x.lbl n + 1)) ∧
          (∀ (slot : Slot) (epoch rootEpoch : Epoch),
              Store.getCurrentSlot config (stateOf starts (x.cfg n) u) = Except.ok slot →
                isStartSlotAtEpoch preset slot = Except.ok true →
                  Store.getCurrentStoreEpoch config (stateOf starts (x.cfg n) u) =
                      Except.ok epoch →
                    (stateOf starts (x.cfg n) u).getBlockEpoch root = Except.ok rootEpoch →
                      rootEpoch ≠ epoch) ∧
            ∀ (epoch : Epoch),
              Store.getCurrentStoreEpoch config (stateOf starts (x.cfg n) u) = Except.ok epoch →
                GENESIS_EPOCH + 1 < epoch ∧ getCurrentEpoch anchorState < epoch

/-- The premise on the execution that the map gives is the premise read on the run. -/
theorem callCheckpointInputs_toExecution
    {preset : Preset} {fork : Fork} {config : Config} {checks : SignatureChecks}
    {sources : BlockSources preset fork} {anchorState : BeaconState preset fork}
    {anchorBlock : BeaconBlock preset fork} {assignment : Assignment preset}
    {genesisTimeMs : UInt64} {starts : ValidatorIndex → Store preset fork}
    {x : Framework.RealStsMulticastMultisetLog.Exec
      ((honestForkChoice config checks sources anchorState anchorBlock assignment
      genesisTimeMs).toRsts starts)}
    (h : Simulable x) (margin : ℕ) (anchorRoot : Root) (u : ValidatorIndex) (n : ℕ)
    (fcr : FastConfirmationStore) (head : ForkChoiceNode) (start : Root) (root : Root) :
    CallCheckpointInputs (J := honestOf x) (e := toExecution h) margin anchorRoot u n fcr head start
        root ↔
        CallCheckpointInputsOnRun x margin anchorRoot u n fcr head start root := by
  simp only [CallCheckpointInputs, CallCheckpointInputsOnRun, worldOf_state, toExecution_world,
    targetChecked_toExecution, worldOf_time, reservedTargetVotes_toExecution]

end EthLib.Consensus.Models.Network
