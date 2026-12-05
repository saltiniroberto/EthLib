module

public import EthLib.Consensus.Proofs.ForkChoice.HonestProposal
public import EthLib.Consensus.Proofs.ForkChoice.RstsNodes
public import EthLib.Consensus.Proofs.Models.Network.RstsMap

/-!
# Proofs: the votes and proposals of honest validators, read on runs of the rsts framework

A vote or a proposal at a step of an execution reads the step's event, a send.

On a run, that step is a tick that puts the message on the wire, or an adversarial send.

Each reading on runs is equivalent to the reading on the execution that the map gives.
-/

@[expose] public section

namespace EthLib.Consensus.Models.Network

open Base Serialization.Ssz

variable {preset : Preset} {fork : Fork} {config : Config} {checks : SignatureChecks}
  {sources : BlockSources preset fork} {anchorState : BeaconState preset fork}
  {anchorBlock : BeaconBlock preset fork} {assignment : Assignment preset}
  {genesisTimeMs : UInt64} {start : ValidatorIndex → Store preset fork}

/-- Step `n` of a run sends the message `m` of `v`.

The step is a tick of `v` that puts `m` on the wire, addressed to every validator.

Otherwise it is an adversarial send of `m` by `v`. -/
def SendsAt
    (x : Framework.RealStsMulticastMultisetLog.Exec ((honestForkChoice config checks sources
      anchorState anchorBlock assignment genesisTimeMs).toRsts start))
    (n : ℕ) (v : ValidatorIndex) (m : Message preset fork) : Prop :=
  (x.lbl n = .tick v ∧ (x.cfg (n + 1)).sent =
    (⟨m, .all⟩ : Framework.RealStsMulticastMultisetLog.Addressed ValidatorIndex
      (Message preset fork)).sign v ::ₘ (x.cfg n).sent) ∨
    ∃ recipients, x.lbl n = .adversarial v m recipients

/-- Step `n` of the execution that the map gives sends `m` of `v` exactly when the run's step does.
-/
theorem events_eq_send_iff_sendsAt
    {x : Framework.RealStsMulticastMultisetLog.Exec ((honestForkChoice config checks sources
      anchorState anchorBlock assignment genesisTimeMs).toRsts start)}
    (h : Simulable x) (n : ℕ) (v : ValidatorIndex) (m : Message preset fork) :
    (toExecution h).events n = .send v m ↔ SendsAt x n v m :=
  toExecution_events_send_iff h n v m

/-- The vote of `v` at step `n`, read on a run.

The step sends the attestation at the time, from an up-to-date store.

That store reads it as the honest vote of `v` alone. -/
structure VoteAtOnRun
    (x : Framework.RealStsMulticastMultisetLog.Exec ((honestForkChoice config checks sources
      anchorState anchorBlock assignment genesisTimeMs).toRsts start))
    (v : ValidatorIndex) (slot : Slot) (committeeIndex : CommitteeIndex) (time n : ℕ)
    (attestation : Attestation preset fork) (indexed : IndexedAttestation preset fork) : Prop where
  -- The step sends the attestation.
  sends : SendsAt x n v (.attestation attestation)
  -- It sends it at the attestation deadline of the slot.
  atTime : timeOf x.lbl n = time
  -- The store of the validator then follows the time of genesis.
  genesis : (stateOf start (x.cfg n) v).genesisTimeMs = genesisTimeMs
  -- That store is up to date.
  upToDate : UpToDate config checks sources time (viewOf (x.cfg n) v) (stateOf start (x.cfg n) v)
  -- The data of the attestation is that of an honest vote from that store, for the committee.
  honestData : HonestVoteData config checks (stateOf start (x.cfg n) v) slot committeeIndex
    attestation.data
  -- That store reads the attestation, with a valid signature.
  reads : ReadsAttestation config checks (stateOf start (x.cfg n) v) attestation indexed
  -- It reads the attestation as the vote of the validator alone.
  alone : indexed.attestingIndices.data.toList = [v]

/-- A vote on the execution that the map gives is the same vote read on the run. -/
theorem voteAt_toExecution
    {x : Framework.RealStsMulticastMultisetLog.Exec ((honestForkChoice config checks sources
      anchorState anchorBlock assignment genesisTimeMs).toRsts start)}
    (h : Simulable x) (v : ValidatorIndex) (slot : Slot) (committeeIndex : CommitteeIndex)
    (time n : ℕ) (attestation : Attestation preset fork)
    (indexed : IndexedAttestation preset fork) :
    VoteAt (toExecution h) v slot committeeIndex time n attestation indexed ↔
      VoteAtOnRun x v slot committeeIndex time n attestation indexed := by
  constructor
  · intro vote
    refine ⟨(events_eq_send_iff_sendsAt h n v _).mp vote.sends, ?_, ?_, ?_, ?_, ?_, vote.alone⟩
    · simpa only [toExecution_world, worldOf_time, worldOf_view, worldOf_state] using vote.atTime
    · simpa only [toExecution_world, worldOf_time, worldOf_view, worldOf_state] using vote.genesis
    · simpa only [toExecution_world, worldOf_time, worldOf_view, worldOf_state] using vote.upToDate
    · simpa only [toExecution_world, worldOf_time, worldOf_view, worldOf_state]
        using vote.honestData
    · simpa only [toExecution_world, worldOf_time, worldOf_view, worldOf_state] using vote.reads
  · intro vote
    refine ⟨(events_eq_send_iff_sendsAt h n v _).mpr vote.sends, ?_, ?_, ?_, ?_, ?_, vote.alone⟩
    · simpa only [toExecution_world, worldOf_time, worldOf_view, worldOf_state] using vote.atTime
    · simpa only [toExecution_world, worldOf_time, worldOf_view, worldOf_state] using vote.genesis
    · simpa only [toExecution_world, worldOf_time, worldOf_view, worldOf_state] using vote.upToDate
    · simpa only [toExecution_world, worldOf_time, worldOf_view, worldOf_state]
        using vote.honestData
    · simpa only [toExecution_world, worldOf_time, worldOf_view, worldOf_state] using vote.reads

/-- The proposal of `v` at step `n`, read on a run.

The step sends the block at the start of the slot, from an up-to-date store.

That store names `v` as the proposer, and accepts the block, which builds on its head. -/
structure ProposalAtOnRun
    (x : Framework.RealStsMulticastMultisetLog.Exec ((honestForkChoice config checks sources
      anchorState anchorBlock assignment genesisTimeMs).toRsts start))
    (v : ValidatorIndex) (slot : Slot) (time n : ℕ) (signed : SignedBeaconBlock preset fork) :
    Prop where
  sends : SendsAt x n v (.block signed)
  atTime : timeOf x.lbl n = time
  -- The time is the start of the slot.
  atStart : ∃ begin, computeTimeAtSlotMs config genesisTimeMs slot = .ok begin ∧
    time = begin.toNat
  inSlot : signed.message.slot = slot
  proposer : signed.message.proposerIndex = v
  genesis : (stateOf start (x.cfg n) v).genesisTimeMs = genesisTimeMs
  upToDate : UpToDate config checks sources time (viewOf (x.cfg n) v) (stateOf start (x.cfg n) v)
  -- The store names the validator as the proposer of the slot.
  names : IsProposer config checks (stateOf start (x.cfg n) v) slot v
  -- The block builds on the head node, with the payload status of the head from Gloas.
  onHead : ∃ head parent, (stateOf start (x.cfg n) v).getHead config = .ok head ∧
    head.root = signed.message.parentRoot ∧
    (stateOf start (x.cfg n) v).blocks[signed.message.parentRoot]? = some parent ∧
    Store.parentPayloadStatus signed.message parent = head.payloadStatus
  -- The store does not hold the block yet, and its block handler accepts it.
  fresh : ∀ root, SszType.hashTreeRoot signed.message = .ok root →
    (stateOf start (x.cfg n) v).blocks.contains root = false
  accepted : ∃ after, (stateOf start (x.cfg n) v).onBlock config checks sources signed = .ok after

/-- A proposal on the execution that the map gives is the same proposal read on the run. -/
theorem proposalAt_toExecution
    {x : Framework.RealStsMulticastMultisetLog.Exec ((honestForkChoice config checks sources
      anchorState anchorBlock assignment genesisTimeMs).toRsts start)}
    (h : Simulable x) (v : ValidatorIndex) (slot : Slot) (time n : ℕ)
    (signed : SignedBeaconBlock preset fork) :
    ProposalAt (toExecution h) v slot time n signed ↔ ProposalAtOnRun x v slot time n signed := by
  constructor
  · intro prop
    refine ⟨(events_eq_send_iff_sendsAt h n v _).mp prop.sends, ?_, prop.atStart, prop.inSlot,
      prop.proposer, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simpa only [toExecution_world, worldOf_time, worldOf_view, worldOf_state] using prop.atTime
    · simpa only [toExecution_world, worldOf_time, worldOf_view, worldOf_state] using prop.genesis
    · simpa only [toExecution_world, worldOf_time, worldOf_view, worldOf_state] using prop.upToDate
    · simpa only [toExecution_world, worldOf_time, worldOf_view, worldOf_state] using prop.names
    · simpa only [toExecution_world, worldOf_time, worldOf_view, worldOf_state] using prop.onHead
    · simpa only [toExecution_world, worldOf_time, worldOf_view, worldOf_state] using prop.fresh
    · simpa only [toExecution_world, worldOf_time, worldOf_view, worldOf_state] using prop.accepted
  · intro prop
    refine ⟨(events_eq_send_iff_sendsAt h n v _).mpr prop.sends, ?_, prop.atStart, prop.inSlot,
      prop.proposer, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simpa only [toExecution_world, worldOf_time, worldOf_view, worldOf_state] using prop.atTime
    · simpa only [toExecution_world, worldOf_time, worldOf_view, worldOf_state] using prop.genesis
    · simpa only [toExecution_world, worldOf_time, worldOf_view, worldOf_state] using prop.upToDate
    · simpa only [toExecution_world, worldOf_time, worldOf_view, worldOf_state] using prop.names
    · simpa only [toExecution_world, worldOf_time, worldOf_view, worldOf_state] using prop.onHead
    · simpa only [toExecution_world, worldOf_time, worldOf_view, worldOf_state] using prop.fresh
    · simpa only [toExecution_world, worldOf_time, worldOf_view, worldOf_state] using prop.accepted

end EthLib.Consensus.Models.Network
