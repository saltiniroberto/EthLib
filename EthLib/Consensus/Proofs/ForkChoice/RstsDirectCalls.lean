module

public import EthLib.Consensus.Proofs.ForkChoice.RstsDirectMiddle
public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.QuorumReserve
public import EthLib.Consensus.ForkChoice.FastConfirmation

/-!
# Proofs: the calls of the fast confirmation rule, read on the runs of the rsts framework

A run of calls is one validator running the rule at the steps of a list, each call on the last.

The validator is up at every step of the list, that is known there and not crashed there.

Each call reads the validator's own record at its step.

A count of a call reads the validator's store at the call's step, where it is known.
-/

@[expose] public section

namespace EthLib.Consensus.Models.Network.Direct

open Base Uint64 Models Serialization.Ssz

variable {preset : Preset} {fork : Fork}

variable {config : Config} {checks : SignatureChecks} {sources : BlockSources preset fork}
  {anchorState : BeaconState preset fork} {anchorBlock : BeaconBlock preset fork}
  {assignment : Assignment preset} {genesisTimeMs : UInt64} {anchor : Store preset fork}

/-! ## The calls of one validator -/

/-- One call of the rule in a run of calls by one validator, which is up at every step of the list.

Up is known and not crashed there, and each call reads the validator's record at its step. -/
def CallAt
    (x : Framework.RealStsMulticastMultisetLog.Exec
      (honestNode config checks sources anchorState anchorBlock assignment genesisTimeMs anchor))
    (u : ValidatorIndex) (optimistic : ℕ → OptimisticStore preset fork) (events : List ℕ)
    (first : FastConfirmationStore) (i n : ℕ) (fcr after : FastConfirmationStore) : Prop :=
  -- The validator is up at every step of the list.
  (∀ k ∈ events, ∃ l, (x.cfg k).nodes u = some l ∧ u ∉ (x.cfg k).crashed) ∧
  events[i]? = some n ∧
    -- The earlier calls, in order, each on the result of the one before.
    --
    -- Each reads the record of the validator, which the steps of the list all know.
    ((events.take i).map fun k => (stateOf (fun _ => anchor) (x.cfg k) u, optimistic k)).foldlM
      (fun fcr call => call.1.onFastConfirmation config call.2 fcr) first = .ok fcr ∧
    (stateOf (fun _ => anchor) (x.cfg n) u).onFastConfirmation config (optimistic n) fcr =
      .ok after

/-! ## The honest count of a call -/

/-- The honest count of a call, with the call's pin reserve on top of `margin`.

The reserve reads the call's pulled-up head state, its current target block's and finalized states.

The store read is the caller's own, at the call's step.

The counted validators are up and honest from `first` to `last`, up at slot starts after `since`. -/
def ReservedTargetVotes
    (x : Framework.RealStsMulticastMultisetLog.Exec
      (honestNode config checks sources anchorState anchorBlock assignment genesisTimeMs anchor))
    (since first last : ℕ) (margin : ℕ) (u : ValidatorIndex) (n : ℕ) (head : Root) : Prop :=
  ∀ l, (x.cfg n).nodes u = some l →
  ∀ (pulled anc fin : BeaconState preset fork) (target : Checkpoint),
    l.st.state.getPulledUpHeadState config head = .ok pulled →
    l.st.state.getCurrentTarget config head = .ok target →
    l.st.state.blockStates[target.root]? = some anc →
    (getCurrentEpoch anchorState < anc.finalizedCheckpoint.epoch →
      l.st.state.blockStates[anc.finalizedCheckpoint.root]? = some fin) →
    (anc.finalizedCheckpoint.epoch ≤ getCurrentEpoch anchorState → fin = anchorState) →
    HonestTargetVotes x since first last (margin + pinReserve config pulled anc fin) u n head

end EthLib.Consensus.Models.Network.Direct
