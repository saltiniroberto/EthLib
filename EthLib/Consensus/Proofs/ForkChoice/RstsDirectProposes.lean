module

public import EthLib.Consensus.Proofs.ForkChoice.RstsDirectTime

/-!
# Proofs: the duty to propose, on the runs of the rsts framework

A validator up at a step whose clock reads a slot's start has an up-to-date state there.

It is asked so only from the reading where it came online.

At the first such step it proposes, when its store names it as the slot's proposer.

The blocks a validator introduces are at most one per slot, and each is one of its proposals.

A block already in its own record before the step is a relay, and is not counted.
-/

@[expose] public section

namespace EthLib.Consensus.Models.Network.Direct

open Base Uint64 Models Serialization.Ssz Framework.RealStsMulticastMultisetLog

variable {preset : Preset} {fork : Fork} {config : Config} {sources : BlockSources preset fork}

variable {checks : SignatureChecks} {anchorState : BeaconState preset fork}
  {anchorBlock : BeaconBlock preset fork} {assignment : Assignment preset} {genesisTimeMs : UInt64}
  {anchor : Store preset fork}

/-! ## The duty to propose -/

/-- The duty to propose met at a slot's start, at the `n`-th step of a run.

Its local state `l` there is the first up-to-date one at a step where its clock reads the time.

The validator proposes at that step when its store names it. -/
structure ProposeAt
    (x : Exec (honestNode config checks sources anchorState anchorBlock assignment genesisTimeMs
      anchor))
    (v : ValidatorIndex) (slot : Slot) (time n : ℕ)
    (l : Local ValidatorIndex (Message preset fork)
      (RstsState (Store preset fork) (Message preset fork))) : Prop where
  -- The validator is known there, with that local state, and its clock reads the time.
  known : (x.cfg n).nodes v = some l
  atTime : (x.cfg n).clock v = some time
  -- Its store follows the time of genesis, and is up to date with its own record.
  genesis : l.st.state.genesisTimeMs = genesisTimeMs
  upToDate : UpToDate config checks sources time l.st.view l.st.state
  -- No earlier step where its clock reads the time has an up-to-date local state.
  first : ∀ k < n, ∀ lk : Local ValidatorIndex (Message preset fork)
      (RstsState (Store preset fork) (Message preset fork)),
    (x.cfg k).nodes v = some lk → (x.cfg k).clock v = some time →
      ¬ UpToDate config checks sources time lk.st.view lk.st.state
  -- When its store names it as the proposer of the slot, the step is its proposal.
  proposes : IsProposer config checks l.st.state slot v →
    ∃ signed, ProposalAt x v slot time n l signed

/-- A tick of `v` at the `n`-th step that puts the block on the wire. -/
def SendsBlock
    (x : Exec (honestNode config checks sources anchorState anchorBlock assignment genesisTimeMs
      anchor))
    (v : ValidatorIndex) (n : ℕ) (signed : SignedBeaconBlock preset fork) : Prop :=
  x.lbl n = .tick v ∧ ∃ e ∈ (x.cfg (n + 1)).sent - (x.cfg n).sent, e.msg = .block signed

/-- A tick of `v` that puts on the wire a block not in its own record before the step.

A block already in that record is a relay, and is not counted. -/
def OriginatesBlock
    (x : Exec (honestNode config checks sources anchorState anchorBlock assignment genesisTimeMs
      anchor))
    (v : ValidatorIndex) (n : ℕ) (signed : SignedBeaconBlock preset fork) : Prop :=
  SendsBlock x v n signed ∧ ∃ l, (x.cfg n).nodes v = some l ∧ .block signed ∉ l.st.view

/-- The duty to propose in the slots `[first, last)` on a run.

Its first part is asked of a validator up at a step whose clock reads the slot's start.

It is asked only from the reading where the validator came online.

Its second and third parts read the blocks a validator introduces, not its relays. -/
def Proposes (first last : Slot)
    (x : Exec (honestNode config checks sources anchorState anchorBlock assignment genesisTimeMs
      anchor)) : Prop :=
  (∀ v slot start, first ≤ slot → slot < last →
    computeTimeAtSlotMs config genesisTimeMs slot = .ok start →
    ∀ m t₀, ComesOnlineAt x v m t₀ → t₀ ≤ start.toNat →
    (∃ i, (x.cfg i).clock v = some start.toNat ∧ (x.cfg i).nodes v ≠ none ∧
      v ∉ (x.cfg i).crashed) →
    ∃ n l, ProposeAt x v slot start.toNat n l) ∧
  (∀ v n m (signed other : SignedBeaconBlock preset fork), OriginatesBlock x v n signed →
    OriginatesBlock x v m other → signed.message.slot = other.message.slot → signed = other) ∧
  ∀ v n (signed : SignedBeaconBlock preset fork), OriginatesBlock x v n signed →
    ∃ slot time l, ProposalAt x v slot time n l signed

end EthLib.Consensus.Models.Network.Direct
