module

public import EthLib.Consensus.Proofs.ForkChoice.RstsDirectProjection

/-!
# Proofs: the duty to run the fast confirmation rule, on the runs of the rsts framework

A run of the rule is a tick of a validator at a slot's start, from an up-to-date store.

The tick keeps the store and the record, and records the slot and the rule's new store.

The duty is asked of a validator up at a step whose clock reads the slot's start.

It is asked only from the reading where the validator came online.
-/

@[expose] public section

namespace EthLib.Consensus.Models.Network.Direct

open Framework.RealStsMulticastMultisetLog
open Base Uint64 Models Serialization.Ssz

variable {preset : Preset} {fork : Fork}
variable {config : Config} {checks : SignatureChecks} {sources : BlockSources preset fork}
  {genesisTimeMs : UInt64} {anchorState : BeaconState preset fork}
  {anchorBlock : BeaconBlock preset fork} {assignment : Assignment preset}
  {start : ValidatorIndex → ConfirmingState preset fork}

/-! ## The duty to run the rule -/

/-- A run of the rule by a validator at the `n`-th step of a run, a tick from the local state `l`.

The tick leaves the store and the record, and records the slot and the rule's new store. -/
structure ConfirmAt
    (x : Exec (confirmingNode config checks sources genesisTimeMs anchorState anchorBlock assignment
      start))
    (v : ValidatorIndex) (slot : Slot) (time n : ℕ)
    (l : Local ValidatorIndex (Message preset fork)
      (RstsState (ConfirmingState preset fork) (Message preset fork)))
    (fcr : FastConfirmationStore) : Prop where
  -- The step is a tick of the validator, known there with that local state.
  tick : x.lbl n = .tick v
  known : (x.cfg n).nodes v = some l
  -- After the tick, the state keeps the store and the record, with the slot and the rule's store.
  moves : (x.cfg (n + 1)).nodes v =
    some ⟨⟨⟨l.st.state.store, fcr, some slot⟩, l.st.view⟩, ⟨⟨l.st.state.store, fcr, some slot⟩,
      l.st.view⟩⟩
  -- The validator's clock then reads the time, the start of the slot.
  atTime : (x.cfg n).clock v = some time
  atStart : IsSlotStart config genesisTimeMs slot time
  -- The rule has not yet run for the slot.
  fresh : ∀ last, l.st.state.lastSlot = some last → last < slot
  -- The store follows the time of genesis, is up to date with the record, and is in the slot.
  genesis : l.st.state.store.genesisTimeMs = genesisTimeMs
  upToDate : UpToDate config checks sources time l.st.view l.st.state.store
  current : l.st.state.store.getCurrentSlot config = .ok slot
  -- The rule's new store is the one the rule computes from the store and its previous one.
  confirmed : ∃ optimistic,
    l.st.state.store.onFastConfirmation config optimistic l.st.state.fcr = .ok fcr

/-- The duty to run the rule for a set of slots from `stable` on.

It is asked of each validator up at a step whose clock reads the slot's start.

It is asked only from the reading where the validator came online. -/
def Confirms (slots : Set Slot) (stable : ℕ)
    (x : Exec (confirmingNode config checks sources genesisTimeMs anchorState anchorBlock assignment
      start)) : Prop :=
  ∀ v, ∀ slot ∈ slots, ∀ time, IsSlotStart config genesisTimeMs slot time →
    ∀ m t₀, ComesOnlineAt x v m t₀ → t₀ ≤ time → stable ≤ time →
    (∃ i, (x.cfg i).clock v = some time ∧ (x.cfg i).nodes v ≠ none ∧ v ∉ (x.cfg i).crashed) →
    ∃ n l fcr, ConfirmAt x v slot time n l fcr

end EthLib.Consensus.Models.Network.Direct
