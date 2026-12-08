module

public import EthLib.Consensus.Proofs.ForkChoice.RstsDirectMiddle
public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.ConfirmedCalls

/-!
# Proofs: duties, reads after a call and the context of calls, on the runs of the rsts framework

A duty is asked of a validator at a clock reading only if it is up at a step with that reading.

Up is known there and not crashed there. The duty starts at the reading where it came online.

A read after a call bounds the steps of each store from below by the caller's clock at the call.

An honest validator in an inner set is one not corrupted at the step whose state is read.
-/

@[expose] public section

namespace EthLib.Consensus.Models.Network.Direct

open Base Uint64 Models Serialization.Ssz

variable {preset : Preset} {fork : Fork}

variable {config : Config} {checks : SignatureChecks} {sources : BlockSources preset fork}
  {anchorState : BeaconState preset fork} {anchorBlock : BeaconBlock preset fork}
  {assignment : Assignment preset} {genesisTimeMs : UInt64} {anchor : Store preset fork}

/-! ## The duties of honest validators -/

/-- The duty to vote from a time `stable` on, asked of each validator up at its deadline.

The validator votes at a step where its clock reads the deadline, as its duty asks.

It is asked only from the reading where the validator came online. -/
def Votes (stable : ℕ)
    (x : Framework.RealStsMulticastMultisetLog.Exec
      (honestNode config checks sources anchorState anchorBlock assignment genesisTimeMs anchor)) :
    Prop :=
  ∀ v slot committeeIndex time, assignment.committee v slot = some committeeIndex →
    IsAttestationDeadline fork config genesisTimeMs slot time →
    -- The validator came online at a reading no later than the deadline.
    ∀ m t₀, ComesOnlineAt x v m t₀ → t₀ ≤ time →
    stable ≤ time →
    -- The validator is up at a step where its clock reads the deadline.
    (∃ i, (x.cfg i).clock v = some time ∧ (x.cfg i).nodes v ≠ none ∧ v ∉ (x.cfg i).crashed) →
    ∃ n l attestation indexed, VoteAt x v slot committeeIndex time n l attestation indexed

/-- Assigned validators vote in the half-open slot interval `[first, last)`, if up at the deadline.

The selected vote also passes the committee check in its target state.

No vote is asked before the reading where the validator came online. -/
def VotesInSlots
    (x : Framework.RealStsMulticastMultisetLog.Exec
      (honestNode config checks sources anchorState anchorBlock assignment genesisTimeMs anchor))
    (first last : Slot) : Prop :=
  ∀ v slot committeeIndex deadline,
    first ≤ slot → slot < last →
    assignment.committee v slot = some committeeIndex →
    IsAttestationDeadline fork config genesisTimeMs slot deadline →
    ∀ m t₀, ComesOnlineAt x v m t₀ → t₀ ≤ deadline →
    (∃ i, (x.cfg i).clock v = some deadline ∧ (x.cfg i).nodes v ≠ none ∧
      v ∉ (x.cfg i).crashed) →
    ∃ n l attestation indexed,
      VoteAt x v slot committeeIndex deadline n l attestation indexed ∧
      VoteCommittees (config := config) (checks := checks) l.st.state attestation

/-- Duties due by the horizon produce votes that pass their target-state committee check.

A duty is asked of a validator up at a step where its clock reads the deadline.

No vote is asked before the reading where the validator came online. -/
def ValidatedDutyVotes
    (x : Framework.RealStsMulticastMultisetLog.Exec
      (honestNode config checks sources anchorState anchorBlock assignment genesisTimeMs anchor))
    (last : ℕ) : Prop :=
  ∀ v slot committeeIndex deadline,
    assignment.committee v slot = some committeeIndex →
    IsAttestationDeadline fork config genesisTimeMs slot deadline →
    ∀ m t₀, ComesOnlineAt x v m t₀ → t₀ ≤ deadline → deadline ≤ last →
    (∃ i, (x.cfg i).clock v = some deadline ∧ (x.cfg i).nodes v ≠ none ∧
      v ∉ (x.cfg i).crashed) →
    ∃ n l attestation indexed, VoteAt x v slot committeeIndex deadline n l attestation indexed ∧
      ∀ withTarget targetState,
        l.st.state.storeTargetCheckpointState config checks attestation.data.target =
          .ok withTarget →
        withTarget.checkpointState attestation.data.target = .ok targetState →
        checkAttestationCommittees targetState attestation = .ok ()

/-- Receivers process messages at slot boundaries up to `last`, when up then.

Each is up to date right after a tick of its own where its clock reads a slot start.

Each is asked only when up at a step with that reading, from the reading where it came online. -/
def Prompt
    (x : Framework.RealStsMulticastMultisetLog.Exec
      (honestNode config checks sources anchorState anchorBlock assignment genesisTimeMs anchor))
    (last : ℕ) : Prop :=
  ∀ w slot start, computeTimeAtSlotMs config genesisTimeMs slot = .ok start →
    ∀ m t₀, ComesOnlineAt x w m t₀ → t₀ ≤ start.toNat → start.toNat ≤ last →
    (∃ i, (x.cfg i).clock w = some start.toNat ∧ (x.cfg i).nodes w ≠ none ∧
        w ∉ (x.cfg i).crashed) →
      ∃ k l, x.lbl k = .tick w ∧ (x.cfg (k + 1)).nodes w = some l ∧
        (x.cfg (k + 1)).clock w = some start.toNat ∧
        UpToDate config checks sources start.toNat l.st.view l.st.state

/-! ## Honest validators in the states that stores read -/

/-- No validator honest at a store's step has a true slashed flag in a state counted there.

The stores are those at steps where their own clocks read at most the time.

The validators are those not corrupted at the store's step. -/
def HonestCountedStatesUnslashed
    (x : Framework.RealStsMulticastMultisetLog.Exec
      (honestNode config checks sources anchorState anchorBlock assignment genesisTimeMs anchor))
    (last : ℕ) : Prop :=
  ∀ w k l t state, (x.cfg k).nodes w = some l → (x.cfg k).clock w = some t → t ≤ last →
    CountedState l.st.state config state →
    ∀ v, v ∉ (x.cfg k).adv → (slashedFlagAt state v.toNat).getD false = false

/-- The duties of validators honest at a store's step agree with its head's committee windows.

The stores are those at steps where their own clocks read at most the time.

The validators are those not corrupted at the store's step. -/
def AssignmentWindowAgreement
    (x : Framework.RealStsMulticastMultisetLog.Exec
      (honestNode config checks sources anchorState anchorBlock assignment genesisTimeMs anchor))
    (last : ℕ) : Prop :=
  ∀ w k l t, (x.cfg k).nodes w = some l → (x.cfg k).clock w = some t → t ≤ last →
    ∀ (head : ForkChoiceNode) current first finish participants,
    l.st.state.getHead config = .ok head →
    l.st.state.getCurrentSlot config = .ok current → finish < current →
    (∀ headState, l.st.state.blockState head.root = .ok headState →
      (getCurrentEpoch headState).toNat + preset.MIN_SEED_LOOKAHEAD.toNat + 1 <
        (computeEpochAtSlot preset first).toNat + preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat) →
    l.st.state.getCommitteesBetweenSlots head.root first finish = .ok participants →
    ∀ v, v ∉ (x.cfg k).adv → (v ∈ participants ↔ ∃ slot committeeIndex, first ≤ slot ∧
      slot ≤ finish ∧ assignment.committee v slot = some committeeIndex)

/-! ## Reads of stores after a call

Each bounds the steps of a store from below by the reading of the caller's clock at the call.
-/

/-- Each later window weight read above a parent also succeeds with the source state's balances.

The stores are those whose clocks read from the caller's reading at the call to the last time.

The receiver's head descends from the parent, and the window ends before its current slot. -/
def SourceWindowReadsAbove
    (x : Framework.RealStsMulticastMultisetLog.Exec
      (honestNode config checks sources anchorState anchorBlock assignment genesisTimeMs anchor))
    (parentRoot : Root) (parent : BeaconBlock preset fork) (u : ValidatorIndex) (call last : ℕ)
    (source : BeaconState preset fork) : Prop :=
  ∀ tu, (x.cfg call).clock u = some tu →
  ∀ w k l t (head : ForkChoiceNode) state current first finish maximum,
    (x.cfg k).nodes w = some l → (x.cfg k).clock w = some t → tu ≤ t → t ≤ last →
    l.st.state.getHead config = .ok head →
    l.st.state.isAncestor head ⟨parentRoot, .pending⟩ = .ok true →
    l.st.state.getCurrentSlot config = .ok current →
    addChecked parent.slot 1 = .ok first → subChecked current 1 = .ok finish →
    l.st.state.checkpointState l.st.state.justifiedCheckpoint = .ok state →
    l.st.state.computeCommitteeWeightBetweenSlots head.root state first finish = .ok maximum →
    ∃ sourceMaximum,
      l.st.state.computeCommitteeWeightBetweenSlots head.root source first finish =
        .ok sourceMaximum

/-- The drift bound compares source and receiver stakes in the windows after a parent.

The receivers are read right after a tick of their own, from the caller's reading at the call on.

The stakes are of validators up and honest from the window's start to its end.

They are up at each slot start after `since`. -/
def WindowMarginDriftNear
    (x : Framework.RealStsMulticastMultisetLog.Exec
      (honestNode config checks sources anchorState anchorBlock assignment genesisTimeMs anchor))
    (parentRoot : Root) (parent : BeaconBlock preset fork) (u : ValidatorIndex)
    (call windowFirst since windowLast last : ℕ) (checkpoint : Checkpoint)
    (source : BeaconState preset fork) (shift : ℕ) : Prop :=
  ∀ tu, (x.cfg call).clock u = some tu →
  ∀ w k l t (head : ForkChoiceNode) state score sourceScore current epoch first finish maximum
    sourceMaximum,
    x.lbl k = .tick w → (x.cfg (k + 1)).nodes w = some l → (x.cfg (k + 1)).clock w = some t →
    tu ≤ t → t ≤ last →
    UpToDate config checks sources t l.st.view l.st.state →
    l.st.state.getHead config = .ok head →
    l.st.state.blocks[parentRoot]? = some parent →
    l.st.state.isAncestor head ⟨parentRoot, .pending⟩ = .ok true →
    l.st.state.getCurrentSlot config = .ok current →
    l.st.state.getCurrentStoreEpoch config = .ok epoch →
    epoch.toNat ≤ (computeEpochAtSlot preset parent.slot).toNat + 2 →
    checkpoint.epoch ≤ l.st.state.justifiedCheckpoint.epoch →
    l.st.state.getCheckpointBlock l.st.state.justifiedCheckpoint.root checkpoint.epoch =
      .ok checkpoint.root →
    addChecked parent.slot 1 = .ok first → subChecked current 1 = .ok finish →
    l.st.state.checkpointState l.st.state.justifiedCheckpoint = .ok state →
    computeProposerScore config state = .ok score →
    computeProposerScore config source = .ok sourceScore →
    l.st.state.computeCommitteeWeightBetweenSlots head.root state first finish = .ok maximum →
    l.st.state.computeCommitteeWeightBetweenSlots head.root source first finish =
      .ok sourceMaximum →
    ∀ p q : Finset ValidatorIndex,
    (∀ v ∈ p, v ∈ UpHonest x windowFirst windowLast ∧ UpAtSlotStarts x v since windowLast) →
    (∀ v ∈ q, v ∈ UpHonest x windowFirst windowLast ∧ UpAtSlotStarts x v since windowLast) →
    let sourceWeight := fun v => if v ∈ ((unslashedActiveBalances source).map (·.1)).toFinset
      then balanceAt source v.toNat else 0
    let receiverWeight := fun v => if v ∈ ((unslashedActiveBalances state).map (·.1)).toFinset
      then balanceAt state v.toNat else 0
    2 * stake sourceWeight p + stake sourceWeight q + maximum.toNat + score.toNat ≤
      2 * stake receiverWeight p + stake receiverWeight q + sourceMaximum.toNat +
        sourceScore.toNat + shift

/-- An assumption on the run: a near receiver justified after a call's source reads the source.

The receivers are up to date at their own clocks, from the caller's reading at the call on.

The justified epoch is at most the target's, and two honest stores may collide instead. -/
def EarlyJustifiedReadsSource
    (x : Framework.RealStsMulticastMultisetLog.Exec
      (honestNode config checks sources anchorState anchorBlock assignment genesisTimeMs anchor))
    (parentRoot : Root) (parent : BeaconBlock preset fork) (u : ValidatorIndex) (call last : ℕ)
    (checkpoint target : Checkpoint) : Prop :=
  ∀ tu, (x.cfg call).clock u = some tu →
  ∀ w k l t (head : ForkChoiceNode) epoch,
    (x.cfg k).nodes w = some l → (x.cfg k).clock w = some t → tu ≤ t → t ≤ last →
    UpToDate config checks sources t l.st.view l.st.state →
    l.st.state.getHead config = .ok head →
    l.st.state.blocks[parentRoot]? = some parent →
    l.st.state.isAncestor head ⟨parentRoot, .pending⟩ = .ok true →
    l.st.state.getCurrentStoreEpoch config = .ok epoch →
    epoch.toNat ≤ (computeEpochAtSlot preset parent.slot).toNat + 2 →
    -- The justified epoch is after the source's and at most the target's.
    checkpoint.epoch < l.st.state.justifiedCheckpoint.epoch →
    l.st.state.justifiedCheckpoint.epoch ≤ target.epoch →
    l.st.state.justifiedCheckpoint ≠ target →
    l.st.state.getCheckpointBlock l.st.state.justifiedCheckpoint.root checkpoint.epoch =
      .ok checkpoint.root ∨ HonestCollision x last

/-- A near receiver justified at most at the bound reads the source checkpoint.

The receivers are up to date at their own clocks, from the caller's reading at the call on.

Each meets the receiver condition since `since` at the last tick before its step.

Two honest stores may collide instead. -/
def NearJustifiedReadsSource
    (x : Framework.RealStsMulticastMultisetLog.Exec
      (honestNode config checks sources anchorState anchorBlock assignment genesisTimeMs anchor))
    (ΔW : ℕ) (parentRoot : Root) (parent : BeaconBlock preset fork) (u : ValidatorIndex)
    (since call last : ℕ) (checkpoint : Checkpoint) (bound : Epoch) : Prop :=
  ∀ tu, (x.cfg call).clock u = some tu →
  ∀ w k l t (head : ForkChoiceNode) epoch,
    (x.cfg k).nodes w = some l → (x.cfg k).clock w = some t → tu ≤ t → t ≤ last →
    -- The last tick before the step, which left its store, meets the receiver condition.
    (∀ m < k, x.lbl m = .tick w → (∀ j, m < j → j < k → x.lbl j ≠ .tick w) →
      ∀ lm, (x.cfg (m + 1)).nodes w = some lm → (x.cfg (m + 1)).clock w = some t →
      lm.st.state = l.st.state → lm.st.view ⊆ l.st.view → ReceiverCondition x 0 ΔW w since m t) →
    UpToDate config checks sources t l.st.view l.st.state →
    l.st.state.getHead config = .ok head →
    l.st.state.blocks[parentRoot]? = some parent →
    l.st.state.isAncestor head ⟨parentRoot, .pending⟩ = .ok true →
    l.st.state.getCurrentStoreEpoch config = .ok epoch →
    epoch.toNat ≤ (computeEpochAtSlot preset parent.slot).toNat + 2 →
    l.st.state.justifiedCheckpoint.epoch ≤ bound →
    (checkpoint.epoch ≤ l.st.state.justifiedCheckpoint.epoch ∧
      l.st.state.getCheckpointBlock l.st.state.justifiedCheckpoint.root checkpoint.epoch =
        .ok checkpoint.root) ∨ HonestCollision x last

/-! ## The context of a run of calls -/

/-- The premises of a run of calls by one validator, bundled once.

Each step of the list is read at the caller's own clock, which reads the start of a slot.

The caller's store at such a step is read where the caller is known. -/
structure CallsCtx
    (x : Framework.RealStsMulticastMultisetLog.Exec
      (honestNode config checks sources anchorState anchorBlock assignment genesisTimeMs anchor))
    (u : ValidatorIndex) (events : List ℕ) (firstSlot : Slot) (limit : ℕ) : Prop where
  anchored : getForkchoiceStore config anchorState anchorBlock = .ok anchor
  sound : Invariant anchorState
  anchorSlot : anchorBlock.slot = anchorState.slot
  anchorBoundary : isStartSlotAtEpoch preset anchorBlock.slot = .ok true
  slots : 0 < config.SLOT_DURATION_MS
  positive : 0 < preset.SLOTS_PER_EPOCH.toNat
  long : 1 < preset.SLOTS_PER_EPOCH
  window : 2 * preset.SLOTS_PER_EPOCH.toNat ≤ preset.SLOTS_PER_HISTORICAL_ROOT.toNat
  roots : HeldBlockStateRootsNonzero x limit
  absent : AnchorParentAbsent x limit
  anchorEpochBefore : getCurrentEpoch anchorState < computeEpochAtSlot preset firstSlot
  atSlots : ∀ i n l, events[i]? = some n → (x.cfg n).nodes u = some l → ∃ slot begin,
    l.st.state.getCurrentSlot config = .ok slot ∧
    slot.toNat = firstSlot.toNat + i ∧
    computeTimeAtSlotMs config genesisTimeMs slot = .ok begin ∧
    (x.cfg n).clock u = some begin.toNat

end EthLib.Consensus.Models.Network.Direct
