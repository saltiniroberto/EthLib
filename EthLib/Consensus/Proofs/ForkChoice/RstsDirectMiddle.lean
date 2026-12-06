module

public import EthLib.Consensus.Proofs.ForkChoice.RstsDirectTime
public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.HistoricalStatements
public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.QuorumReserve

/-!
# Proofs: the conditions of the fast confirmation rule, read on the runs of the rsts framework

These are the run conditions and the counts of honest stake that the fast confirmation rule reads.

A validator's time is the reading of its own clock at the step where its state is read.

Where only the wire is read at a step, its time is the real time of that step.

A validator whose state is read at a step is honest there when its state is known there.

A counted validator or a signer is honest at a step when not corrupted, or up throughout a window.
-/

@[expose] public section

namespace EthLib.Consensus.Models.Network.Direct

open Base Uint64 Models Serialization.Ssz

variable {preset : Preset} {fork : Fork}

variable {config : Config} {checks : SignatureChecks} {sources : BlockSources preset fork}
  {anchorState : BeaconState preset fork} {anchorBlock : BeaconBlock preset fork}
  {assignment : Assignment preset} {genesisTimeMs : UInt64} {anchor : Store preset fork}

/-! ## Validators up and honest throughout a window -/

/-- The validators up and honest throughout a window of real time, from `first` to `last`.

Each is known, not crashed and not corrupted in every configuration in force in the window.

The two ends are clock readings in milliseconds, taken as real times. -/
def UpHonest
    (x : Framework.RealStsMulticastMultisetLog.Exec
      (honestNode config checks sources anchorState anchorBlock assignment genesisTimeMs anchor))
    (first last : ℕ) : Set ValidatorIndex :=
  {v | Framework.RealStsMulticastMultisetLog.UpAndHonestThroughout x.toObservedRun
    (first : ℝ) (last : ℝ) v}

/-- A validator up and honest throughout a window is not corrupted at a step that the window meets.

The step is taken at the window's start or later, and entered by its end. -/
theorem UpHonest.not_adv_of_le
    {x : Framework.RealStsMulticastMultisetLog.Exec
      (honestNode config checks sources anchorState anchorBlock assignment genesisTimeMs anchor)}
    {first last k : ℕ} {v : ValidatorIndex} (mem : v ∈ UpHonest x first last)
    (started : (first : ℝ) ≤ x.stamp (k + 1)) (ended : x.stamp k ≤ last) :
    v ∉ (x.cfg k).adv :=
  (mem k started ended).2.2

/-- A validator up and honest throughout a window is not corrupted at a step entered by its end.

The window's start is at most its end; corruption is never undone. -/
theorem UpHonest.not_adv
    {x : Framework.RealStsMulticastMultisetLog.Exec
      (honestNode config checks sources anchorState anchorBlock assignment genesisTimeMs anchor)}
    {first last k : ℕ} {v : ValidatorIndex} (mem : v ∈ UpHonest x first last)
    (ordered : first ≤ last) (ended : x.stamp k ≤ last) : v ∉ (x.cfg k).adv := by
  by_cases started : (first : ℝ) ≤ x.stamp (k + 1)
  · exact UpHonest.not_adv_of_le mem started ended
  have exists_step : ∃ i, (first : ℝ) ≤ x.stamp (i + 1) := by
    obtain ⟨i, hi⟩ := x.progress first
    exact ⟨i, hi.trans (x.mono i)⟩
  classical
  obtain ⟨hi, hmin⟩ := (Nat.find_eq_iff exists_step).mp rfl
  set i := Nat.find exists_step
  have later : k < i := by
    by_contra low
    exact started (hi.trans (x.stamp_mono (Nat.succ_le_succ (Nat.le_of_not_lt low))))
  have before : x.stamp i < first := by
    obtain ⟨j, hj⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
    rw [hj]
    exact lt_of_not_ge (hmin j (by omega))
  have cast : (first : ℝ) ≤ last := by exact_mod_cast ordered
  have honest := UpHonest.not_adv_of_le mem hi (by linarith)
  exact fun bad =>
    honest (Framework.RealStsMulticastMultisetLog.Execution.adv_mono x later.le bad)

/-- A window that starts no earlier and ends no later keeps every validator up and honest. -/
theorem UpHonest.mono
    {x : Framework.RealStsMulticastMultisetLog.Exec
      (honestNode config checks sources anchorState anchorBlock assignment genesisTimeMs anchor)}
    {first last first' last' : ℕ} {v : ValidatorIndex} (mem : v ∈ UpHonest x first last)
    (start : first ≤ first') (finish : last' ≤ last) : v ∈ UpHonest x first' last' := by
  intro i low high
  have startCast : (first : ℝ) ≤ first' := by exact_mod_cast start
  have finishCast : (last' : ℝ) ≤ last := by exact_mod_cast finish
  exact mem i (startCast.trans low) (high.trans finishCast)

/-! ## Votes on the wire -/

/-- A validator signs a vote with a target, in a message on the wire by a real time.

The bound is on the real time of a step whose wire carries the message. -/
def SignsTarget
    (x : Framework.RealStsMulticastMultisetLog.Exec
      (honestNode config checks sources anchorState anchorBlock assignment genesisTimeMs anchor))
    (v : ValidatorIndex) (target : Checkpoint) (last : ℝ) : Prop :=
  ∃ k, x.stamp k ≤ last ∧ ∃ m ∈ sentOf (x.cfg k), ∃ data,
    (v, data) ∈ statements config checks anchorState anchorBlock m ∧ data.target = target

/-- The assumed honest count for a head, read in a validator's store at a step.

Each counted validator is active in the pulled-up state, up and honest from `first` to `last`.

It signs the target by the real time of that step, or lies outside the past committees.

Three times their stake covers three times the computed support plus `margin`. -/
def HonestTargetVotes
    (x : Framework.RealStsMulticastMultisetLog.Exec
      (honestNode config checks sources anchorState anchorBlock assignment genesisTimeMs anchor))
    (first last : ℕ) (margin : ℕ) (u : ValidatorIndex) (n : ℕ) (head : Root) : Prop :=
  ∀ l t, (x.cfg n).nodes u = some l → (x.cfg n).clock u = some t →
  ∀ state support target slot epochStart lastSlot participants,
    l.st.state.getPulledUpHeadState config head = .ok state →
    l.st.state.computeHonestFfgSupportForCurrentTarget config head = .ok support →
    l.st.state.getCurrentTarget config head = .ok target →
    l.st.state.getCurrentSlot config = .ok slot →
    computeStartSlotAtEpoch preset (computeEpochAtSlot preset slot) = .ok epochStart →
    subChecked slot 1 = .ok lastSlot →
    l.st.state.getCommitteesBetweenSlots head epochStart lastSlot = .ok participants →
    ∃ voters : Finset ValidatorIndex,
      (∀ v ∈ voters, v ∈ UpHonest x first last ∧
        v ∈ (getActiveValidatorIndices state (getCurrentEpoch state)).toFinset ∧
        (SignsTarget x v target (x.stamp n) ∨ v ∉ participants)) ∧
      3 * support.toNat + margin ≤ 3 * stake (fun v => balanceAt state v.toNat) voters

/-- Each up-to-date honest store whose justified checkpoint is after an epoch has an honest signer.

The stores are those read right after a tick of their own.

Their own clocks read from the first time to the last.

The signer is not corrupted at a step whose wire carries its vote.

The real time of that step is at most the real time of the store's step. -/
def JustifiedHonestlySigned
    (x : Framework.RealStsMulticastMultisetLog.Exec
      (honestNode config checks sources anchorState anchorBlock assignment genesisTimeMs anchor))
    (epoch : Epoch) (first last : ℕ) : Prop :=
  ∀ w k l t (slot : Slot), x.lbl k = .tick w → (x.cfg (k + 1)).nodes w = some l →
    (x.cfg (k + 1)).clock w = some t → first ≤ t → t ≤ last →
    UpToDate config checks sources t l.st.view l.st.state →
    l.st.state.getCurrentSlot config = .ok slot →
    epoch < l.st.state.justifiedCheckpoint.epoch →
    -- A validator not corrupted there signed a vote with that checkpoint as its target.
    --
    -- The vote is of a slot before the store's current slot, in a message on the wire by then.
    ∃ v i, v ∉ (x.cfg i).adv ∧ x.stamp i ≤ x.stamp (k + 1) ∧ ∃ m ∈ sentOf (x.cfg i), ∃ data,
      (v, data) ∈ statements config checks anchorState anchorBlock m ∧
      data.target = l.st.state.justifiedCheckpoint ∧ data.slot < slot

/-! ## Stake counted by honest stores -/

open Classical in
/-- Byzantine stake is below two thirds of the total in each state that counts later votes.

The states are those where an up-to-date honest store counts votes, its clock within the interval.

The Byzantine validators are those not up and honest throughout a window.

The window runs from `windowFirst` to `last`. -/
def ByzantineCountedStake
    (x : Framework.RealStsMulticastMultisetLog.Exec
      (honestNode config checks sources anchorState anchorBlock assignment genesisTimeMs anchor))
    (epoch : Epoch) (windowFirst first last : ℕ) : Prop :=
  ∀ w k l t (state : BeaconState preset fork) (total : Gwei),
    (x.cfg k).nodes w = some l → (x.cfg k).clock w = some t → first ≤ t → t ≤ last →
    UpToDate config checks sources t l.st.view l.st.state →
    -- The states are those where the store counts votes, of an epoch after the given one.
    CountedState l.st.state config state → epoch < getCurrentEpoch state →
    -- The total is the active balance of the state's epoch.
    getTotalActiveBalance state = .ok total →
    -- The Byzantine stake is that of the quorum voters not up and honest throughout the window.
    --
    -- The quorum voters are the unslashed validators active in the state's epoch or the one before.
    3 * stake (fun v => balanceAt state v.toNat)
        {v ∈ quorumVoters state | v ∉ UpHonest x windowFirst last} <
      2 * total.toNat

/-- Every honest checkpoint state read up to a time has active stake at most the cap.

The states are read by stores at steps where their own clocks read at most the time. -/
def CheckpointStakeCeiling
    (x : Framework.RealStsMulticastMultisetLog.Exec
      (honestNode config checks sources anchorState anchorBlock assignment genesisTimeMs anchor))
    (cap last : ℕ) : Prop :=
  ∀ w k l t, (x.cfg k).nodes w = some l → (x.cfg k).clock w = some t → t ≤ last →
    ∀ checkpoint state, l.st.state.checkpointState checkpoint = .ok state →
      ActiveStakeAtMost cap state

/-- An honest voter set of a call keeps its stake in each counting state, up to the quorum reserve.

Both stores are read at steps where their own clocks read at most the time. -/
def QuorumDriftWithin
    (x : Framework.RealStsMulticastMultisetLog.Exec
      (honestNode config checks sources anchorState anchorBlock assignment genesisTimeMs anchor))
    (horizon : Epoch) (last : ℕ) : Prop :=
  ∀ u n lu tu (head : Root) (pulled anc : BeaconState preset fork) (target : Checkpoint),
    (x.cfg n).nodes u = some lu → (x.cfg n).clock u = some tu → tu ≤ last →
    -- The call reads the pulled-up head state and the current target of an honest store.
    lu.st.state.getPulledUpHeadState config head = .ok pulled →
    lu.st.state.getCurrentTarget config head = .ok target →
    lu.st.state.blockStates[target.root]? = some anc →
    ∀ w k lw tw (root : Root) (rootState state : BeaconState preset fork),
    (x.cfg k).nodes w = some lw → (x.cfg k).clock w = some tw → tw ≤ last →
    lw.st.state.blockStates[root]? = some rootState →
    -- The counting state belongs to an honest store whose chain reads that target.
    lw.st.state.getCheckpointBlock root target.epoch = .ok target.root →
    -- It is the state of that chain's block or a later slot of it.
    --
    -- Its epoch is the target's epoch or the next.
    (state = rootState ∨ ∃ slot, processSlots config checks rootState slot = .ok state) →
    target.epoch ≤ getCurrentEpoch state →
    (getCurrentEpoch state).toNat ≤ target.epoch.toNat + 1 → getCurrentEpoch state ≤ horizon →
    ∀ (voters : Finset ValidatorIndex) (total pulledTotal : Gwei),
    (∀ v ∈ voters, v ∈ activeVoters pulled ∧ (slashedFlagAt state v.toNat).getD false = false) →
    getTotalActiveBalance state = .ok total → getTotalActiveBalance pulled = .ok pulledTotal →
    -- Then the stake of unslashed active voters of the call drifts by at most the call's reserve.
    2 * total.toNat + 3 * stake (fun v => balanceAt pulled v.toNat) voters ≤
        2 * pulledTotal.toNat + 3 * stake (fun v => balanceAt state v.toNat) voters +
          quorumReserve config pulled anc ∨
      -- The reserve reads the call's block at the target root.
      --
      -- So two honest stores may collide instead.
      HonestCollision x last

/-! ## Windows of committees read by honest stores -/

/-- From the first time to the last, each voter below the parent is in each honest head's window.

The heads are those of stores whose own clocks read within the interval at their steps. -/
def VotersInHeadWindow
    (x : Framework.RealStsMulticastMultisetLog.Exec
      (honestNode config checks sources anchorState anchorBlock assignment genesisTimeMs anchor))
    (parentRoot : Root) (first last : ℕ) : Prop :=
  ∀ w k l t, (x.cfg k).nodes w = some l → (x.cfg k).clock w = some t → first ≤ t → t ≤ last →
    ∀ parent members v attestation,
    VoteInHeadWindow config l.st.state parentRoot parent members v attestation → v ∈ members

/-- The voters activated at the target of a vote two epochs after the parent are in the window.

The windows are those of stores whose own clocks read within the interval at their steps. -/
def NewlyActiveVotersInHeadWindow
    (x : Framework.RealStsMulticastMultisetLog.Exec
      (honestNode config checks sources anchorState anchorBlock assignment genesisTimeMs anchor))
    (parentRoot : Root) (first last : ℕ) : Prop :=
  ∀ w k l t, (x.cfg k).nodes w = some l → (x.cfg k).clock w = some t → first ≤ t → t ≤ last →
    ∀ parent members v attestation (targetState : BeaconState preset fork) (voter : Validator),
    VoteInHeadWindow config l.st.state parentRoot parent members v attestation →
    (computeEpochAtSlot preset parent.slot).toNat + 2 = attestation.data.target.epoch.toNat →
    l.st.state.checkpointStates[attestation.data.target]? = some targetState →
    targetState.validators.data[v.toNat]? = some voter →
    voter.activationEpoch = attestation.data.target.epoch →
    v ∈ members

/-- A voter for the target of the current epoch is in the committees that the rule reads.

This is the premise for a head with an old block, read in stores whose clocks read at most the time.

It buys the honest target count for such a head; for any other head the fact is proved. -/
def StaleHeadVotersInWindow
    (x : Framework.RealStsMulticastMultisetLog.Exec
      (honestNode config checks sources anchorState anchorBlock assignment genesisTimeMs anchor))
    (last : ℕ) : Prop :=
  -- Limitation: runs where those committees miss a voter for the head's target are not covered.
  ∀ w k l t, (x.cfg k).nodes w = some l → (x.cfg k).clock w = some t → t ≤ last →
    ∀ (head : ForkChoiceNode) (headBlock : BeaconBlock preset fork)
      (slot first lastSlot : Slot) (participants : Std.TreeSet ValidatorIndex)
      (v : ValidatorIndex) (attestation : Attestation preset fork),
    l.st.state.getHead config = .ok head →
    l.st.state.blocks[head.root]? = some headBlock →
    l.st.state.getCurrentSlot config = .ok slot →
    computeStartSlotAtEpoch preset (computeEpochAtSlot preset slot) = .ok first →
    -- The block of such a head is before the start of the current epoch.
    headBlock.slot < first →
    -- It is also at least two epochs before the current epoch.
    (computeEpochAtSlot preset headBlock.slot).toNat + 1 <
      (computeEpochAtSlot preset slot).toNat →
    subChecked slot 1 = .ok lastSlot →
    -- The rule reads the committees of the current epoch from the state of the head.
    --
    -- That state has not processed the epochs in between.
    l.st.state.getCommitteesBetweenSlots head.root first lastSlot = .ok participants →
    l.st.state.getCurrentTarget config head.root = .ok attestation.data.target →
    l.st.state.VoteOrigin config v attestation →
    -- An assumption on the run: the committees that this state gives still hold the voter.
    v ∈ participants

/-- Each near honest head of the interval omits at most the reserve per full window epoch.

The heads are those of up-to-date stores whose own clocks read within the interval at their steps.

A receiver is near when its store epoch is at most two epochs after `parentEpoch`.

The window starts at the given slot and ends at the slot before the store's current slot. -/
def ReceiverWindowExitsNearWith
    (x : Framework.RealStsMulticastMultisetLog.Exec
      (honestNode config checks sources anchorState anchorBlock assignment genesisTimeMs anchor))
    (parentEpoch : Epoch) (source : BeaconState preset fork) (firstSlot : Slot) (first last : ℕ)
    (reserve : ℕ) : Prop :=
  ∀ w k l t (head : ForkChoiceNode) (current finish : Slot) (receiverEpoch : Epoch),
    (x.cfg k).nodes w = some l → (x.cfg k).clock w = some t → first ≤ t → t ≤ last →
    UpToDate config checks sources t l.st.view l.st.state →
    l.st.state.getHead config = .ok head →
    l.st.state.getCurrentSlot config = .ok current → subChecked current 1 = .ok finish →
    l.st.state.getCurrentStoreEpoch config = .ok receiverEpoch →
    receiverEpoch.toNat ≤ parentEpoch.toNat + 2 →
    WindowExitBoundWith l.st.state source head.root firstSlot finish reserve

/-- The receiver can relate the root to each earlier finalized checkpoint in its store at a step.

The earlier checkpoints are those of its stores at earlier steps, up to date at its own clock. -/
def ReceiverFinalityCovers
    (x : Framework.RealStsMulticastMultisetLog.Exec
      (honestNode config checks sources anchorState anchorBlock assignment genesisTimeMs anchor))
    (w : ValidatorIndex) (k : ℕ) (root : Root) (block : BeaconBlock preset fork) : Prop :=
  ∀ l, (x.cfg k).nodes w = some l → ∀ k' ≤ k, ∀ l' t', (x.cfg k').nodes w = some l' →
    (x.cfg k').clock w = some t' → UpToDate config checks sources t' l'.st.view l'.st.state →
    (∃ boundary,
      computeStartSlotAtEpoch preset l'.st.state.finalizedCheckpoint.epoch = .ok boundary ∧
      boundary ≤ block.slot ∧
      l.st.state.getCheckpointBlock root l'.st.state.finalizedCheckpoint.epoch =
        .ok l'.st.state.finalizedCheckpoint.root) ∨
    l.st.state.isAncestor ⟨l'.st.state.finalizedCheckpoint.root, .pending⟩ ⟨root, .pending⟩ =
      .ok true

end EthLib.Consensus.Models.Network.Direct
