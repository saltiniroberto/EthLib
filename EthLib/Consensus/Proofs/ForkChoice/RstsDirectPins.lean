module

public import EthLib.Consensus.Proofs.ForkChoice.RstsDirectObligations
public import EthLib.Consensus.Proofs.ForkChoice.RstsDirectCalls
public import EthLib.Consensus.Proofs.ForkChoice.RstsDirectDelivery
public import EthLib.Consensus.Proofs.ForkChoice.RstsDirectSigners
public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.ConfirmedCalls
public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.PinJustified

/-!
# Proofs: the pins, inclusions and obligations of the fast confirmation rule, on rsts runs

A counted honest validator is up and honest throughout a window that ends at the horizon.

The window starts at the first slot of the epoch whose votes are counted, or at the call.

A receiver whose real time a proof needs is read right after a tick of its own.

A store of the caller at its call is read at the step the call acts on.
-/

@[expose] public section

namespace EthLib.Consensus.Models.Network.Direct

open Base Uint64 Models Serialization.Ssz

variable {preset : Preset} {fork : Fork}

variable {config : Config} {checks : SignatureChecks} {sources : BlockSources preset fork}
  {anchorState : BeaconState preset fork} {anchorBlock : BeaconBlock preset fork}
  {assignment : Assignment preset} {genesisTimeMs : UInt64} {anchor : Store preset fork}

/-! ## The pin of the justified checkpoints of a call's epoch -/

/-- An honest set of a call's voters pins the justified checkpoints of the call's epoch.

The set is up and honest from the first slot of the call's epoch to the horizon.

An honest set pins each justified checkpoint if 3 times its stake exceeds the total plus a reserve.

One of its members signed that checkpoint. -/
def JustifiedPinned
    (x : Framework.RealStsMulticastMultisetLog.Exec
      (honestNode config checks sources anchorState anchorBlock assignment genesisTimeMs anchor))
    (anchorEpoch : Epoch) (margin first last : ℕ) : Prop :=
  ∀ u n lu tu (head : Root) state total epoch (voters : Finset ValidatorIndex),
    (x.cfg n).nodes u = some lu → (x.cfg n).clock u = some tu → tu ≤ last →
    -- The call reads its fork-choice head.
    (∃ node, lu.st.state.getHead config = .ok node ∧ node.root = head) →
    lu.st.state.getPulledUpHeadState config head = .ok state →
    getTotalActiveBalance state = .ok total →
    lu.st.state.getCurrentStoreEpoch config = .ok epoch →
    -- The pin reserve reads the pulled-up head state and the state of the call's target block.
    --
    -- It also reads the state of that block's finalized checkpoint.
    --
    -- Before then, it reads the anchor state instead.
    ∀ (target : Checkpoint) (anc fin : BeaconState preset fork),
    lu.st.state.getCurrentTarget config head = .ok target →
    lu.st.state.blockStates[target.root]? = some anc →
    (getCurrentEpoch anchorState < anc.finalizedCheckpoint.epoch →
      lu.st.state.blockStates[anc.finalizedCheckpoint.root]? = some fin) →
    (anc.finalizedCheckpoint.epoch ≤ getCurrentEpoch anchorState → fin = anchorState) →
    -- The set is up and honest from the first slot of the call's epoch on, and active.
    --
    -- It is active in the pulled-up head state.
    ∀ epochStart begin, computeStartSlotAtEpoch preset epoch = .ok epochStart →
    computeTimeAtSlotMs config genesisTimeMs epochStart = .ok begin → begin.toNat ≤ last →
    (∀ v ∈ voters, v ∈ UpHonest x begin.toNat last ∧ v ∈ activeVoters state) →
    -- In the pulled-up head state, `total + (margin + pinReserve) < 3 * stake` holds for the set.
    --
    -- So its stake exceeds a third of the sum of the total, the margin and the call's pin reserve.
    total.toNat + (margin + pinReserve config state anc fin) <
      3 * stake (fun v => balanceAt state v.toNat) voters →
    -- Take an up-to-date honest store in the interval, read right after a tick of its own.
    --
    -- Its justified checkpoint is of the call's epoch.
    ∀ w k lw tw (slot : Slot), x.lbl k = .tick w → (x.cfg (k + 1)).nodes w = some lw →
      (x.cfg (k + 1)).clock w = some tw → first ≤ tw → tw ≤ last →
      UpToDate config checks sources tw lw.st.view lw.st.state →
      lw.st.state.getCurrentSlot config = .ok slot →
      lw.st.state.justifiedCheckpoint.epoch = epoch → anchorEpoch < epoch →
      -- If that epoch is after the anchor's, a member of the set signed the checkpoint.
      --
      -- It signed before the store's slot, in a message on the wire right after the tick.
      (∃ v ∈ voters, ∃ i, x.stamp i ≤ x.stamp (k + 1) ∧ ∃ m ∈ sentOf (x.cfg i),
        ∃ data, (v, data) ∈ statements config checks anchorState anchorBlock m ∧
          data.target = lw.st.state.justifiedCheckpoint ∧ data.slot < slot) ∨
        -- The reserve reads the call's blocks, so two honest stores may collide instead.
        HonestCollision x last

/-- An earlier call checked the target of a block's epoch.

The caller's stores are read at the calls, where it is known, and their times on its own clock.

The earlier call's count is up and honest from `ΔW` before `since`, at most the epoch's start. -/
def TargetChecked
    (x : Framework.RealStsMulticastMultisetLog.Exec
      (honestNode config checks sources anchorState anchorBlock assignment genesisTimeMs anchor))
    (GST ΔW since : ℕ) (margin : ℕ) (anchorRoot : Root) (u : ValidatorIndex) (n : ℕ)
    (epoch : Epoch) (root : Root) (coveredUntil last : ℕ) : Prop :=
  ∀ ln, (x.cfg n).nodes u = some ln →
  ∃ k ≤ n, ∃ origin tk, (x.cfg k).clock u = some tk ∧
    ln.st.state.getBlockEpoch root = .ok epoch ∧
    ln.st.state.getBlockEpoch origin = .ok epoch ∧
    -- The block descends from an origin of its epoch.
    ln.st.state.isAncestor ⟨root, .pending⟩ ⟨origin, .pending⟩ = .ok true ∧
    -- The origin is the anchor root, or an earlier call's head descends from it.
    (origin = anchorRoot ∨ ∃ head lk, (x.cfg k).nodes u = some lk ∧
      -- That call was up to date at a slot start of the epoch, with the reserved count.
      UpToDate config checks sources tk lk.st.view lk.st.state ∧
      lk.st.state.getCurrentStoreEpoch config = .ok epoch ∧
      lk.st.state.getHead config = .ok head ∧
      -- It accepted the current-target test.
      lk.st.state.willCurrentTargetBeJustified config head.root = .ok true ∧
      lk.st.state.isAncestor ⟨head.root, .pending⟩ ⟨origin, .pending⟩ = .ok true ∧
      (∀ epochStart begin, computeStartSlotAtEpoch preset epoch = .ok epochStart →
        computeTimeAtSlotMs config genesisTimeMs epochStart = .ok begin →
        GST + ΔW ≤ since ∧ since ≤ begin.toNat ∧
          ReservedTargetVotes x since (since - ΔW) last margin u k head.root) ∧
      ∃ slot begin, lk.st.state.getCurrentSlot config = .ok slot ∧
        computeTimeAtSlotMs config genesisTimeMs slot = .ok begin ∧ tk = begin.toNat) ∧
    -- Honest heads descend from the origin from that call up to the covered time.
    HonestHeadsCover x GST ΔW origin since tk coveredUntil

/-- The checkpoint inputs of one call of the rule that confirmed `root` from `start`.

The rule does not check the reserved count, the first-slot condition or the epoch bounds.

They are run assumptions, with counts up and honest from `ΔW` before `since` to `last`.

The caller's store is read at the call, where it is known. -/
def CallCheckpointInputs
    (x : Framework.RealStsMulticastMultisetLog.Exec
      (honestNode config checks sources anchorState anchorBlock assignment genesisTimeMs anchor))
    (GST ΔW since : ℕ) (margin : ℕ) (anchorRoot : Root) (u : ValidatorIndex) (n : ℕ)
    (fcr : FastConfirmationStore) (head : ForkChoiceNode) (start root : Root) (last : ℕ) :
    Prop :=
  ∀ l t, (x.cfg n).nodes u = some l → (x.cfg n).clock u = some t →
  -- The call accepted its checks.
  l.st.state.FastConfirmationChecked config fcr head.root start root ∧
  -- The root is on the head's chain.
  l.st.state.isAncestor ⟨head.root, .pending⟩ ⟨root, .pending⟩ = .ok true ∧
  -- Off the epoch's first slot, the call's count is reserved.
  (∀ slot epochStart begin, l.st.state.getCurrentSlot config = .ok slot →
    isStartSlotAtEpoch preset slot = .ok false →
    computeStartSlotAtEpoch preset (computeEpochAtSlot preset slot) = .ok epochStart →
    computeTimeAtSlotMs config genesisTimeMs epochStart = .ok begin →
      GST + ΔW ≤ since ∧ since ≤ begin.toNat ∧
        ReservedTargetVotes x since (since - ΔW) last margin u n head.root) ∧
  -- The start's epoch, if it is the call's, was checked by an earlier call.
  (∀ epoch, l.st.state.getCurrentStoreEpoch config = .ok epoch →
    l.st.state.getBlockEpoch start = .ok epoch →
    TargetChecked x GST ΔW since margin anchorRoot u n epoch start (t + 1) last) ∧
  -- At the epoch's first slot, the root is of an earlier epoch.
  (∀ slot epoch rootEpoch, l.st.state.getCurrentSlot config = .ok slot →
    isStartSlotAtEpoch preset slot = .ok true →
    l.st.state.getCurrentStoreEpoch config = .ok epoch →
    l.st.state.getBlockEpoch root = .ok rootEpoch → rootEpoch ≠ epoch) ∧
  -- The call's epoch is at least two and after the anchor's epoch.
  (∀ epoch, l.st.state.getCurrentStoreEpoch config = .ok epoch →
    GENESIS_EPOCH + 1 < epoch ∧ getCurrentEpoch anchorState < epoch)

/-- The a priori guard holds at the finalized state for the head selected by each honest store.

The guard uses the epoch of the pulled-up head state.

It is asked only within the withdrawal delay from the finalized state, where the proof reads it.

The stores are those at steps where their own clocks read at most the time. -/
def PinGuarded
    (x : Framework.RealStsMulticastMultisetLog.Exec
      (honestNode config checks sources anchorState anchorBlock assignment genesisTimeMs anchor))
    (last : ℕ) : Prop :=
  ∀ u n l t (node : ForkChoiceNode) (pulled anc fin : BeaconState preset fork)
    (target : Checkpoint),
    (x.cfg n).nodes u = some l → (x.cfg n).clock u = some t → t ≤ last →
    l.st.state.getHead config = .ok node →
    l.st.state.getPulledUpHeadState config node.root = .ok pulled →
    l.st.state.getCurrentTarget config node.root = .ok target →
    l.st.state.blockStates[target.root]? = some anc →
    (getCurrentEpoch anchorState < anc.finalizedCheckpoint.epoch →
      l.st.state.blockStates[anc.finalizedCheckpoint.root]? = some fin) →
    (anc.finalizedCheckpoint.epoch ≤ getCurrentEpoch anchorState → fin = anchorState) →
    (getCurrentEpoch pulled).toNat + 2 - (getCurrentEpoch fin).toNat ≤
      config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat →
    DirectSafety.Apriori.aprioriGuardAt config ⟨fork, fin⟩ (getCurrentEpoch pulled).toNat

/-! ## The caller's rollovers and the inclusion of a target -/

/-- Right after each tick of the caller at the given reading, an up-to-date store reads a head. -/
def CallerHeadAt
    (x : Framework.RealStsMulticastMultisetLog.Exec
      (honestNode config checks sources anchorState anchorBlock assignment genesisTimeMs anchor))
    (u : ValidatorIndex) (begin : ℕ) : Prop :=
  ∀ k l, x.lbl k = .tick u → (x.cfg (k + 1)).nodes u = some l →
    (x.cfg (k + 1)).clock u = some begin →
    UpToDate config checks sources begin l.st.view l.st.state →
    ∃ hd : ForkChoiceNode, l.st.state.getHead config = .ok hd

/-- The rollover read for the current target of a call's head, at every rollover up to `last`.

The confirmed root's viability step reads it, so that it can name the target's honest voters.

The caller's store is read at the call, where it is known. -/
def CallRolloverRead
    (x : Framework.RealStsMulticastMultisetLog.Exec
      (honestNode config checks sources anchorState anchorBlock assignment genesisTimeMs anchor))
    (u : ValidatorIndex) (n : ℕ) (head : Root) (last : ℕ) : Prop :=
  ∀ l, (x.cfg n).nodes u = some l →
  ∀ (target : Checkpoint) (nextEpoch : Epoch) (first : Slot) (begin : UInt64),
    l.st.state.getCurrentTarget config head = .ok target →
    addChecked target.epoch 1 = .ok nextEpoch →
    computeStartSlotAtEpoch preset nextEpoch = .ok first →
    computeTimeAtSlotMs config genesisTimeMs first = .ok begin →
    begin.toNat ≤ last →
    CallerHeadAt x u begin.toNat

/-- A target with an honest quorum at a call is included by the start of the epoch after next.

This is the adapter of Assumption 3 of arXiv 2405.00549v4 §4.2 to counted votes.

It is a premise on the network, and it differs from that assumption in four ways.

Each difference is noted above the line that states it. -/
def TargetIncluded
    (x : Framework.RealStsMulticastMultisetLog.Exec
      (honestNode config checks sources anchorState anchorBlock assignment genesisTimeMs anchor))
    (GST ΔW since : ℕ) (limit : ℕ) : Prop :=
  ∀ u q n lq ln tq tn, q ≤ n → (x.cfg q).nodes u = some lq → (x.cfg q).clock u = some tq →
    (x.cfg n).nodes u = some ln → (x.cfg n).clock u = some tn → tn ≤ limit →
    ∀ (head : ForkChoiceNode) state total target, ∀ voters : Finset ValidatorIndex,
    lq.st.state.getHead config = .ok head →
    lq.st.state.getPulledUpHeadState config head.root = .ok state →
    lq.st.state.getCurrentTarget config head.root = .ok target →
    getTotalActiveBalance state = .ok total →
    lq.st.state.getCurrentStoreEpoch config = .ok target.epoch →
    ln.st.state.getCurrentStoreEpoch config = .ok target.epoch →
    -- First difference: the quorum is honest voters with two thirds of the active balance.
    --
    -- That balance is the one of the pulled-up head state.
    2 * total.toNat ≤ 3 * stake (fun v => balanceAt state v.toNat) voters →
    ∀ next first begin, addChecked target.epoch 1 = .ok next →
    computeStartSlotAtEpoch preset next = .ok first →
    computeTimeAtSlotMs config genesisTimeMs first = .ok begin →
    -- Second difference: each of them sent a vote for the target, with any source.
    --
    -- Each is up and honest from the first slot of the target's epoch to the horizon.
    ∀ targetFirst targetBegin, computeStartSlotAtEpoch preset target.epoch = .ok targetFirst →
    computeTimeAtSlotMs config genesisTimeMs targetFirst = .ok targetBegin →
    (∀ v ∈ voters, v ∈ UpHonest x targetBegin.toNat limit ∧
      SignsTarget x v target ((begin.toNat - 1 : ℕ) : ℝ)) →
    ∀ w k lw tw current, (x.cfg k).nodes w = some lw → (x.cfg k).clock w = some tw →
      tw ≤ limit → tn ≤ tw →
      UpToDate config checks sources tw lw.st.view lw.st.state →
      lw.st.state.getCurrentStoreEpoch config = .ok current →
      target.epoch.toNat + 2 ≤ current.toNat →
      ∀ root rootEpoch, lw.st.state.getBlockEpoch root = .ok rootEpoch →
      rootEpoch ≤ target.epoch →
      lw.st.state.getCheckpointBlock root target.epoch = .ok target.root →
      -- Third difference: the target stays canonical from the confirming call to the receiver.
      --
      -- It stays canonical only over that span, not through epoch E + 1.
      HonestHeadsCover x GST ΔW root since tn tw →
      -- Fourth difference: the conclusion is a held seed above the block, of epoch E or E + 1.
      --
      -- The seed reads the target.
      (∃ (seed : Root) (seedBlock : BeaconBlock preset fork) (seedState : BeaconState preset fork),
        lw.st.state.blocks[seed]? = some seedBlock ∧
        lw.st.state.blockStates[seed]? = some seedState ∧
        lw.st.state.isAncestor ⟨seed, .pending⟩ ⟨root, .pending⟩ = .ok true ∧
        target.epoch ≤ computeEpochAtSlot preset seedBlock.slot ∧
        (computeEpochAtSlot preset seedBlock.slot).toNat < target.epoch.toNat + 2 ∧
        getBlockRoot seedState target.epoch = .ok target.root ∧
        -- The seed has a realized justification at E or later, or holds the voters' target votes.
        --
        -- So the votes for the target of E count by the end of E + 1.
        --
        -- Receivers of E + 2 see them.
        (target.epoch ≤ seedState.currentJustifiedCheckpoint.epoch ∨
          (∃ altair : .altair ≤ fork, ∀ v ∈ voters,
            TargetFlagAt (recentParticipation seedState altair
              (decide (computeEpochAtSlot preset seedBlock.slot = target.epoch))) v.toNat) ∨
          ∃ before : fork < .altair, ∀ v ∈ voters,
            ∃ pending ∈ recentPending seedState before
                (decide (computeEpochAtSlot preset seedBlock.slot = target.epoch)),
              pending.data.target = target ∧
              ∃ indices, getPendingAttestingIndices seedState pending = .ok indices ∧
                v ∈ indices)) ∨
        -- The seed reads the call's block at the target root.
        --
        -- So two honest stores may collide instead.
        HonestCollision x limit

/-! ## Receivers that hold a root or read a head

A receiver is read right after a tick of its own, where it meets the receiver condition.

It is up at the slot starts where a vote or a block it needs is owed to it.
-/

/-- A validator is up at each slot start after a slot of its store's justified epoch, up to `t`.

At each such slot start, its clock reads it at a step where it is known and not crashed. -/
def UpAfterJustifiedSlots
    (x : Framework.RealStsMulticastMultisetLog.Exec
      (honestNode config checks sources anchorState anchorBlock assignment genesisTimeMs anchor))
    (w : ValidatorIndex) (store : Store preset fork) (t : ℕ) : Prop :=
  ∀ slot next (start : UInt64), computeEpochAtSlot preset slot = store.justifiedCheckpoint.epoch →
    addChecked slot 1 = .ok next → computeTimeAtSlotMs config genesisTimeMs next = .ok start →
    start.toNat ≤ t →
    ∃ i, (x.cfg i).clock w = some start.toNat ∧ (x.cfg i).nodes w ≠ none ∧ w ∉ (x.cfg i).crashed

/-- Every restart of a validator is long enough before each of its ticks at slot starts.

The slot starts are those after a slot of its store's justified epoch, up to `t`.

The tick is one where its clock reads the slot start right after it. -/
def RestartsAfterJustifiedSlots
    (x : Framework.RealStsMulticastMultisetLog.Exec
      (honestNode config checks sources anchorState anchorBlock assignment genesisTimeMs anchor))
    (GST ΔW : ℕ) (w : ValidatorIndex) (store : Store preset fork) (t : ℕ) : Prop :=
  ∀ slot next (start : UInt64), computeEpochAtSlot preset slot = store.justifiedCheckpoint.epoch →
    addChecked slot 1 = .ok next → computeTimeAtSlotMs config genesisTimeMs next = .ok start →
    start.toNat ≤ t → ∀ j, x.lbl j = .tick w → (x.cfg (j + 1)).clock w = some start.toNat →
    RestartsBefore x GST ΔW j w

/-- Every up-to-date honest store in the interval has a head.

Each store is read right after its own tick, where it meets the receiver condition since `since`.

It is up at the slot starts after the slots of its justified epoch, up to its reading.

It is restarted long enough before its ticks at those slot starts. -/
def HonestHeadsExist
    (x : Framework.RealStsMulticastMultisetLog.Exec
      (honestNode config checks sources anchorState anchorBlock assignment genesisTimeMs anchor))
    (GST ΔW since first last : ℕ) : Prop :=
  ∀ w k l t, x.lbl k = .tick w →
    (x.cfg (k + 1)).nodes w = some l → (x.cfg (k + 1)).clock w = some t →
    ReceiverCondition x GST ΔW w since k t → UpAfterJustifiedSlots x w l.st.state t →
    RestartsAfterJustifiedSlots x GST ΔW w l.st.state t → first ≤ t → t ≤ last →
    UpToDate config checks sources t l.st.view l.st.state →
    ∃ hd, l.st.state.getHead config = .ok hd

/-- Every up-to-date honest store in the interval holds the root.

Each store is read right after its own tick, where it meets the receiver condition since `since`. -/
def HonestHoldsFrom
    (x : Framework.RealStsMulticastMultisetLog.Exec
      (honestNode config checks sources anchorState anchorBlock assignment genesisTimeMs anchor))
    (GST ΔW : ℕ) (root : Root) (since first last : ℕ) : Prop :=
  ∀ w k l t, x.lbl k = .tick w →
    (x.cfg (k + 1)).nodes w = some l → (x.cfg (k + 1)).clock w = some t →
    ReceiverCondition x GST ΔW w since k t → first ≤ t → t ≤ last →
    UpToDate config checks sources t l.st.view l.st.state →
    ∃ block : BeaconBlock preset fork, l.st.state.blocks[root]? = some block

/-! ## The obligations of the calls of one validator -/

open Classical in
/-- Honest stores more than two epochs past the parent's epoch have the late majority.

The majority reads the stakes of the store's justified state and its boost.

Its honest duties are of validators up and honest from `ΔW` before `lo` to the last time.

They are up at each slot start after `since` and at their deadlines. -/
def LateDutyMajority
    (x : Framework.RealStsMulticastMultisetLog.Exec
      (honestNode config checks sources anchorState anchorBlock assignment genesisTimeMs anchor))
    (ΔW : ℕ) (parentEpoch : Epoch) (lo since first last : ℕ) : Prop :=
  ∀ w k l t (epoch : Epoch) (state : BeaconState preset fork),
    (x.cfg k).nodes w = some l → (x.cfg k).clock w = some t → first ≤ t → t ≤ last →
    UpToDate config checks sources t l.st.view l.st.state →
    l.st.state.getCurrentStoreEpoch config = .ok epoch →
    parentEpoch.toNat + 2 < epoch.toNat →
    l.st.state.checkpointState l.st.state.justifiedCheckpoint = .ok state →
    ∃ (dutyEpoch : Epoch) (begin next : Slot) (beginTime endTime : UInt64),
      computeStartSlotAtEpoch preset dutyEpoch = .ok begin ∧
      addChecked begin preset.SLOTS_PER_EPOCH = .ok next ∧
      computeTimeAtSlotMs config genesisTimeMs begin = .ok beginTime ∧
      computeTimeAtSlotMs config genesisTimeMs next = .ok endTime ∧
      first ≤ beginTime.toNat ∧ endTime.toNat ≤ t ∧
      Models.stake (fun v => balanceAt state v.toNat)
          ((unslashedActiveBalances state).map (·.1)).toFinset +
          l.st.state.boostScore config <
        2 * Models.stake (fun v => balanceAt state v.toNat)
          {v ∈ ((unslashedActiveBalances state).map (·.1)).toFinset |
            v ∈ UpHonest x (lo - ΔW) last ∧ UpAtSlotStarts x v since t ∧
            ∃ slot committeeIndex, begin ≤ slot ∧ slot < next ∧
              assignment.committee v slot = some committeeIndex ∧
              ∀ deadline, IsAttestationDeadline fork config genesisTimeMs slot deadline →
                ∃ i, (x.cfg i).clock v = some deadline ∧ (x.cfg i).nodes v ≠ none ∧
                  v ∉ (x.cfg i).crashed}

open Classical in
/-- The inputs of the coverage step for one walked member of one call.

The caller's store is read at the call, where it is known, and its time on its own clock.

The reserves count validators up and honest from `ΔW` before `lo` to the horizon.

Here `lo` is the earliest of the window's start, the caller's epoch start and `since`. -/
def MemberObligations
    (x : Framework.RealStsMulticastMultisetLog.Exec
      (honestNode config checks sources anchorState anchorBlock assignment genesisTimeMs anchor))
    (ΔW since : ℕ) (u : ValidatorIndex) (n : ℕ) (head : Root) (checkpoint : Checkpoint)
    (source : BeaconState preset fork) (slot : Slot) (member : Root) (limit : ℕ) : Prop :=
  ∀ l tu, (x.cfg n).nodes u = some l → (x.cfg n).clock u = some tu →
  -- They read the member's block, its parent, the proposer score and the windows of the parent.
  ∀ (block parent : BeaconBlock preset fork) (first last beforeBlock : Slot)
    (boost maximum support discount adversary : Gwei)
    (parentParticipants : Std.TreeSet ValidatorIndex),
    l.st.state.block member = .ok block →
    l.st.state.block block.parentRoot = .ok parent →
    computeProposerScore config source = .ok boost →
    addChecked parent.slot 1 = .ok first → subChecked slot 1 = .ok last →
    subChecked block.slot 1 = .ok beforeBlock →
    l.st.state.computeCommitteeWeightBetweenSlots head source first last = .ok maximum →
    l.st.state.getCommitteesBetweenSlots head first beforeBlock = .ok parentParticipants →
    l.st.state.scoreFromTally (l.st.state.tallyVotes source) ⟨member, .pending⟩ = .ok support →
    l.st.state.computeEmptySlotSupportDiscount config head source member = .ok discount →
    l.st.state.getAdversarialWeight config head source member = .ok adversary →
    -- The member's margin then exceeds the committee weight, the boost and the adversary's weight.
    --
    -- With a positive `shift`, the margin asks more than the rule's one-confirmation test.
    ∃ shift, maximum.toNat + boost.toNat + 2 * adversary.toNat + shift <
        discount.toNat + 2 * support.toNat ∧
      -- The excess `shift` pays for the drift of each later window from the source's balances.
      --
      -- An assumption on the runs from the source: the excess covers their drift over four epochs.
      --
      -- Its honest validators are up and honest from the start of the window to the horizon.
      (∀ firstTime epochStart epochStartTime,
        computeTimeAtSlotMs config genesisTimeMs first = .ok firstTime →
        computeStartSlotAtEpoch preset (computeEpochAtSlot preset slot) = .ok epochStart →
        computeTimeAtSlotMs config genesisTimeMs epochStart = .ok epochStartTime →
        RunDriftReserve (config := config) (checks := checks)
          (J := {v | v ∈ UpHonest x (min (min firstTime.toNat epochStartTime.toNat) since - ΔW)
            limit ∧ UpAtSlotStarts x v since limit}) source shift) ∧
      -- An assumption on the run: the other early justified checkpoints read the source.
      --
      -- It buys the read of the source checkpoint that the drift bound asks for.
      (∀ target, l.st.state.getCurrentTarget config head = .ok target →
        EarlyJustifiedReadsSource x block.parentRoot parent u n limit checkpoint target) ∧
      -- Each later window keeps the near exit reserve of the source.
      --
      -- The reserve of each later window is an assumption on the run too.
      (∀ w m lw tw (referenceSlot finish : Slot), (x.cfg m).nodes w = some lw →
        (x.cfg m).clock w = some tw → limit ≤ tw →
        UpToDate config checks sources tw lw.st.view lw.st.state →
        lw.st.state.getCurrentSlot config = .ok referenceSlot →
        subChecked referenceSlot 1 = .ok finish →
        ∀ firstTime epochStart epochStartTime,
        computeTimeAtSlotMs config genesisTimeMs first = .ok firstTime →
        computeStartSlotAtEpoch preset (computeEpochAtSlot preset slot) = .ok epochStart →
        computeTimeAtSlotMs config genesisTimeMs epochStart = .ok epochStartTime →
        SourceWindowReserveWith
          (J := {v | v ∈ UpHonest x (min (min firstTime.toNat epochStartTime.toNat) since - ΔW)
            limit ∧ UpAtSlotStarts x v since limit})
          (config := config) l.st.state head source first finish (exitReserveNear source)) ∧
      -- The late duty majority of the parent's epoch holds from the call to the horizon.
      --
      -- An assumption on the run: the late duty majority and the newly active voters of the window.
      --
      -- The majority buys the receivers more than two epochs after the parent's epoch.
      (∀ firstTime epochStart epochStartTime,
        computeTimeAtSlotMs config genesisTimeMs first = .ok firstTime →
        computeStartSlotAtEpoch preset (computeEpochAtSlot preset slot) = .ok epochStart →
        computeTimeAtSlotMs config genesisTimeMs epochStart = .ok epochStartTime →
        LateDutyMajority x ΔW (computeEpochAtSlot preset parent.slot)
          (min (min firstTime.toNat epochStartTime.toNat) since) since tu limit) ∧
      -- The newly active voters of the parent's window also hold from the call to the horizon.
      NewlyActiveVotersInHeadWindow x block.parentRoot tu limit

/-- The inputs of one confirming call that the call step assumes.

They apply only when the call walks from its head to the start it selected, through the stored root.

An assumption on the run: the count bounds, the realized guards and each member's obligations.

The counts are of validators up and honest from `ΔW` before `since` to `limit`. -/
def CallObligations
    (x : Framework.RealStsMulticastMultisetLog.Exec
      (honestNode config checks sources anchorState anchorBlock assignment genesisTimeMs anchor))
    (ΔW since : ℕ) (margin limit : ℕ) (u : ValidatorIndex)
    (optimistic : ℕ → OptimisticStore preset fork) (n : ℕ)
    (fcr after : FastConfirmationStore) : Prop :=
  ∀ l, (x.cfg n).nodes u = some l →
  ∀ (head : ForkChoiceNode) (slot : Slot) (start : Root) (source : BeaconState preset fork)
    (chain later : List Root),
    l.st.state.getHead config = .ok head →
    l.st.state.getCurrentSlot config = .ok slot →
    l.st.state.SelectsStart config (optimistic n) after fcr.confirmedRoot head.root slot start →
    l.st.state.checkpointState after.currentEpochObservedJustifiedCheckpoint = .ok source →
    l.st.state.getAncestorRoots head.root start = .ok (chain ++ after.confirmedRoot :: later) →
    -- They are the count bounds, which carry the call's pin reserve on top of the margin.
    (∀ slot (pulled anc fin : BeaconState preset fork) (target : Checkpoint) epochStart begin,
      l.st.state.getCurrentSlot config = .ok slot →
      isStartSlotAtEpoch preset slot = .ok false →
      computeStartSlotAtEpoch preset (computeEpochAtSlot preset slot) = .ok epochStart →
      computeTimeAtSlotMs config genesisTimeMs epochStart = .ok begin →
      l.st.state.getPulledUpHeadState config head.root = .ok pulled →
      l.st.state.getCurrentTarget config head.root = .ok target →
      l.st.state.blockStates[target.root]? = some anc →
      (getCurrentEpoch anchorState < anc.finalizedCheckpoint.epoch →
        l.st.state.blockStates[anc.finalizedCheckpoint.root]? = some fin) →
      (anc.finalizedCheckpoint.epoch ≤ getCurrentEpoch anchorState → fin = anchorState) →
      TargetCountBounds x since (since - ΔW) limit (margin + pinReserve config pulled anc fin) u n
        head.root) ∧
    -- They include the realized justification guards of the accepted roots.
    AcceptedRealizedRecent l.st.state (chain ++ [after.confirmedRoot]) ∧
    AcceptedRealizedHead l.st.state config head.root (chain ++ [after.confirmedRoot]) ∧
    -- They include each member's inputs.
    ∀ member ∈ chain ++ [after.confirmedRoot],
      MemberObligations x ΔW since u n head.root after.currentEpochObservedJustifiedCheckpoint
        source slot member limit

/-- The call invariant of the root that a call of one validator stores.

The caller's store is read at the call, where it is known. -/
def CallInvariant
    (x : Framework.RealStsMulticastMultisetLog.Exec
      (honestNode config checks sources anchorState anchorBlock assignment genesisTimeMs anchor))
    (GST ΔW since : ℕ) (margin limit : ℕ) (anchorRoot : Root) (u : ValidatorIndex) (n : ℕ)
    (root : Root) : Prop :=
  ∀ l, (x.cfg n).nodes u = some l →
  -- The up-to-date honest heads descend from the root from the next slot to the horizon.
  (∀ slot next following, l.st.state.getCurrentSlot config = .ok slot →
    addChecked slot 1 = .ok next →
    computeTimeAtSlotMs config genesisTimeMs next = .ok following →
    HonestHeadsCover x GST ΔW root since following.toNat (limit + 1)) ∧
  -- If the root is of the current epoch or the one before, an ancestor of it is too.
  --
  -- That ancestor covers the honest heads from the start of the current epoch.
  (∀ epoch rootEpoch, l.st.state.getCurrentStoreEpoch config = .ok epoch →
    l.st.state.getBlockEpoch root = .ok rootEpoch →
    epoch.toNat ≤ rootEpoch.toNat + 1 →
    ∃ (historical : Root) (historicalEpoch : Epoch) (epochStart : Slot) (epochStartTime : UInt64),
      l.st.state.isAncestor ⟨root, .pending⟩ ⟨historical, .pending⟩ = .ok true ∧
      l.st.state.getBlockEpoch historical = .ok historicalEpoch ∧
      epoch.toNat ≤ historicalEpoch.toNat + 1 ∧
      computeStartSlotAtEpoch preset epoch = .ok epochStart ∧
      computeTimeAtSlotMs config genesisTimeMs epochStart = .ok epochStartTime ∧
      HonestHeadsCover x GST ΔW historical since epochStartTime.toNat (limit + 1)) ∧
  -- A root of the current epoch passes the target checks of the call, covered to the horizon.
  (∀ epoch, l.st.state.getCurrentStoreEpoch config = .ok epoch →
    l.st.state.getBlockEpoch root = .ok epoch →
    TargetChecked x GST ΔW since margin anchorRoot u n epoch root (limit + 1) limit)

/-- The evidence alternatives of the call step, in its order. -/
def Bad {g : ForkedBeaconState preset}
    (x : Framework.RealStsMulticastMultisetLog.Exec
      (honestNode config checks sources anchorState anchorBlock assignment genesisTimeMs anchor))
    (pre : Run config checks g ⟨fork, anchorState⟩) (limit : ℕ) : Prop :=
  HonestCollision x limit ∨ HistoricalDirectSafetyEvidence x pre limit ∨
    CrossStoreDirectSafetyEvidence x pre limit ∨ CrossStoreJustifiedEvidence x pre limit ∨
    HeldStateFinalityEvidence x pre limit

/-- The premises of the call step that do not depend on the call.

They extend the premises of the run of calls, with the delivery of the network and one clock.

The caller's store is up to date at each call, at its own clock there. -/
structure StepCtx {g : ForkedBeaconState preset}
    (x : Framework.RealStsMulticastMultisetLog.Exec
      (honestNode config checks sources anchorState anchorBlock assignment genesisTimeMs anchor))
    (pre : Run config checks g ⟨fork, anchorState⟩)
    (Δ ΔW ΔR : ℕ) (limit : ℕ) (since : ℕ) (horizon anchorEpoch : Epoch)
    (u : ValidatorIndex) (events : List ℕ) (firstSlot : Slot) : Prop
    extends CallsCtx x u events firstSlot limit where
  bls : checks = .bls
  anchorGenesis : secondsToMilliseconds anchorState.genesisTime = genesisTimeMs
  pos : 0 < Δ
  delivery : Delivery x 0 Δ ΔW
  hclock : Framework.RealStsMulticastMultisetLog.ClockAtTime x.toObservedRun
  hacts : Framework.RealStsMulticastMultisetLog.ActsWithinSkew 0 x.toObservedRun
  relays : RelaysWithin IsBlockOrEnvelope ΔR x
  minLookahead : 1 ≤ preset.MIN_SEED_LOOKAHEAD.toNat
  exitWindow : preset.SeedLookaheadAtLeastThree
  ring : preset.MIN_SEED_LOOKAHEAD.toNat + 3 < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat
  room : .glamsterdam ≤ fork → AnchorRegistryRoom preset anchorState horizon
  weights : .glamsterdam ≤ fork → config.HeadWeightsFit preset (2 * 10 ^ 17)
  supply : .glamsterdam ≤ fork → CheckpointHeadWeightCeiling x (2 * 10 ^ 17) limit
  admitted : BlocksAdmitted x 0 (ΔR + Δ) limit
  half : 2 * config.CONFIRMATION_BYZANTINE_THRESHOLD.toNat ≤ 100
  maxAligned : MaxEffectiveBalancesAligned preset
  incrementPositive : 0 < preset.EFFECTIVE_BALANCE_INCREMENT.toNat
  votes : ValidatedDutyVotes x limit
  fits : DelayFits fork config genesisTimeMs (ΔR + Δ)
  prompt : Prompt x limit
  windows : AssignmentWindowAgreement x limit
  fit : config.CommitteeWindowsFit preset
  anchorEpochOk : anchor.justifiedCheckpoint.epoch = anchorEpoch
  increment : preset.EFFECTIVE_BALANCE_INCREMENT.toNat % 100 = 0
  bounded : HonestStoreEpochsBounded x horizon limit
  unslashed : HonestCountedStatesUnslashed x limit
  ceiling : CheckpointStakeCeiling x (2 * 10 ^ 17) limit
  scoreFits : config.ProposerScoreFits preset (2 * 10 ^ 17)
  parameters : DirectSafety.Parameters preset
  genesis : Genesis config checks g
  heldEarly : HeldStatesBeforeUpgrade x limit
  enough : HeldRunStakeFloor x pre horizon limit
  terminal : HeldTerminalStakeFloor x horizon limit
  pinned : JustifiedPinned x anchorEpoch 0 0 limit
  signedAll : ∃ (anchorTime : UInt64) (signLo : ℕ),
    computeTimeAtSlotMs config genesisTimeMs anchorBlock.slot = .ok anchorTime ∧
    signLo ≤ anchorTime.toNat ∧ signLo ≤ since ∧ ΔW ≤ signLo ∧
    JustifiedHonestlySigned x anchorEpoch (signLo - ΔW) since 0 limit
  included : TargetIncluded x 0 ΔW since limit
  stale : StaleHeadVotersInWindow x limit
  reference : ∃ w m lw tw, ∃ referenceSlot finish : Slot, (x.cfg m).nodes w = some lw ∧
    (x.cfg m).clock w = some tw ∧ limit ≤ tw ∧
    UpToDate config checks sources tw lw.st.view lw.st.state ∧
    lw.st.state.getCurrentSlot config = .ok referenceSlot ∧
    subChecked referenceSlot 1 = .ok finish
  confirmationEpoch : 2 ≤ computeEpochAtSlot preset firstSlot
  upToDate : ∀ n ∈ events, ∀ l t, (x.cfg n).nodes u = some l → (x.cfg n).clock u = some t →
    UpToDate config checks sources t l.st.view l.st.state

end EthLib.Consensus.Models.Network.Direct
