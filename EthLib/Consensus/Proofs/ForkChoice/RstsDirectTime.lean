module

public import EthLib.Consensus.Proofs.ForkChoice.RstsNodes
public import EthLib.Consensus.Proofs.Models.Network.RstsMap
public import EthLib.Consensus.Proofs.ForkChoice.BlockAgreement
public import EthLib.Consensus.Proofs.ForkChoice.HonestProposal
public import EthLib.Consensus.Proofs.ForkChoice.HeadTotality
public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.HistoricalStatements

/-!
# Proofs: the time of honest validators, read on their own clocks, on the runs of the rsts framework

These are the conditions on runs and the evidence that read the time of a validator.

That time is the reading of the validator's own clock at the step where its state is read.

A bound on the time selects the steps where the clock of the validator read there is within it.

A validator is honest at a step where its state is known.

A vote and a proposal are a tick of their validator that puts them on the wire.
-/

@[expose] public section

namespace EthLib.Consensus.Models.Network.Direct

open Base Uint64 Models Serialization.Ssz

variable {preset : Preset} {fork : Fork}

variable {config : Config} {checks : SignatureChecks} {sources : BlockSources preset fork}
  {anchorState : BeaconState preset fork} {anchorBlock : BeaconBlock preset fork}
  {assignment : Assignment preset} {genesisTimeMs : UInt64} {anchor : Store preset fork}

/-! ## Collisions and the stores up to a time -/

/-- Two honest stores collide on one root, each at a step where its clock reads at most the time. -/
def HonestCollision
    (x : Framework.RealStsMulticastMultisetLog.Exec
      (honestNode config checks sources anchorState anchorBlock assignment genesisTimeMs anchor))
    (time : ℕ) : Prop :=
  ∃ a b i j la lb ta tb, (x.cfg i).nodes a = some la ∧ (x.cfg i).clock a = some ta ∧
    ta ≤ time ∧ (x.cfg j).nodes b = some lb ∧ (x.cfg j).clock b = some tb ∧ tb ≤ time ∧
    ∃ r evidence, Store.findBlockCollision la.st.state lb.st.state [r] = some evidence

/-- Honest stores do not hold the parent of the anchor while their clocks read at most the time. -/
def AnchorParentAbsent
    (x : Framework.RealStsMulticastMultisetLog.Exec
      (honestNode config checks sources anchorState anchorBlock assignment genesisTimeMs anchor))
    (last : ℕ) : Prop :=
  ∀ a i l t, (x.cfg i).nodes a = some l → (x.cfg i).clock a = some t → t ≤ last →
    l.st.state.blocks[anchorBlock.parentRoot]? = none

/-- Honest stores have current epochs within the horizon while their clocks read at most the time.
-/
def HonestStoreEpochsBounded
    (x : Framework.RealStsMulticastMultisetLog.Exec
      (honestNode config checks sources anchorState anchorBlock assignment genesisTimeMs anchor))
    (horizon : Epoch) (last : ℕ) : Prop :=
  ∀ w k l t, (x.cfg k).nodes w = some l → (x.cfg k).clock w = some t → t ≤ last →
    ∀ epoch, l.st.state.getCurrentStoreEpoch config = .ok epoch → epoch ≤ horizon

/-- Honest held block states and justified states have their registries within the limit.

This holds for each honest store at each step where its clock reads at most the time. -/
def HonestRegistriesWithinLimit
    (x : Framework.RealStsMulticastMultisetLog.Exec
      (honestNode config checks sources anchorState anchorBlock assignment genesisTimeMs anchor))
    (last : ℕ) : Prop :=
  ∀ w k l t, (x.cfg k).nodes w = some l → (x.cfg k).clock w = some t → t ≤ last →
    HeldRegistriesWithinLimit l.st.state ∧
    ∀ state : BeaconState preset fork,
      l.st.state.checkpointState l.st.state.justifiedCheckpoint = .ok state →
        state.RegistryWithinLimit

/-- Honest stores hold only blocks with nonzero state roots while their clocks read at most a time.
-/
def HeldBlockStateRootsNonzero
    (x : Framework.RealStsMulticastMultisetLog.Exec
      (honestNode config checks sources anchorState anchorBlock assignment genesisTimeMs anchor))
    (last : ℕ) : Prop :=
  ∀ w k l t, (x.cfg k).nodes w = some l → (x.cfg k).clock w = some t → t ≤ last →
    HeldStateRootsNonzero l.st.state

/-- Every restart of a validator is long enough before each of its ticks at slot starts.

The slot starts are those after `since`, up to `t`.

The tick is one where its clock reads the slot start right after it. -/
def RestartsFromSlots
    (x : Framework.RealStsMulticastMultisetLog.Exec
      (honestNode config checks sources anchorState anchorBlock assignment genesisTimeMs anchor))
    (GST ΔW : ℕ) (w : ValidatorIndex) (since t : ℕ) : Prop :=
  ∀ slot (start : UInt64), computeTimeAtSlotMs config genesisTimeMs slot = .ok start →
    since < start.toNat → start.toNat ≤ t → ∀ j, x.lbl j = .tick w →
    (x.cfg (j + 1)).clock w = some start.toNat → RestartsBefore x GST ΔW j w

/-- A validator is up at each slot start after `since`, up to `t`.

At each such slot start, its clock reads it at a step where it is known and not crashed. -/
def UpAtSlotStarts
    (x : Framework.RealStsMulticastMultisetLog.Exec
      (honestNode config checks sources anchorState anchorBlock assignment genesisTimeMs anchor))
    (w : ValidatorIndex) (since t : ℕ) : Prop :=
  ∀ slot (start : UInt64), computeTimeAtSlotMs config genesisTimeMs slot = .ok start →
    since < start.toNat → start.toNat ≤ t →
    ∃ i, (x.cfg i).clock w = some start.toNat ∧ (x.cfg i).nodes w ≠ none ∧ w ∉ (x.cfg i).crashed

/-- A receiver read right after its tick `k`, its clock reading `T`, is steady since `since`.

Its restarts were long enough before that tick and before its ticks at slot starts after `since`.

It came online by `since`, and is up at each slot start after `since`, up to `T`. -/
def ReceiverCondition
    (x : Framework.RealStsMulticastMultisetLog.Exec
      (honestNode config checks sources anchorState anchorBlock assignment genesisTimeMs anchor))
    (GST ΔW : ℕ) (w : ValidatorIndex) (since k T : ℕ) : Prop :=
  RestartsBefore x GST ΔW k w ∧ RestartsFromSlots x GST ΔW w since T ∧
    (∃ o t₁, ComesOnlineAt x w o t₁ ∧ t₁ ≤ since) ∧ UpAtSlotStarts x w since T

/-- Every up-to-date honest head descends from the root throughout the half-open time interval.

The time of a store is the reading of its validator's own clock at that step.

Its validator meets the receiver condition since `since` at the last tick before that step. -/
def HonestHeadsCover
    (x : Framework.RealStsMulticastMultisetLog.Exec
      (honestNode config checks sources anchorState anchorBlock assignment genesisTimeMs anchor))
    (GST ΔW : ℕ) (root : Root) (since first last : ℕ) : Prop :=
  ∀ earlier, first ≤ earlier → earlier < last → ∀ a i l t hd,
    (x.cfg i).nodes a = some l → (x.cfg i).clock a = some t → t = earlier →
    -- The last tick before the step, which left its store, meets the receiver condition.
    (∀ m < i, x.lbl m = .tick a → (∀ j, m < j → j < i → x.lbl j ≠ .tick a) →
      ∀ lm, (x.cfg (m + 1)).nodes a = some lm → (x.cfg (m + 1)).clock a = some t →
      lm.st.state = l.st.state → lm.st.view ⊆ l.st.view → ReceiverCondition x GST ΔW a since m t) →
    UpToDate config checks sources t l.st.view l.st.state →
    l.st.state.getHead config = .ok hd →
    l.st.state.isAncestor hd ⟨root, .pending⟩ = .ok true

/-- A later `since` asks less: the condition since `since` gives it since any later `since'`. -/
theorem ReceiverCondition.mono_since
    {x : Framework.RealStsMulticastMultisetLog.Exec
      (honestNode config checks sources anchorState anchorBlock assignment genesisTimeMs anchor)}
    {GST ΔW : ℕ} {w : ValidatorIndex} {since since' k T : ℕ} (le : since ≤ since')
    (cond : ReceiverCondition x GST ΔW w since k T) : ReceiverCondition x GST ΔW w since' k T := by
  obtain ⟨a, b, ⟨o, t₁, online, started⟩, d⟩ := cond
  exact ⟨a, fun slot start ok after high => b slot start ok (by omega) high,
    ⟨o, t₁, online, by omega⟩, fun slot start ok after high => d slot start ok (by omega) high⟩

/-- The condition at a tick is the condition at the last tick before the step right after it. -/
theorem ReceiverCondition.after_tick
    {x : Framework.RealStsMulticastMultisetLog.Exec
      (honestNode config checks sources anchorState anchorBlock assignment genesisTimeMs anchor)}
    {GST ΔW : ℕ} {u : ValidatorIndex} {since n t : ℕ} {store : Store preset fork}
    {view : Set (Message preset fork)}
    (tick : x.lbl n = .tick u) (cond : ReceiverCondition x GST ΔW u since n t) :
    ∀ m < n + 1, x.lbl m = .tick u → (∀ j, m < j → j < n + 1 → x.lbl j ≠ .tick u) →
      ∀ lm : Framework.RealStsMulticastMultisetLog.Local _ _ _,
        (x.cfg (m + 1)).nodes u = some lm → (x.cfg (m + 1)).clock u = some t →
        lm.st.state = store → lm.st.view ⊆ view → ReceiverCondition x GST ΔW u since m t := by
  intro m lt _ none _ _ _ _ _
  have same : m = n := by
    by_contra differ
    exact none n (by omega) (by omega) tick
  subst same
  exact cond

/-- Restarts before the slot-start ticks of an interval give them for each subinterval. -/
theorem RestartsFromSlots.mono
    {x : Framework.RealStsMulticastMultisetLog.Exec
      (honestNode config checks sources anchorState anchorBlock assignment genesisTimeMs anchor)}
    {GST ΔW : ℕ} {w : ValidatorIndex} {since since' t t' : ℕ}
    (restarts : RestartsFromSlots x GST ΔW w since t) (lower : since ≤ since') (upper : t' ≤ t) :
    RestartsFromSlots x GST ΔW w since' t' :=
  fun slot start ok after high => restarts slot start ok (by omega) (by omega)

/-- Up at the slot starts of an interval gives up at the slot starts of each subinterval. -/
theorem UpAtSlotStarts.mono
    {x : Framework.RealStsMulticastMultisetLog.Exec
      (honestNode config checks sources anchorState anchorBlock assignment genesisTimeMs anchor)}
    {w : ValidatorIndex} {since since' t t' : ℕ} (up : UpAtSlotStarts x w since t)
    (lower : since ≤ since') (upper : t' ≤ t) : UpAtSlotStarts x w since' t' :=
  fun slot start ok after high => up slot start ok (by omega) (by omega)

/-- The cover since a later `since` gives the cover since an earlier one, on a subinterval. -/
theorem HonestHeadsCover.mono
    {x : Framework.RealStsMulticastMultisetLog.Exec
      (honestNode config checks sources anchorState anchorBlock assignment genesisTimeMs anchor)}
    {GST ΔW : ℕ} {root : Root} {since since' first first' last last' : ℕ}
    (cover : HonestHeadsCover x GST ΔW root since' first last) (earlier : since ≤ since')
    (lower : first ≤ first') (upper : last' ≤ last) :
    HonestHeadsCover x GST ΔW root since first' last' :=
  fun t low high a i l t' hd known clock atTime cond upToDate headOk =>
    cover t (lower.trans low) (Nat.lt_of_lt_of_le high upper) a i l t' hd known clock atTime
      (fun m lt tick none lm knownM clockM same sub =>
        (cond m lt tick none lm knownM clockM same sub).mono_since earlier) upToDate headOk

/-- Every held honest state is before the next fork while its store's clock reads at most the time.
-/
def HeldStatesBeforeUpgrade
    (x : Framework.RealStsMulticastMultisetLog.Exec
      (honestNode config checks sources anchorState anchorBlock assignment genesisTimeMs anchor))
    (last : ℕ) : Prop :=
  ∀ w k l t, (x.cfg k).nodes w = some l → (x.cfg k).clock w = some t → t ≤ last →
    ∀ next ∈ config.nextFork fork, ∀ (root : Root) (state : BeaconState preset fork),
    l.st.state.blockStates[root]? = some state →
    state.slot.toNat < next.2.toNat * preset.SLOTS_PER_EPOCH.toNat

/-- Every run to a held state meets direct safety's stake floor at the selected epoch horizon.

The states are held by honest stores at steps where their clocks read at most the time. -/
def HeldRunStakeFloor {g : ForkedBeaconState preset}
    (x : Framework.RealStsMulticastMultisetLog.Exec
      (honestNode config checks sources anchorState anchorBlock assignment genesisTimeMs anchor))
    (pre : Run config checks g ⟨fork, anchorState⟩) (horizon : Epoch) (last : ℕ) : Prop :=
  ∀ w k l t, (x.cfg k).nodes w = some l → (x.cfg k).clock w = some t → t ≤ last →
    ∀ (root : Root) (state : BeaconState preset fork),
    l.st.state.blockStates[root]? = some state →
    ∀ tail : Run config checks ⟨fork, anchorState⟩ ⟨fork, state⟩,
    DirectSafety.EnoughStake (pre.append tail) horizon.toNat

/-- Eligible held terminal states have more than three halves of one balance increment in stake.

The states are held by honest stores at steps where their clocks read at most the time. -/
def HeldTerminalStakeFloor
    (x : Framework.RealStsMulticastMultisetLog.Exec
      (honestNode config checks sources anchorState anchorBlock assignment genesisTimeMs anchor))
    (horizon : Epoch) (last : ℕ) : Prop :=
  ∀ w k l t, (x.cfg k).nodes w = some l → (x.cfg k).clock w = some t → t ≤ last →
    ∀ (root : Root) (state : BeaconState preset fork),
    l.st.state.blockStates[root]? = some state →
    (getCurrentEpoch state).toNat ≤ horizon.toNat + 1 →
    GENESIS_EPOCH + 1 < getCurrentEpoch state →
    3 * preset.EFFECTIVE_BALANCE_INCREMENT.toNat <
      2 * stake (DirectSafety.effectiveWeight state) (DirectSafety.activeKeys state)

/-! ## Evidence from two runs to held states -/

/-- An honest store has two runs from the anchor to held states that give direct-safety evidence.

The store is read at two steps, and its clock reads at most the time at the later one.

With enough churn since the anchor, the stake inequality holds with no accountable key. -/
def HistoricalDirectSafetyEvidence {g : ForkedBeaconState preset}
    (x : Framework.RealStsMulticastMultisetLog.Exec
      (honestNode config checks sources anchorState anchorBlock assignment genesisTimeMs anchor))
    (pre : Run config checks g ⟨fork, anchorState⟩) (time : ℕ) : Prop :=
  ∃ w i k li lk tk, i ≤ k ∧ (x.cfg i).nodes w = some li ∧ (x.cfg k).nodes w = some lk ∧
    (x.cfg k).clock w = some tk ∧ tk ≤ time ∧
    -- The earlier finalized epoch is at most the later justified epoch.
    li.st.state.finalizedCheckpoint.epoch ≤ lk.st.state.justifiedCheckpoint.epoch ∧
    -- The later justified root does not read the earlier finalized root at that epoch.
    lk.st.state.getCheckpointBlock lk.st.state.justifiedCheckpoint.root
      li.st.state.finalizedCheckpoint.epoch ≠ .ok li.st.state.finalizedCheckpoint.root ∧
    ∃ (stateA stateB : BeaconState preset fork)
      (left : Run config checks ⟨fork, anchorState⟩ ⟨fork, stateA⟩)
      (right : Run config checks ⟨fork, anchorState⟩ ⟨fork, stateB⟩)
      (va : DirectSafety.TerminalView ⟨fork, stateA⟩)
      (vb : DirectSafety.TerminalView ⟨fork, stateB⟩),
      (∃ r : Root, li.st.state.blockStates[r]? = some stateA) ∧
      (∃ r : Root, lk.st.state.blockStates[r]? = some stateB) ∧
      -- A terminal view of the first state has the store's earlier finalized checkpoint.
      va.state.finalizedCheckpoint = li.st.state.finalizedCheckpoint ∧
      -- A terminal view of the second state has the store's later justified checkpoint.
      vb.state.currentJustifiedCheckpoint = lk.st.state.justifiedCheckpoint ∧
      -- The evidence is the direct-safety stake inequality, or hash evidence on the two runs.
      --
      -- It is relative to the anchor, and its drift counts from the anchor.
      DirectSafety.AccountableOrHashEvidence pre left right
        lk.st.state.justifiedCheckpoint.epoch.toNat

/-- The justified and unrealized justified checkpoints of honest stores agree at each epoch.

The stores are at steps where their clocks read at most the time, and the epoch is in the horizon.
-/
def SelectedCheckpointsAgree
    (x : Framework.RealStsMulticastMultisetLog.Exec
      (honestNode config checks sources anchorState anchorBlock assignment genesisTimeMs anchor))
    (horizon : Epoch) (last : ℕ) : Prop :=
  ∀ a b i j la lb ta tb, (x.cfg i).nodes a = some la → (x.cfg i).clock a = some ta →
    ta ≤ last → (x.cfg j).nodes b = some lb → (x.cfg j).clock b = some tb → tb ≤ last →
    ∀ first second : Checkpoint,
    (first = la.st.state.justifiedCheckpoint ∨
      first = la.st.state.unrealizedJustifiedCheckpoint) →
    (second = lb.st.state.justifiedCheckpoint ∨
      second = lb.st.state.unrealizedJustifiedCheckpoint) →
    first.epoch = second.epoch → first.epoch ≤ horizon → first = second

/-- Two honest stores hold different justified checkpoints of one epoch, with evidence.

With enough churn since the anchor, the stake inequality holds with no accountable key. -/
def CrossStoreJustifiedEvidence {g : ForkedBeaconState preset}
    (x : Framework.RealStsMulticastMultisetLog.Exec
      (honestNode config checks sources anchorState anchorBlock assignment genesisTimeMs anchor))
    (pre : Run config checks g ⟨fork, anchorState⟩) (time : ℕ) : Prop :=
  -- The stores are at steps where their clocks read at most the time.
  ∃ a b i j la lb ta tb, (x.cfg i).nodes a = some la ∧ (x.cfg i).clock a = some ta ∧
    ta ≤ time ∧ (x.cfg j).nodes b = some lb ∧ (x.cfg j).clock b = some tb ∧ tb ≤ time ∧
    ∃ first second : Checkpoint,
      -- Each checkpoint is the justified or unrealized justified checkpoint of its store.
      (first = la.st.state.justifiedCheckpoint ∨
        first = la.st.state.unrealizedJustifiedCheckpoint) ∧
      (second = lb.st.state.justifiedCheckpoint ∨
        second = lb.st.state.unrealizedJustifiedCheckpoint) ∧
      first.epoch = second.epoch ∧ first ≠ second ∧
    -- The runs go from the anchor to the two held states.
    ∃ (stateA stateB : BeaconState preset fork)
      (left : Run config checks ⟨fork, anchorState⟩ ⟨fork, stateA⟩)
      (right : Run config checks ⟨fork, anchorState⟩ ⟨fork, stateB⟩)
      (va : DirectSafety.TerminalView ⟨fork, stateA⟩)
      (vb : DirectSafety.TerminalView ⟨fork, stateB⟩),
      (∃ r : Root, la.st.state.blockStates[r]? = some stateA) ∧
      (∃ r : Root, lb.st.state.blockStates[r]? = some stateB) ∧
      -- For each store, a terminal view of a held state has that store's checkpoint.
      --
      -- The checkpoint is the current justified field of the view.
      va.state.currentJustifiedCheckpoint = first ∧
      vb.state.currentJustifiedCheckpoint = second ∧
      -- The evidence is the direct-safety stake inequality on those runs, or hash evidence on them.
      --
      -- Its drift counts from the anchor, up to one epoch past the common epoch.
      DirectSafety.AccountableOrHashEvidence pre left right first.epoch.toNat

/-- An honest finality conflicts with a held state's justification, with evidence from two runs. -/
def HeldStateFinalityEvidence {g : ForkedBeaconState preset}
    (x : Framework.RealStsMulticastMultisetLog.Exec
      (honestNode config checks sources anchorState anchorBlock assignment genesisTimeMs anchor))
    (pre : Run config checks g ⟨fork, anchorState⟩) (time : ℕ) : Prop :=
  -- The finalized checkpoint is that of an honest store.
  --
  -- That store is at a step where its own clock reads at most the time.
  --
  -- The held state is held by an honest store, the same one or another, at such a step.
  ∃ a b i j la lb ta tb, (x.cfg i).nodes a = some la ∧ (x.cfg i).clock a = some ta ∧
    ta ≤ time ∧ (x.cfg j).nodes b = some lb ∧ (x.cfg j).clock b = some tb ∧ tb ≤ time ∧
    ∃ (stateA stateB : BeaconState preset fork)
      (left : Run config checks ⟨fork, anchorState⟩ ⟨fork, stateA⟩)
      (right : Run config checks ⟨fork, anchorState⟩ ⟨fork, stateB⟩)
      (va : DirectSafety.TerminalView ⟨fork, stateA⟩)
      (vb : DirectSafety.TerminalView ⟨fork, stateB⟩),
      (∃ r : Root, la.st.state.blockStates[r]? = some stateA) ∧
      (∃ r : Root, lb.st.state.blockStates[r]? = some stateB) ∧
      -- A terminal view of the first state has the finalized checkpoint.
      va.state.finalizedCheckpoint = la.st.state.finalizedCheckpoint ∧
      -- The second state is the view, with the same current justified checkpoint.
      vb.state.currentJustifiedCheckpoint = stateB.currentJustifiedCheckpoint ∧
      -- The held state's realized justified checkpoint is at the finalized epoch or later.
      la.st.state.finalizedCheckpoint.epoch ≤ stateB.currentJustifiedCheckpoint.epoch ∧
      -- The second state's justified root does not read the finalized root at the finalized epoch.
      lb.st.state.getCheckpointBlock stateB.currentJustifiedCheckpoint.root
        la.st.state.finalizedCheckpoint.epoch ≠ .ok la.st.state.finalizedCheckpoint.root ∧
      -- The evidence is the direct-safety stake inequality on those runs, or hash evidence on them.
      --
      -- Its drift counts from the anchor, up to one epoch past the held justified epoch.
      DirectSafety.AccountableOrHashEvidence pre left right
        stateB.currentJustifiedCheckpoint.epoch.toNat

/-- Two honest stores have two runs from the anchor to held states that give direct-safety evidence.

The second store's checkpoint is its justified or its unrealized justified checkpoint.

The drift then counts up to one epoch past that checkpoint's epoch.

With enough churn since the anchor, the stake inequality holds with no accountable key. -/
def CrossStoreDirectSafetyEvidence {g : ForkedBeaconState preset}
    (x : Framework.RealStsMulticastMultisetLog.Exec
      (honestNode config checks sources anchorState anchorBlock assignment genesisTimeMs anchor))
    (pre : Run config checks g ⟨fork, anchorState⟩) (time : ℕ) : Prop :=
  -- The two stores may be the same or different.
  --
  -- Each is at a step where its own clock reads at most the time.
  ∃ a b i j la lb ta tb, (x.cfg i).nodes a = some la ∧ (x.cfg i).clock a = some ta ∧
    ta ≤ time ∧ (x.cfg j).nodes b = some lb ∧ (x.cfg j).clock b = some tb ∧ tb ≤ time ∧
    -- The second checkpoint is the second store's justified or unrealized justified checkpoint.
    ∃ second : Checkpoint, (second = lb.st.state.justifiedCheckpoint ∨
      second = lb.st.state.unrealizedJustifiedCheckpoint) ∧
    -- The first store's finalized epoch is at most the second checkpoint's epoch.
    la.st.state.finalizedCheckpoint.epoch ≤ second.epoch ∧
    -- The second root does not read the first store's finalized root.
    --
    -- The read is at the first store's finalized epoch.
    lb.st.state.getCheckpointBlock second.root la.st.state.finalizedCheckpoint.epoch ≠
      .ok la.st.state.finalizedCheckpoint.root ∧
    ∃ (stateA stateB : BeaconState preset fork)
      (left : Run config checks ⟨fork, anchorState⟩ ⟨fork, stateA⟩)
      (right : Run config checks ⟨fork, anchorState⟩ ⟨fork, stateB⟩)
      (va : DirectSafety.TerminalView ⟨fork, stateA⟩)
      (vb : DirectSafety.TerminalView ⟨fork, stateB⟩),
      (∃ r : Root, la.st.state.blockStates[r]? = some stateA) ∧
      (∃ r : Root, lb.st.state.blockStates[r]? = some stateB) ∧
      -- A terminal view of the first state has the first store's finalized checkpoint.
      va.state.finalizedCheckpoint = la.st.state.finalizedCheckpoint ∧
      -- A terminal view of the second state has the second checkpoint.
      vb.state.currentJustifiedCheckpoint = second ∧
      -- The evidence is the direct-safety stake inequality, or hash evidence on the two runs.
      --
      -- It is relative to the anchor, and its drift counts from the anchor.
      DirectSafety.AccountableOrHashEvidence pre left right second.epoch.toNat

/-! ## Votes and proposals of honest validators -/

/-- A vote of an honest validator, as its duty asks, at the `n`-th step of a run.

The step is a tick of the validator, from the local state `l`.

The tick puts the attestation on the wire.

The time is the reading of the validator's own clock at that step. -/
structure VoteAt
    (x : Framework.RealStsMulticastMultisetLog.Exec
      (honestNode config checks sources anchorState anchorBlock assignment genesisTimeMs anchor))
    (v : ValidatorIndex) (slot : Slot) (committeeIndex : CommitteeIndex) (time n : ℕ)
    (l : Framework.RealStsMulticastMultisetLog.Local ValidatorIndex (Message preset fork)
      (RstsState (Store preset fork) (Message preset fork)))
    (attestation : Attestation preset fork) (indexed : IndexedAttestation preset fork) : Prop where
  -- The step is a tick of the validator.
  tick : x.lbl n = .tick v
  -- The validator is known there, with that local state.
  known : (x.cfg n).nodes v = some l
  -- The tick puts the attestation on the wire.
  sends : ∃ e ∈ (x.cfg (n + 1)).sent - (x.cfg n).sent, e.msg = .attestation attestation
  -- The validator's clock then reads the time.
  atTime : (x.cfg n).clock v = some time
  -- The store of the validator then follows the time of genesis.
  genesis : l.st.state.genesisTimeMs = genesisTimeMs
  -- That store is up to date with the validator's own record of its view.
  upToDate : UpToDate config checks sources time l.st.view l.st.state
  -- The data of the attestation is that of an honest vote from that store, for the committee.
  honestData : HonestVoteData config checks l.st.state slot committeeIndex attestation.data
  -- That store reads the attestation, with a valid signature.
  reads : ReadsAttestation config checks l.st.state attestation indexed
  -- It reads the attestation as the vote of the validator alone.
  alone : indexed.attestingIndices.data.toList = [v]

/-- A proposal of an honest validator at the `n`-th step of a run, as its duty asks.

The step is a tick of the validator, from the local state `l`, that puts a new block on the wire.

The block is of the slot, at its start, on the head of the up-to-date store.

The time is the reading of the validator's own clock at that step. -/
structure ProposalAt
    (x : Framework.RealStsMulticastMultisetLog.Exec
      (honestNode config checks sources anchorState anchorBlock assignment genesisTimeMs anchor))
    (v : ValidatorIndex) (slot : Slot) (time n : ℕ)
    (l : Framework.RealStsMulticastMultisetLog.Local ValidatorIndex (Message preset fork)
      (RstsState (Store preset fork) (Message preset fork)))
    (signed : SignedBeaconBlock preset fork) : Prop where
  -- The step is a tick of the validator, known there with that local state.
  tick : x.lbl n = .tick v
  known : (x.cfg n).nodes v = some l
  -- The tick puts the block on the wire.
  sends : ∃ e ∈ (x.cfg (n + 1)).sent - (x.cfg n).sent, e.msg = .block signed
  -- The validator's clock then reads the time.
  atTime : (x.cfg n).clock v = some time
  -- The time is the start of the slot.
  atStart : ∃ start, computeTimeAtSlotMs config genesisTimeMs slot = .ok start ∧
    time = start.toNat
  inSlot : signed.message.slot = slot
  proposer : signed.message.proposerIndex = v
  genesis : l.st.state.genesisTimeMs = genesisTimeMs
  upToDate : UpToDate config checks sources time l.st.view l.st.state
  -- The store names the validator as the proposer of the slot.
  names : IsProposer config checks l.st.state slot v
  -- The block builds on the head node, with the payload status of the head from Gloas.
  onHead : ∃ head parent, l.st.state.getHead config = .ok head ∧
    head.root = signed.message.parentRoot ∧
    l.st.state.blocks[signed.message.parentRoot]? = some parent ∧
    Store.parentPayloadStatus signed.message parent = head.payloadStatus
  -- The store does not hold the block yet, and its block handler accepts it.
  fresh : ∀ root, SszType.hashTreeRoot signed.message = .ok root →
    l.st.state.blocks.contains root = false
  accepted : ∃ after, l.st.state.onBlock config checks sources signed = .ok after

/-! ## Unforgeability on a run -/

/-- No envelope forges a statement of a validator that is honest at the step of the send.

A statement is forged when its validator is not the sender and no earlier message carries it.

The validator is honest when it is not corrupted at the step of the send. -/
def UnforgeableOnRun
    (x : Framework.RealStsMulticastMultisetLog.Exec
      (honestNode config checks sources anchorState anchorBlock assignment genesisTimeMs anchor)) :
    Prop :=
  ∀ i e, e ∈ (x.cfg (i + 1)).sent - (x.cfg i).sent →
    ∀ s ∈ statements config checks anchorState anchorBlock e.msg,
      s.1 ∉ (x.cfg i).adv → s.1 ≠ e.sender →
        ∃ m ∈ sentOf (x.cfg i), s ∈ statements config checks anchorState anchorBlock m

end EthLib.Consensus.Models.Network.Direct
