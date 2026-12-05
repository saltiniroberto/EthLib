module

public import EthLib.Consensus.Proofs.ForkChoice.RstsNodes
public import EthLib.Consensus.Proofs.Models.Network.RstsMap
public import EthLib.Consensus.Proofs.ForkChoice.Network
public import EthLib.Consensus.Proofs.ForkChoice.HonestProposal
public import EthLib.Consensus.Proofs.ForkChoice.VoteRecords
public import EthLib.Consensus.Proofs.ForkChoice.HonestProposalHead
public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.HistoricalTransport
public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.HonestHeads
public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.TargetCount
import all EthLib.Consensus.Proofs.ForkChoice.Network
import all EthLib.Consensus.Proofs.ForkChoice.HonestProposal
import all EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.HistoricalTransport
import all EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.HonestHeads

/-!
# Proofs: the stores of honest validators, directly on the runs of the rsts framework

Each theorem here speaks of the store of a validator at the steps of a run where its state is known.

Each holds on every run, with crashes, crashes during a reaction, restarts and corruptions.

It holds with any clocks.

No theorem takes a condition on runs.
-/

@[expose] public section

namespace EthLib.Consensus.Models.Network.Direct

open Base Uint64 Models Serialization.Ssz

variable {preset : Preset} {fork : Fork}

/-! ## Validators that run the fork choice -/

section ForkChoice

variable {ν κ : Type} [DecidableEq ν] {config : Config} {checks : SignatureChecks}
  {sources : BlockSources preset fork} {signed : Message preset fork → Set (ν × κ)}
  {sends : ν → ℕ → Set (Message preset fork) → Store preset fork → Message preset fork → Prop}
  {initial : ν → Store preset fork}

/-- A property of stores that the earlier store has and every move keeps holds of the later store.

Both stores are of one validator, at two steps of a run where its state is known. -/
theorem of_le_of_handles
    (x : Framework.RealStsMulticastMultisetLog.Exec
      ((forkChoice config checks sources signed sends).toRsts initial))
    {u : ν} {n k : ℕ} (later : n ≤ k) {l l' : Framework.RealStsMulticastMultisetLog.Local _ _ _}
    (isKnown : (x.cfg n).nodes u = some l) (isKnownLater : (x.cfg k).nodes u = some l')
    {R : Store preset fork → Prop} (base : R l.st.state)
    (moves : ∀ time view s after, R s → Handles config checks sources time view s after → R after) :
    R l'.st.state := by
  have reach := moves_reach_of_nodes x later isKnown isKnownLater
  generalize l'.st.state = last at reach ⊢
  induction reach with
  | refl => exact base
  | tail _ moved ih =>
    obtain ⟨time, view, moved⟩ := moved
    exact moves time view _ _ ih moved

/-- Once a store admits a block, it keeps it at every later step where its state is known. -/
theorem blocks_of_le_direct
    (x : Framework.RealStsMulticastMultisetLog.Exec
      ((forkChoice config checks sources signed sends).toRsts initial))
    {u : ν} {n k : ℕ} (later : n ≤ k) {l l' : Framework.RealStsMulticastMultisetLog.Local _ _ _}
    (isKnown : (x.cfg n).nodes u = some l) (isKnownLater : (x.cfg k).nodes u = some l')
    {root : Root} {block : BeaconBlock preset fork}
    (found : l.st.state.blocks[root]? = some block) :
    l'.st.state.blocks[root]? = some block :=
  of_le_of_handles x later isKnown isKnownLater found
    fun _ _ _ _ held moved => moved.blocks_of_found held

/-- A held block's epoch is the same at every later step where the store's state is known. -/
theorem getBlockEpoch_of_le_direct
    (x : Framework.RealStsMulticastMultisetLog.Exec
      ((forkChoice config checks sources signed sends).toRsts initial))
    {u : ν} {n k : ℕ} (later : n ≤ k) {l l' : Framework.RealStsMulticastMultisetLog.Local _ _ _}
    (isKnown : (x.cfg n).nodes u = some l) (isKnownLater : (x.cfg k).nodes u = some l')
    {root : Root} {epoch : Epoch}
    (read : l.st.state.getBlockEpoch root = .ok epoch) :
    l'.st.state.getBlockEpoch root = .ok epoch := by
  unfold Store.getBlockEpoch at read ⊢
  simp only [bind_ok_iff] at read
  obtain ⟨block, found, rest⟩ := read
  rw [Store.block_ok_iff.mpr
    (blocks_of_le_direct x later isKnown isKnownLater (Store.block_ok_iff.mp found))]
  exact rest

/-- An ancestor test of a store holds at every later step where the store's state is known. -/
theorem isAncestor_of_le_direct
    (x : Framework.RealStsMulticastMultisetLog.Exec
      ((forkChoice config checks sources signed sends).toRsts initial))
    {u : ν} {n k : ℕ} (later : n ≤ k) {l l' : Framework.RealStsMulticastMultisetLog.Local _ _ _}
    (isKnown : (x.cfg n).nodes u = some l) (isKnownLater : (x.cfg k).nodes u = some l')
    {node ancestor : ForkChoiceNode}
    (descends : l.st.state.isAncestor node ancestor = .ok true) :
    l'.st.state.isAncestor node ancestor = .ok true := by
  have blocks {root : Root} {block : BeaconBlock preset fork}
      (found : l.st.state.blocks[root]? = some block) :
      l'.st.state.blocks[root]? = some block :=
    blocks_of_le_direct x later isKnown isKnownLater found
  unfold Store.isAncestor at descends ⊢
  simp only [bind_ok_iff] at descends
  obtain ⟨block, found, reached, walk, rest⟩ := descends
  have held := blocks (Store.block_ok_iff.mp found)
  simp only [Store.block_ok_iff.mpr held, Store.getAncestor_of_blocks blocks walk, bind,
    Except.bind]
  exact rest

/-- Realized checkpoint epochs never decrease between two steps where the state is known. -/
theorem checkpointsAdvance_of_le_direct
    (x : Framework.RealStsMulticastMultisetLog.Exec
      ((forkChoice config checks sources signed sends).toRsts initial))
    (u : ν) {n k : ℕ} (later : n ≤ k) {l l' : Framework.RealStsMulticastMultisetLog.Local _ _ _}
    (isKnown : (x.cfg n).nodes u = some l) (isKnownLater : (x.cfg k).nodes u = some l') :
    l.st.state.CheckpointsAdvance l'.st.state :=
  of_le_of_handles x later isKnown isKnownLater (Store.CheckpointsAdvance.refl _)
    fun _ _ _ _ advance moved => advance.trans moved.checkpointsAdvance

/-- Unrealized justified epochs never decrease between two steps where the state is known. -/
theorem unrealizedJustified_epoch_le_of_le_direct
    (x : Framework.RealStsMulticastMultisetLog.Exec
      ((forkChoice config checks sources signed sends).toRsts initial))
    (u : ν) {n k : ℕ} (later : n ≤ k) {l l' : Framework.RealStsMulticastMultisetLog.Local _ _ _}
    (isKnown : (x.cfg n).nodes u = some l) (isKnownLater : (x.cfg k).nodes u = some l') :
    l.st.state.unrealizedJustifiedCheckpoint.epoch ≤
      l'.st.state.unrealizedJustifiedCheckpoint.epoch :=
  of_le_of_handles x later isKnown isKnownLater (UInt64.le_refl _)
    fun _ _ _ _ le moved => UInt64.le_trans le moved.unrealizedJustified_epoch_le

/-- A known store's unrealized justified epoch is at least the anchor store's.

Every validator must start from the anchor store. -/
theorem anchor_unrealized_le_direct
    (x : Framework.RealStsMulticastMultisetLog.Exec
      ((forkChoice config checks sources signed sends).toRsts initial))
    {anchor : Store preset fork} (start : ∀ w, initial w = anchor) {u : ν} (k : ℕ)
    {l : Framework.RealStsMulticastMultisetLog.Local _ _ _}
    (isKnown : (x.cfg k).nodes u = some l) :
    anchor.unrealizedJustifiedCheckpoint.epoch ≤
      l.st.state.unrealizedJustifiedCheckpoint.epoch := by
  obtain ⟨m, le, l₀, isKnownFirst, first⟩ := exists_start_of_nodes x k u l isKnown
  have later := unrealizedJustified_epoch_le_of_le_direct x u le isKnownFirst isKnown
  rwa [first, start u] at later

/-- On every run, a known store whose start state is reachable from the anchor is reachable.

It holds in memory and on disk. -/
theorem reachable_of_start_direct
    (x : Framework.RealStsMulticastMultisetLog.Exec
      ((forkChoice config checks sources signed sends).toRsts initial))
    {anchorState : BeaconState preset fork} {anchorBlock : BeaconBlock preset fork} {v : ν}
    (start : Store.Reachable config anchorState anchorBlock (initial v)) (i : ℕ)
    {l : Framework.RealStsMulticastMultisetLog.Local _ _ _}
    (isKnown : (x.cfg i).nodes v = some l) :
    Store.Reachable config anchorState anchorBlock l.st.state ∧
      Store.Reachable config anchorState anchorBlock l.disk.state := by
  have holds := state_invariant (P := forkChoice config checks sources signed sends)
    (I := fun w s => w = v → Store.Reachable config anchorState anchorBlock s)
    (fun w same => same ▸ start)
    (fun _ _ _ _ _ reached moved same => moved.reachable (reached same))
    x i v l isKnown
  exact ⟨holds.1 rfl, holds.2 rfl⟩

/-- On every run, the store of each known validator stays reachable from the anchor.

It holds in memory and on disk.

The start states must be reachable. -/
theorem reachable_direct
    (x : Framework.RealStsMulticastMultisetLog.Exec
      ((forkChoice config checks sources signed sends).toRsts initial))
    {anchorState : BeaconState preset fork} {anchorBlock : BeaconBlock preset fork}
    (start : ∀ v, Store.Reachable config anchorState anchorBlock (initial v)) (n : ℕ) :
    ∀ v l, (x.cfg n).nodes v = some l →
      Store.Reachable config anchorState anchorBlock l.st.state ∧
        Store.Reachable config anchorState anchorBlock l.disk.state :=
  state_invariant (P := forkChoice config checks sources signed sends) start
    (fun _ _ _ _ _ reached moved => moved.reachable reached) x n

/-- On every run, the store of each known validator stays reachable with a forward clock.

It holds in memory and on disk.

The start states must be reachable with a forward clock. -/
theorem forwardReachable_direct
    (x : Framework.RealStsMulticastMultisetLog.Exec
      ((forkChoice config checks sources signed sends).toRsts initial))
    {anchorState : BeaconState preset fork} {anchorBlock : BeaconBlock preset fork}
    (start : ∀ v, Store.ForwardReachable config anchorState anchorBlock (initial v)) (n : ℕ) :
    ∀ v l, (x.cfg n).nodes v = some l →
      Store.ForwardReachable config anchorState anchorBlock l.st.state ∧
        Store.ForwardReachable config anchorState anchorBlock l.disk.state :=
  state_invariant (P := forkChoice config checks sources signed sends) start
    (fun _ _ _ _ _ forward moved => moved.forwardReachable forward) x n

/-- On every run, each known store stays built with the setting of the checks of the model.

It holds in memory and on disk.

The start states must be built that way. -/
theorem forwardReachableWith_direct
    (x : Framework.RealStsMulticastMultisetLog.Exec
      ((forkChoice config checks sources signed sends).toRsts initial))
    {anchorState : BeaconState preset fork} {anchorBlock : BeaconBlock preset fork}
    (start : ∀ v, Store.ForwardReachableWith config checks anchorState anchorBlock (initial v))
    (n : ℕ) :
    ∀ v l, (x.cfg n).nodes v = some l →
      Store.ForwardReachableWith config checks anchorState anchorBlock l.st.state ∧
        Store.ForwardReachableWith config checks anchorState anchorBlock l.disk.state :=
  state_invariant (P := forkChoice config checks sources signed sends) start
    (fun _ _ _ _ _ reached moved => moved.forwardReachableWith reached) x n

/-- A store keeps each latest vote, or holds one of a later rank, at every later known step. -/
theorem latestMessages_rank_direct
    (x : Framework.RealStsMulticastMultisetLog.Exec
      ((forkChoice config checks sources signed sends).toRsts initial))
    {u : ν} {n k : ℕ} (le : n ≤ k) {l l' : Framework.RealStsMulticastMultisetLog.Local _ _ _}
    (isKnown : (x.cfg n).nodes u = some l) (isKnownLater : (x.cfg k).nodes u = some l')
    {j : ValidatorIndex} {old : LatestMessage fork}
    (found : l.st.state.latestMessages[j]? = some old) :
    ∃ m, l'.st.state.latestMessages[j]? = some m ∧ old.rank ≤ m.rank :=
  of_le_of_handles x le isKnown isKnownLater
    (R := fun s => ∃ m, s.latestMessages[j]? = some m ∧ old.rank ≤ m.rank)
    ⟨old, found, UInt64.le_refl _⟩
    fun _ _ _ _ ⟨m, held, later⟩ moved => by
      obtain ⟨latest, held', later'⟩ := moved.latestMessages_rank held
      exact ⟨latest, held', UInt64.le_trans later later'⟩

/-- A store records as timely each held block of the slot of its clock, before the deadline.

The deadline is the time into the slot at which the attestations are due.

The validator's start state must not hold the block. -/
theorem blockTimeliness_eq_true_direct
    (x : Framework.RealStsMulticastMultisetLog.Exec
      ((forkChoice config checks sources signed sends).toRsts initial))
    {u : ν} {n : ℕ} {l : Framework.RealStsMulticastMultisetLog.Local _ _ _}
    (isKnown : (x.cfg n).nodes u = some l) {root : Root} {block : BeaconBlock preset fork}
    {elapsed due : UInt64} (fresh : (initial u).blocks[root]? = none)
    (held : l.st.state.blocks[root]? = some block)
    (current : l.st.state.getCurrentSlot config = .ok block.slot)
    (into : l.st.state.getTimeIntoSlotMs config = .ok elapsed)
    (dueOk : getAttestationDueMs config fork = .ok due) (early : elapsed < due) :
    l.st.state.blockTimeliness[root]? = some true := by
  -- The start state holds no block that the record speaks of, and every move keeps the record.
  have records := state_invariant (P := forkChoice config checks sources signed sends)
    (I := fun w s => w = u → RecordsTimely (config := config) (initial u) s)
    (fun w same root block found fresh => by
      subst same
      rw [found] at fresh
      cases fresh)
    (fun _ _ _ _ _ records moved same => Handles.recordsTimely moved (records same))
    x n u l isKnown
  exact (records.1 rfl root block held fresh).2 elapsed due current into dueOk early

/-- The boost of a store stays with its block while the clock of the store stays in one slot.

It holds between two steps where the validator's state is known.

The boosted root must not be 32 zero bytes, the value that means no boost. -/
theorem proposerBoostRoot_of_le_direct
    (x : Framework.RealStsMulticastMultisetLog.Exec
      ((forkChoice config checks sources signed sends).toRsts initial))
    {u : ν} {k n : ℕ} (later : k ≤ n) {l l' : Framework.RealStsMulticastMultisetLog.Local _ _ _}
    (isKnown : (x.cfg k).nodes u = some l) (isKnownLater : (x.cfg n).nodes u = some l')
    {slot : Slot} (boosted : l.st.state.proposerBoostRoot ≠ Vector.replicate 32 0)
    (start : l.st.state.getCurrentSlot config = .ok slot)
    (stays : l'.st.state.getCurrentSlot config = .ok slot) :
    l'.st.state.proposerBoostRoot = l.st.state.proposerBoostRoot := by
  -- From the earlier step on the slot never falls, and while it is that slot the boost stays.
  have holds := of_le_of_handles x later isKnown isKnownLater
    (R := fun s => (∃ now, s.getCurrentSlot config = .ok now ∧ slot ≤ now) ∧
      (s.getCurrentSlot config = .ok slot → s.proposerBoostRoot = l.st.state.proposerBoostRoot))
    ⟨⟨slot, start, UInt64.le_refl _⟩, fun _ => rfl⟩
    fun _ _ s _ ⟨⟨now, nowOk, after⟩, keep⟩ moved => by
      obtain ⟨-, -, slots⟩ := Handles.clock moved
      obtain ⟨next, nextOk, grows⟩ := slots now nowOk
      refine ⟨⟨next, nextOk, UInt64.le_trans after grows⟩, fun inSlot => ?_⟩
      rw [nextOk, Except.ok.injEq] at inSlot
      subst inSlot
      -- The slot did not move, so the move kept the boost.
      have same : now = next := UInt64.le_antisymm grows after
      subst same
      rw [Handles.proposerBoostRoot_of_ne_zero moved (keep nowOk ▸ boosted) nowOk nextOk,
        keep nowOk]
  exact holds.2 stays

/-- A store keeps its time of genesis, and never sets its clock back.

It holds between two steps where the validator's state is known. -/
theorem clock_of_le_direct
    (x : Framework.RealStsMulticastMultisetLog.Exec
      ((forkChoice config checks sources signed sends).toRsts initial))
    (u : ν) {j k : ℕ} (le : j ≤ k) {l l' : Framework.RealStsMulticastMultisetLog.Local _ _ _}
    (isKnown : (x.cfg j).nodes u = some l) (isKnownLater : (x.cfg k).nodes u = some l') :
    l'.st.state.genesisTimeMs = l.st.state.genesisTimeMs ∧
      l.st.state.timeMs ≤ l'.st.state.timeMs ∧
      ∀ slot, l.st.state.getCurrentSlot config = .ok slot →
        ∃ later, l'.st.state.getCurrentSlot config = .ok later ∧ slot ≤ later :=
  of_le_of_handles x le isKnown isKnownLater
    (R := fun s => s.genesisTimeMs = l.st.state.genesisTimeMs ∧
      l.st.state.timeMs ≤ s.timeMs ∧
      ∀ slot, l.st.state.getCurrentSlot config = .ok slot →
        ∃ later, s.getCurrentSlot config = .ok later ∧ slot ≤ later)
    ⟨rfl, UInt64.le_refl _, fun slot ok => ⟨slot, ok, UInt64.le_refl _⟩⟩
    fun _ _ _ _ ⟨genesis, forward, slots⟩ moved => by
      obtain ⟨genesis', forward', slots'⟩ := Handles.clock moved
      refine ⟨genesis'.trans genesis, UInt64.le_trans forward forward', fun slot ok => ?_⟩
      obtain ⟨mid, midOk, low⟩ := slots slot ok
      obtain ⟨later, laterOk, high⟩ := slots' mid midOk
      exact ⟨later, laterOk, UInt64.le_trans low high⟩

/-- A store boosts a block that it took before the deadline, for the rest of the slot.

It assumes that before the store holds the block, in the slot, nothing is boosted.

It assumes that then its head shares the dependent root of the parent of the block.

Both assumptions are on the validator's states at the steps of the run where they are known. -/
theorem proposerBoostRoot_of_held_direct
    (x : Framework.RealStsMulticastMultisetLog.Exec
      ((forkChoice config checks sources signed sends).toRsts initial))
    {u : ν} {k n : ℕ} (later : k ≤ n) {l l' : Framework.RealStsMulticastMultisetLog.Local _ _ _}
    (isKnown : (x.cfg k).nodes u = some l) (isKnownLater : (x.cfg n).nodes u = some l')
    (lower : ∀ m ≤ k, ∀ lm, (x.cfg m).nodes u = some lm → lm.st.state.ParentsBelow)
    {root : Root} (nonzero : root ≠ Vector.replicate 32 0) {block : BeaconBlock preset fork}
    {elapsed due : UInt64} (fresh : (initial u).blocks[root]? = none)
    (held : l.st.state.blocks[root]? = some block)
    (current : l.st.state.getCurrentSlot config = .ok block.slot)
    (into : l.st.state.getTimeIntoSlotMs config = .ok elapsed)
    (dueOk : getAttestationDueMs config fork = .ok due) (early : elapsed < due)
    -- Before the store holds the block, in its slot, nothing is boosted.
    --
    -- Then the head and the parent of the block have one dependent root for the epoch.
    (headed : ∀ m ≤ k, ∀ lm, (x.cfg m).nodes u = some lm →
      lm.st.state.blocks[root]? = none →
      lm.st.state.getCurrentSlot config = .ok block.slot →
      (∃ head dependent, lm.st.state.getHead config = .ok head ∧
          lm.st.state.getShufflingDependentRoot head.root
            (computeEpochAtSlot preset block.slot) = .ok dependent ∧
          lm.st.state.getShufflingDependentRoot block.parentRoot
            (computeEpochAtSlot preset block.slot) = .ok dependent) ∧
        lm.st.state.proposerBoostRoot = Vector.replicate 32 0)
    (stays : l'.st.state.getCurrentSlot config = .ok block.slot) :
    l'.st.state.proposerBoostRoot = root := by
  classical
  -- The validator came online from its start state, which does not hold the root.
  obtain ⟨first, firstLe, l₀, isKnownFirst, started⟩ := exists_start_of_nodes x k u l isKnown
  have knownAt : ∀ j, first ≤ j → j ≤ k → ∃ lj, (x.cfg j).nodes u = some lj := fun j low high =>
    Option.ne_none_iff_exists'.mp
      (nodes_ne_none_between x low high (by simp [isKnownFirst]) (by simp [isKnown]))
  -- Take the first step from then on whose store holds the root.
  have exists_held : ∃ i, ∃ li, (x.cfg (first + i)).nodes u = some li ∧
      li.st.state.blocks[root]? ≠ none :=
    ⟨k - first, l, by rw [Nat.add_sub_cancel' firstLe]; exact isKnown, by simp [held]⟩
  obtain ⟨l₁, isKnownHeld, entryHeld⟩ := Nat.find_spec exists_held
  have heldLe : first + Nat.find exists_held ≤ k := by
    have := Nat.find_min' exists_held
      ⟨l, by rw [Nat.add_sub_cancel' firstLe]; exact isKnown, by simp [held]⟩
    omega
  have positive : Nat.find exists_held ≠ 0 := by
    intro zero
    rw [zero, Nat.add_zero, isKnownFirst, Option.some.injEq] at isKnownHeld
    subst isKnownHeld
    rw [started, fresh] at entryHeld
    exact entryHeld rfl
  obtain ⟨i, hi⟩ := Nat.exists_eq_succ_of_ne_zero positive
  obtain ⟨lm, isKnownBefore⟩ := knownAt (first + i) (by omega) (by omega)
  have absent : lm.st.state.blocks[root]? = none := by
    by_contra present
    exact Nat.find_min exists_held (show i < Nat.find exists_held by omega)
      ⟨lm, isKnownBefore, present⟩
  rw [hi] at isKnownHeld heldLe
  change (x.cfg (first + i + 1)).nodes u = some l₁ at isKnownHeld
  change first + i + 1 ≤ k at heldLe
  set m := first + i with hm
  -- The entry at that step stays up to the step that holds the block, so it is the block.
  obtain ⟨entry, entryFound⟩ := Option.ne_none_iff_exists'.mp entryHeld
  have found := blocks_of_le_direct x heldLe isKnownHeld isKnown entryFound
  rw [held, Option.some.injEq] at found
  subst found
  -- The move at the previous step is a new block that the block handler accepts.
  rcases state_eq_or_moves x isKnownBefore isKnownHeld with same | ⟨_, _, moved⟩
  · rw [same, absent] at entryFound
    cases entryFound
  change Handles config checks sources _ _ _ _ at moved
  rcases moved.blocks_or_onBlock with same | ⟨sb, step⟩
  · rw [same, absent] at entryFound
    cases entryFound
  rcases Store.onBlock_same_or_insert step with same | ⟨blockRoot, hashed, new, blocks, -⟩
  · rw [same, absent] at entryFound
    cases entryFound
  rw [blocks, getElem?_insert_root] at entryFound
  split at entryFound
  rotate_left
  · rw [absent] at entryFound
    cases entryFound
  rename_i rootEq
  subst rootEq
  rw [Option.some.injEq] at entryFound
  subst entryFound
  have new' : ¬ lm.st.state.blocks.contains blockRoot := by simpa using new
  have clock := Store.onBlock_sameClock step
  -- The handler refuses a block from a later slot, and the clock never goes back.
  obtain ⟨now, nowOk, notFuture⟩ := (Store.onBlock_checks hashed new' step).1
  obtain ⟨genesis, forward, slots⟩ :=
    clock_of_le_direct x u (show m ≤ k by omega) isKnownBefore isKnown
  obtain ⟨later', laterOk, grows⟩ := slots now nowOk
  rw [current, Except.ok.injEq] at laterOk
  subst laterOk
  have same : now = sb.message.slot := UInt64.le_antisymm grows notFuture
  subst same
  -- The clock is no further into the slot than at the later step.
  obtain ⟨start, startOk⟩ : ∃ start,
      computeTimeAtSlotMs config lm.st.state.genesisTimeMs sb.message.slot = .ok start := by
    unfold Store.getTimeIntoSlotMs at into
    rw [current, genesis] at into
    simp only [bind_ok_iff, mapError_ok_iff] at into
    obtain ⟨_, same, start, startOk, -⟩ := into
    obtain rfl := Except.ok.inj same
    exact ⟨start, startOk⟩
  have intoBefore : lm.st.state.getTimeIntoSlotMs config =
      .ok (lm.st.state.timeMs - start) := by
    simp [Store.getTimeIntoSlotMs, nowOk, startOk, Except.mapError, bind, Except.bind,
      pure, Except.pure]
  have le := getTimeIntoSlotMs_le genesis forward nowOk current intoBefore into
  -- Before the block, the head is its parent and nothing is boosted.
  obtain ⟨⟨head, dependent, headOk, headDependent, parentDependent⟩, unboosted⟩ :=
    headed m (by omega) lm isKnownBefore new nowOk
  obtain ⟨parent, parentFound⟩ := Store.exists_of_getShufflingDependentRoot parentDependent
  have below := lower (m + 1) (by omega) l₁ isKnownHeld blockRoot sb.message parent
    (by rw [blocks, getElem?_insert_root]; simp)
    (moved.blocks_of_found parentFound)
  simp only [Store.onBlock, hashed, new', bind, Except.bind, Except.mapError, ↓reduceIte,
    Bool.false_eq_true] at step
  have boost := Store.addBlock_proposerBoostRoot unboosted nowOk intoBefore dueOk
    (UInt64.lt_of_le_of_lt le early) headOk headDependent parentDependent new parentFound below
    step
  -- The boost stays while the clock stays in the slot.
  rw [proposerBoostRoot_of_le_direct x (show m + 1 ≤ n by omega) isKnownHeld isKnownLater
    (boost ▸ nonzero) (clock.getCurrentSlot ▸ nowOk) stays, boost]

end ForkChoice

/-! ## Validators that also run the fast confirmation rule -/

section Confirming

variable {config : Config} {checks : SignatureChecks} {sources : BlockSources preset fork}
  {genesisTimeMs : UInt64} {anchorState : BeaconState preset fork}
  {anchorBlock : BeaconBlock preset fork} {assignment : Assignment preset}
  {initial : ValidatorIndex → ConfirmingState preset fork}

/-- A property of the state of each validator holds on every run of the protocol.

It holds in every configuration, of each validator whose state is known, in memory and on disk.

Its case of a run gives the result of the run, which another theorem splits into four cases. -/
theorem confirmingInduction_direct
    (x : Framework.RealStsMulticastMultisetLog.Exec
      (confirmingNode config checks sources genesisTimeMs anchorState anchorBlock assignment
        initial))
    {I : ValidatorIndex → ConfirmingState preset fork → Prop}
    -- The property holds of the start states.
    (start : ∀ v, I v (initial v))
    -- Every move of a store of the fork choice keeps it.
    (handles : ∀ v, ∀ time view s after, I v s →
      Handles config checks sources time view s.store after → I v ⟨after, s.fcr, s.lastSlot⟩)
    -- Every run of the rule keeps it, given the conditions of an honest run.
    (confirms : ∀ v, ∀ time view s slot fcr optimistic, I v s →
      IsSlotStart config genesisTimeMs slot time → (∀ last, s.lastSlot = some last → last < slot) →
      s.store.genesisTimeMs = genesisTimeMs → UpToDate config checks sources time view s.store →
      s.store.getCurrentSlot config = .ok slot →
      s.store.onFastConfirmation config optimistic s.fcr = .ok fcr → I v ⟨s.store, fcr, some slot⟩)
    (n : ℕ) : ∀ v l, (x.cfg n).nodes v = some l → I v l.st.state ∧ I v l.disk.state :=
  state_invariant start (fun v time view s _ holds moved => by
    cases moved with
    | handles handled => exact handles v time view s _ holds handled
    | confirms slotStart fresh genesis upToDate current confirmed =>
      exact confirms v time view s _ _ _ holds slotStart fresh genesis upToDate current
        confirmed) x n

end Confirming

/-! ## Honest validators that run the fork choice and vote, from the anchor store -/

section Honest

variable {config : Config} {checks : SignatureChecks} {sources : BlockSources preset fork}
  {anchorState : BeaconState preset fork} {anchorBlock : BeaconBlock preset fork}
  {assignment : Assignment preset} {genesisTimeMs : UInt64} {anchor : Store preset fork}

/-- A cached target state has a lookahead origin with the fixed checks of the protocol. -/
theorem checkpointStates_fixedChecks_direct
    (x : Framework.RealStsMulticastMultisetLog.Exec
      (honestNode config checks sources anchorState anchorBlock assignment genesisTimeMs anchor))
    (anchored : getForkchoiceStore config anchorState anchorBlock = .ok anchor)
    {u : ValidatorIndex} {n : ℕ} {l : Framework.RealStsMulticastMultisetLog.Local _ _ _}
    (isKnown : (x.cfg n).nodes u = some l) {target : Checkpoint} {state : BeaconState preset fork}
    (found : l.st.state.checkpointStates[target]? = some state) :
    ∃ base slot, l.st.state.blockStates[target.root]? = some base ∧
      computeStartSlotAtEpoch preset target.epoch = .ok slot ∧
      lookaheadState config checks base slot = .ok state := by
  have forward := (forwardReachableWith_direct x
    (fun _ => Store.ForwardReachableWith.anchor anchored) n u l isKnown).1
  obtain ⟨base, slot, stored, boundary, cases⟩ := forward.checkpointStatesFromBlocks found
  refine ⟨base, slot, stored, boundary, ?_⟩
  rcases cases with ⟨le, rfl⟩ | ⟨lt, used, rfl, computed⟩
  · simp [lookaheadState, UInt64.not_lt.mpr le, pure, Except.pure]
  · simp only [lookaheadState, lt, ↓reduceIte]
    exact mapError_ok_iff.mpr computed

/-- Newly cached target states have the same fixed-check origin as existing entries. -/
theorem targetState_fixedChecks_direct
    (x : Framework.RealStsMulticastMultisetLog.Exec
      (honestNode config checks sources anchorState anchorBlock assignment genesisTimeMs anchor))
    (anchored : getForkchoiceStore config anchorState anchorBlock = .ok anchor)
    {w : ValidatorIndex} {k : ℕ} {l : Framework.RealStsMulticastMultisetLog.Local _ _ _}
    (isKnown : (x.cfg k).nodes w = some l) {target : Checkpoint}
    {withTarget : Store preset fork} {state : BeaconState preset fork}
    (stored : l.st.state.storeTargetCheckpointState config checks target = .ok withTarget)
    (read : withTarget.checkpointState target = .ok state) :
    ∃ base slot, l.st.state.blockStates[target.root]? = some base ∧
      computeStartSlotAtEpoch preset target.epoch = .ok slot ∧
      lookaheadState config checks base slot = .ok state := by
  unfold Store.storeTargetCheckpointState at stored
  split at stored
  · simp only [pure, Except.pure, Except.ok.injEq] at stored
    subst withTarget
    exact checkpointStates_fixedChecks_direct x anchored isKnown
      (Store.checkpointState_ok_iff.mp read)
  · simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq] at stored
    obtain ⟨computed, computedOk, rfl⟩ := stored
    have eq : computed = state := by simpa using Store.checkpointState_ok_iff.mp read
    subst computed
    unfold Store.computeCheckpointState Store.blockStateAtEpoch at computedOk
    simp only [bind_ok_iff] at computedOk
    obtain ⟨base, held, slot, boundary, computedOk⟩ := computedOk
    exact ⟨base, slot, Store.blockState_ok_iff.mp held, mapError_ok_iff.mp boundary,
      by simpa only [lookaheadState] using computedOk⟩

/-- A store with no other block of a slot has no boost in that slot before it holds the block.

It holds no block of the slot at a later step where its state is known, save at the root. -/
theorem proposerBoostRoot_eq_zero_of_unique_direct
    (x : Framework.RealStsMulticastMultisetLog.Exec
      (honestNode config checks sources anchorState anchorBlock assignment genesisTimeMs anchor))
    {root : Root} {slot : Slot} {m k : ℕ} {u : ValidatorIndex} (le : m ≤ k)
    {l l' : Framework.RealStsMulticastMultisetLog.Local _ _ _}
    (isKnown : (x.cfg m).nodes u = some l) (isKnownLater : (x.cfg k).nodes u = some l')
    (forward : Store.ForwardReachable config anchorState anchorBlock l.st.state)
    (unique : ∀ other block, l'.st.state.blocks[other]? = some block →
      block.slot = slot → other = root)
    (absent : l.st.state.blocks[root]? = none)
    (current : l.st.state.getCurrentSlot config = .ok slot) :
    l.st.state.proposerBoostRoot = Vector.replicate 32 0 := by
  by_contra boosted
  -- A boost names a held block of the slot, which the store still holds later.
  obtain ⟨block, found, inSlot⟩ := forward.proposerBoostRoot_current boosted
  rw [current, Except.ok.injEq] at inSlot
  have same := unique _ block (blocks_of_le_direct x le isKnown isKnownLater found) inSlot.symm
  -- So the boost is the block itself, which the store does not hold yet.
  rw [same, absent] at found
  cases found

/-- The target block of the current target of a reachable store has a stored state. -/
theorem exists_blockState_of_currentTarget_direct
    (x : Framework.RealStsMulticastMultisetLog.Exec
      (honestNode config checks sources anchorState anchorBlock assignment genesisTimeMs anchor))
    {u : ValidatorIndex} {n : ℕ} {l : Framework.RealStsMulticastMultisetLog.Local _ _ _}
    (_isKnown : (x.cfg n).nodes u = some l) {head : Root} {target : Checkpoint}
    (reachable : Store.Reachable config anchorState anchorBlock l.st.state)
    (targetOk : l.st.state.getCurrentTarget config head = .ok target) :
    ∃ anc : BeaconState preset fork, l.st.state.blockStates[target.root]? = some anc := by
  obtain ⟨epoch, checkpoint, _, read, rfl⟩ := Store.getCurrentTarget_eq_ok_iff.mp targetOk
  obtain ⟨_, block, _, held, _, _⟩ := Store.isAncestor_of_getCheckpointBlock read
  obtain ⟨anc, stored, _⟩ := reachable.blockStatesFromParents held
  exact ⟨anc, stored⟩

/-- A root that a receiver keeps viable is held with the caller's block, or the stores collide.

A viable root is in the filtered tree, or below the justified block of the tree.

The caller's store and the receiver's are taken at steps where their states are known. -/
theorem known_or_collision_of_viable_direct
    (x : Framework.RealStsMulticastMultisetLog.Exec
      (honestNode config checks sources anchorState anchorBlock assignment genesisTimeMs anchor))
    (anchored : getForkchoiceStore config anchorState anchorBlock = .ok anchor)
    {u w : ValidatorIndex} {n k : ℕ} {l lw : Framework.RealStsMulticastMultisetLog.Local _ _ _}
    (callerKnown : (x.cfg n).nodes u = some l) (receiverKnown : (x.cfg k).nodes w = some lw)
    {root : Root} {block : BeaconBlock preset fork} {nodes : List ForkChoiceNode}
    (callerHeld : l.st.state.blocks[root]? = some block)
    (tree : lw.st.state.getFilteredNodeTree config = .ok nodes)
    (route : lw.st.state.isAncestor
        ⟨lw.st.state.justifiedCheckpoint.root, .pending⟩ ⟨root, .pending⟩ = .ok true ∨
      (⟨root, .pending⟩ : ForkChoiceNode) ∈ nodes) :
    lw.st.state.blocks[root]? = some block ∨
      ∃ r evidence, Store.findBlockCollision l.st.state lw.st.state [r] = some evidence := by
  have reached := reachable_direct x (fun _ => Store.Reachable.anchor anchored)
  -- In both cases some receiver node descends from the root.
  have descends : ∃ node, lw.st.state.isAncestor node ⟨root, .pending⟩ = .ok true := by
    rcases route with below | inTree
    · exact ⟨_, below⟩
    obtain ⟨-, ⟨held, found⟩, -⟩ := Store.filterNodeTree_mem tree _ inTree
    exact ⟨_, Store.isAncestor_self (node := ⟨root, .pending⟩) found⟩
  obtain ⟨node, descends⟩ := descends
  rcases parent_read_or_collision (reached n u l callerKnown).1 (reached k w lw receiverKnown).1
      callerHeld descends with held | ⟨left, right, searched, -⟩
  · exact .inl held
  · exact .inr ⟨root, _, searched⟩

/-- A known store's clock reads above a held block whose slot is positive.

The store's current slot is at or above the block's slot, so its previous slot is checked. -/
theorem receiver_clock_reads_direct
    (x : Framework.RealStsMulticastMultisetLog.Exec
      (honestNode config checks sources anchorState anchorBlock assignment genesisTimeMs anchor))
    (anchored : getForkchoiceStore config anchorState anchorBlock = .ok anchor)
    (anchorSlot : anchorBlock.slot = anchorState.slot)
    (slots : 0 < config.SLOT_DURATION_MS) {w : ValidatorIndex} (k : ℕ)
    {l : Framework.RealStsMulticastMultisetLog.Local _ _ _} (isKnown : (x.cfg k).nodes w = some l)
    {root : Root} {block : BeaconBlock preset fork}
    (known : l.st.state.blocks[root]? = some block) (positive : 0 < block.slot.toNat) :
    ∃ current epoch last, l.st.state.getCurrentSlot config = .ok current ∧
      l.st.state.getCurrentStoreEpoch config = .ok epoch ∧
      subChecked current 1 = .ok last ∧ block.slot ≤ current := by
  have forward := (forwardReachable_direct x
    (fun _ => Store.ForwardReachable.anchor anchored) k w l isKnown).1
  obtain ⟨current, currentOk, blocks, _⟩ :=
    forward.slots_le_current slots (UInt64.le_of_eq anchorSlot)
  have above := blocks root block known
  have epochOk : l.st.state.getCurrentStoreEpoch config =
      .ok (computeEpochAtSlot preset current) := by
    simp [Store.getCurrentStoreEpoch, currentOk, bind, Except.bind, pure, Except.pure]
  have lastOk : subChecked current 1 = .ok (current - 1) := by
    apply subChecked_ok_iff.mpr
    have := UInt64.le_iff_toNat_le.mp above
    refine ⟨UInt64.le_iff_toNat_le.mpr (by simp only [UInt64.toNat_one]; omega), ?_⟩
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr
      (by simp only [UInt64.toNat_one]; omega))]
  exact ⟨current, _, _, currentOk, epochOk, lastOk, above⟩

/-- A window at the justified root has successful registry reads in its actual cached state.

The cached state may process empty slots beyond the block at that root. -/
theorem registry_of_justified_window_direct
    (x : Framework.RealStsMulticastMultisetLog.Exec
      (honestNode config checks sources anchorState anchorBlock assignment genesisTimeMs anchor))
    (anchorStore : getForkchoiceStore config anchorState anchorBlock = .ok anchor)
    {u : ValidatorIndex} {n : Nat} {l : Framework.RealStsMulticastMultisetLog.Local _ _ _}
    (isKnown : (x.cfg n).nodes u = some l) (heldWithin : HeldRegistriesWithinLimit l.st.state)
    {head : ForkChoiceNode} {state : BeaconState preset fork}
    {first finish : Slot} {members : Std.TreeSet ValidatorIndex}
    (same : head.root = l.st.state.justifiedCheckpoint.root)
    (cached : l.st.state.checkpointState l.st.state.justifiedCheckpoint = .ok state)
    (window : l.st.state.getCommitteesBetweenSlots head.root first finish = .ok members) :
    ∀ v ∈ members, ∃ validator, validatorAt state v = .ok validator := by
  obtain ⟨base, start, baseFound, _, advanced⟩ :=
    checkpointStates_fixedChecks_direct x anchorStore isKnown
      (Store.checkpointState_ok_iff.mp cached)
  have held : l.st.state.blockState head.root = .ok base :=
    Store.blockState_ok_iff.mpr (same ▸ baseFound)
  intro v member
  obtain ⟨epoch, active⟩ := active_of_committeeWindow (heldWithin _ _ (same ▸ baseFound)) held
    window v member
  obtain ⟨validator, found⟩ := registry_of_runKept (runKept_lookahead advanced) active
  exact ⟨validator, validatorAt_ok_iff.mpr found⟩

/-- Genesis finality supplies the actual head and cache walks through the anchor. -/
theorem registry_of_genesis_window_direct
    (x : Framework.RealStsMulticastMultisetLog.Exec
      (honestNode config checks sources anchorState anchorBlock assignment genesisTimeMs anchor))
    (anchorStore : getForkchoiceStore config anchorState anchorBlock = .ok anchor)
    (anchorInvariant : Invariant anchorState) (anchorSlot : anchorBlock.slot = anchorState.slot)
    (boundary : isStartSlotAtEpoch preset anchorBlock.slot = .ok true)
    (positive : 0 < preset.SLOTS_PER_EPOCH)
    {u : ValidatorIndex} {n : Nat} {l : Framework.RealStsMulticastMultisetLog.Local _ _ _}
    (isKnown : (x.cfg n).nodes u = some l) (heldWithin : HeldRegistriesWithinLimit l.st.state)
    {head : ForkChoiceNode} {headBlock : BeaconBlock preset fork}
    {headState state : BeaconState preset fork} {first last : Slot}
    {members : Std.TreeSet ValidatorIndex}
    (genesis : l.st.state.finalizedCheckpoint.epoch = GENESIS_EPOCH)
    (unknown : l.st.state.blocks[anchorBlock.parentRoot]? = none)
    (headFound : l.st.state.blocks[head.root]? = some headBlock)
    (headStateFound : l.st.state.blockStates[head.root]? = some headState)
    (cached : l.st.state.checkpointState l.st.state.justifiedCheckpoint = .ok state)
    (window : l.st.state.getCommitteesBetweenSlots head.root first last = .ok members) :
    ∀ v ∈ members, ∃ validator, validatorAt state v = .ok validator := by
  have reached := (forwardReachableWith_direct x
    (fun _ => Store.ForwardReachableWith.anchor anchorStore) n u l isKnown).1
  have atAnchor : l.st.state.finalizedCheckpoint.epoch ≤ getCurrentEpoch anchorState := by
    rw [genesis]
    exact UInt64.zero_le
  obtain ⟨epochEq, hashed⟩ := reached.reachable.finalized_eq_anchor_of_epoch_le atAnchor
  obtain ⟨base, target, baseFound, _, advanced⟩ :=
    checkpointStates_fixedChecks_direct x anchorStore isKnown
      (Store.checkpointState_ok_iff.mp cached)
  obtain ⟨block, found⟩ := reached.reachable.known_of_blockState baseFound
  have startOk : computeStartSlotAtEpoch preset l.st.state.finalizedCheckpoint.epoch = .ok 0 := by
    simp [genesis, GENESIS_EPOCH, computeStartSlotAtEpoch, mulChecked]
  have walk := reached.reachable.getCheckpointBlock_anchor anchorSlot boundary unknown found hashed
  have headWalk := reached.reachable.getCheckpointBlock_anchor anchorSlot boundary unknown
    headFound hashed
  rw [← epochEq] at walk headWalk
  have inside := registry_of_honest_block reached anchorInvariant
    (UInt64.le_of_eq anchorSlot) positive startOk walk found
    UInt64.zero_le baseFound advanced headWalk headFound headStateFound
    UInt64.zero_le (by rw [genesis]; decide)
  intro v member
  obtain ⟨epoch, active⟩ := active_of_committeeWindow (heldWithin _ _ headStateFound)
    (Store.blockState_ok_iff.mpr headStateFound) window v member
  obtain ⟨validator, found⟩ := inside epoch v.toNat active
  exact ⟨validator, validatorAt_ok_iff.mpr found⟩

/-- A nonidentity head supplies registry containment through its realized finalized boundary.

A head at the finalized root uses prefix growth, even when its block precedes the boundary. -/
theorem registry_of_nongenesis_window_direct
    (x : Framework.RealStsMulticastMultisetLog.Exec
      (honestNode config checks sources anchorState anchorBlock assignment genesisTimeMs anchor))
    (anchorStore : getForkchoiceStore config anchorState anchorBlock = .ok anchor)
    (anchorInvariant : Invariant anchorState) (anchorSlot : anchorBlock.slot = anchorState.slot)
    (positive : 0 < preset.SLOTS_PER_EPOCH)
    {u : ValidatorIndex} {n : Nat} {l : Framework.RealStsMulticastMultisetLog.Local _ _ _}
    (isKnown : (x.cfg n).nodes u = some l) (heldWithin : HeldRegistriesWithinLimit l.st.state)
    (walk : l.st.state.getCheckpointBlock l.st.state.justifiedCheckpoint.root
      l.st.state.finalizedCheckpoint.epoch = .ok l.st.state.finalizedCheckpoint.root)
    {head : ForkChoiceNode} {headState state : BeaconState preset fork}
    {first last : Slot} {members : Std.TreeSet ValidatorIndex}
    (headRead : l.st.state.getHead config = .ok head)
    (different : head.root ≠ l.st.state.justifiedCheckpoint.root)
    (notGenesis : l.st.state.finalizedCheckpoint.epoch ≠ GENESIS_EPOCH)
    (headStateFound : l.st.state.blockStates[head.root]? = some headState)
    {parent : BeaconBlock preset fork} {parentRoot : Root}
    (parentFound : l.st.state.blocks[parentRoot]? = some parent)
    (unknown : l.st.state.blocks[anchorBlock.parentRoot]? = none)
    (parentNext : addChecked parent.slot 1 = .ok first)
    (cached : l.st.state.checkpointState l.st.state.justifiedCheckpoint = .ok state)
    (window : l.st.state.getCommitteesBetweenSlots head.root first last = .ok members) :
    ∀ v ∈ members, ∃ validator, validatorAt state v = .ok validator := by
  have reached := (forwardReachableWith_direct x
    (fun _ => Store.ForwardReachableWith.anchor anchorStore) n u l isKnown).1
  have viable : l.st.state.isViableLeaf config head = .ok true := by
    rcases Store.getHead_viable headRead with viable | ⟨_, same⟩
    · exact viable
    · exact False.elim (different (congrArg ForkChoiceNode.root same))
  have headWalk := (Store.isViableLeaf_finalized viable).resolve_left notGenesis
  obtain ⟨headBlock, headFound⟩ := reached.reachable.known_of_blockState headStateFound
  obtain ⟨base, target, baseFound, targetOk, advanced⟩ :=
    checkpointStates_fixedChecks_direct x anchorStore isKnown
      (Store.checkpointState_ok_iff.mp cached)
  obtain ⟨block, found⟩ := reached.reachable.known_of_blockState baseFound
  have ordered := reached.reachable.finalized_le_justified anchorInvariant
  obtain ⟨start, boundaryBlock, startOk, boundaryFound, _, _⟩ :=
    Store.isAncestor_of_getCheckpointBlock walk
  obtain ⟨boundaryBase, boundaryBaseFound, _, _⟩ :=
    reached.reachable.blockStatesFromParents boundaryFound
  have bound : start ≤ max block.slot target := by
    have le := Nat.mul_le_mul_right preset.SLOTS_PER_EPOCH.toNat
      (UInt64.le_iff_toNat_le.mp ordered)
    rw [← (computeStartSlotAtEpoch_ok_iff.mp startOk).2,
      ← (computeStartSlotAtEpoch_ok_iff.mp targetOk).2] at le
    rw [UInt64.le_iff_toNat_le, UInt64.toNat_max]
    exact Nat.le_trans le (Nat.le_max_right _ _)
  by_cases same : head.root = l.st.state.finalizedCheckpoint.root
  · rw [same, boundaryBaseFound, Option.some.injEq] at headStateFound
    subst headState
    obtain ⟨boundaryState, boundaryRun, run⟩ := relation_of_checkpoint_lookahead
      RunKept RunKept.refl (fun one two => one.trans two)
      (fun ok => runKept_stateTransition ok)
      (fun slotsOk le ok => runKept_of_processSlots_of_stateTransition slotsOk le ok)
      (fun ok => runKept_processSlots ok) (UInt64.le_of_eq anchorSlot) reached walk found
      startOk bound boundaryBaseFound baseFound advanced
    intro v member
    obtain ⟨epoch, active⟩ := active_of_committeeWindow
      (heldWithin _ _ (same ▸ boundaryBaseFound))
      (Store.blockState_ok_iff.mpr (same ▸ boundaryBaseFound)) window v member
    obtain ⟨validator, held⟩ := registry_of_runKept
      ((runKept_lookahead boundaryRun).trans run) active
    exact ⟨validator, validatorAt_ok_iff.mpr held⟩
  have headBound : start ≤ headBlock.slot := by
    by_contra below
    apply same
    simpa [Store.getCheckpointBlock, startOk, Except.mapError,
      Store.getAncestor_of_le (node := ⟨head.root, .pending⟩) headFound
        (UInt64.le_of_lt (UInt64.not_le.mp below)), bind, Except.bind,
      pure, Except.pure] using headWalk
  have finite := finalized_finite_of_anchor reached.reachable anchorInvariant
    (anchor_finite_of_parentNext reached.reachable anchorSlot parentFound unknown parentNext)
  have inside := registry_of_honest_block reached anchorInvariant
    (UInt64.le_of_eq anchorSlot) positive startOk walk found
    bound baseFound advanced headWalk headFound headStateFound headBound finite
  intro v member
  obtain ⟨epoch, active⟩ := active_of_committeeWindow (heldWithin _ _ headStateFound)
    (Store.blockState_ok_iff.mpr headStateFound) window v member
  obtain ⟨validator, held⟩ := inside epoch v.toNat active
  exact ⟨validator, validatorAt_ok_iff.mpr held⟩

/-- The actual head selects identity, genesis or finalized-prefix registry transport. -/
theorem registry_of_head_window_direct
    (x : Framework.RealStsMulticastMultisetLog.Exec
      (honestNode config checks sources anchorState anchorBlock assignment genesisTimeMs anchor))
    (anchorStore : getForkchoiceStore config anchorState anchorBlock = .ok anchor)
    (anchorInvariant : Invariant anchorState) (anchorSlot : anchorBlock.slot = anchorState.slot)
    (boundary : isStartSlotAtEpoch preset anchorBlock.slot = .ok true)
    (positive : 0 < preset.SLOTS_PER_EPOCH)
    {u : ValidatorIndex} {n : Nat} {l : Framework.RealStsMulticastMultisetLog.Local _ _ _}
    (isKnown : (x.cfg n).nodes u = some l) (heldWithin : HeldRegistriesWithinLimit l.st.state)
    (walk : l.st.state.getCheckpointBlock l.st.state.justifiedCheckpoint.root
      l.st.state.finalizedCheckpoint.epoch = .ok l.st.state.finalizedCheckpoint.root)
    {head : ForkChoiceNode} {state : BeaconState preset fork}
    {first last : Slot} {members : Std.TreeSet ValidatorIndex}
    {parent : BeaconBlock preset fork} {parentRoot : Root}
    (parentFound : l.st.state.blocks[parentRoot]? = some parent)
    (unknown : l.st.state.blocks[anchorBlock.parentRoot]? = none)
    (parentNext : addChecked parent.slot 1 = .ok first)
    (headRead : l.st.state.getHead config = .ok head)
    (cached : l.st.state.checkpointState l.st.state.justifiedCheckpoint = .ok state)
    (window : l.st.state.getCommitteesBetweenSlots head.root first last = .ok members) :
    ∀ v ∈ members, ∃ validator, validatorAt state v = .ok validator := by
  by_cases same : head.root = l.st.state.justifiedCheckpoint.root
  · exact registry_of_justified_window_direct x anchorStore isKnown heldWithin same cached window
  have reached := (forwardReachableWith_direct x
    (fun _ => Store.ForwardReachableWith.anchor anchorStore) n u l isKnown).1
  obtain ⟨base, _, baseFound, _, _⟩ := checkpointStates_fixedChecks_direct x anchorStore isKnown
    (Store.checkpointState_ok_iff.mp cached)
  obtain ⟨justified, justifiedFound⟩ := reached.reachable.known_of_blockState baseFound
  obtain ⟨headBlock, headFound, _⟩ := Store.slot_le_of_isAncestor justifiedFound
    (Store.isAncestor_getHead headRead)
  obtain ⟨headState, headStateFound, _, _⟩ := reached.reachable.blockStatesFromParents headFound
  by_cases genesis : l.st.state.finalizedCheckpoint.epoch = GENESIS_EPOCH
  · exact registry_of_genesis_window_direct x anchorStore anchorInvariant anchorSlot boundary
      positive isKnown heldWithin genesis unknown headFound headStateFound cached window
  exact registry_of_nongenesis_window_direct x anchorStore anchorInvariant anchorSlot positive
    isKnown heldWithin walk headRead same genesis headStateFound parentFound unknown parentNext
    cached window

/-- Held-state flags suffice for a cached checkpoint through its fixed-check lookahead origin.

The validators whose flags are read are those whose states are known at that step. -/
theorem notSlashed_checkpointState_direct
    (x : Framework.RealStsMulticastMultisetLog.Exec
      (honestNode config checks sources anchorState anchorBlock assignment genesisTimeMs anchor))
    (anchorStore : getForkchoiceStore config anchorState anchorBlock = .ok anchor)
    {u : ValidatorIndex} {n : ℕ} {l : Framework.RealStsMulticastMultisetLog.Local _ _ _}
    (isKnown : (x.cfg n).nodes u = some l)
    (flags : ∀ (root : Root) (base : BeaconState preset fork),
      l.st.state.blockStates[root]? = some base →
      ∀ v, (x.cfg n).nodes v ≠ none → (slashedFlagAt base v.toNat).getD false = false)
    {checkpoint : Checkpoint} {state : BeaconState preset fork}
    (read : l.st.state.checkpointState checkpoint = .ok state) :
    ∀ v, (x.cfg n).nodes v ≠ none → (slashedFlagAt state v.toNat).getD false = false := by
  obtain ⟨base, slot, stored, _, advanced⟩ :=
    checkpointStates_fixedChecks_direct x anchorStore isKnown
      (Store.checkpointState_ok_iff.mp read)
  intro v member
  exact (notSlashed_lookahead advanced v).mpr (flags checkpoint.root base stored v member)

/-- A store keeps the state of each checkpoint at every later step where its state is known. -/
theorem checkpointStates_of_le_direct
    (x : Framework.RealStsMulticastMultisetLog.Exec
      (honestNode config checks sources anchorState anchorBlock assignment genesisTimeMs anchor))
    (w : ValidatorIndex) {n k : ℕ} (later : n ≤ k)
    {l l' : Framework.RealStsMulticastMultisetLog.Local _ _ _}
    (isKnown : (x.cfg n).nodes w = some l) (isKnownLater : (x.cfg k).nodes w = some l')
    {checkpoint : Checkpoint} {state : BeaconState preset fork}
    (found : l.st.state.checkpointStates[checkpoint]? = some state) :
    l'.st.state.checkpointStates[checkpoint]? = some state :=
  of_le_of_handles x later isKnown isKnownLater found
    fun _ _ _ _ held moved => moved.checkpointStates_of_found held

/-- A justified checkpoint no later than the anchor's is the anchor's, whose state stays held. -/
theorem justifiedState_of_anchor_direct
    (x : Framework.RealStsMulticastMultisetLog.Exec
      (honestNode config checks sources anchorState anchorBlock assignment genesisTimeMs anchor))
    (anchored : getForkchoiceStore config anchorState anchorBlock = .ok anchor)
    {w : ValidatorIndex} (k : ℕ) {l : Framework.RealStsMulticastMultisetLog.Local _ _ _}
    (isKnown : (x.cfg k).nodes w = some l)
    (early : l.st.state.justifiedCheckpoint.epoch ≤ anchor.justifiedCheckpoint.epoch) :
    ∃ state, l.st.state.checkpointState l.st.state.justifiedCheckpoint = .ok state := by
  -- The validator came online from the anchor store.
  obtain ⟨m, le, l₀, isKnownFirst, initial⟩ := exists_start_of_nodes x k w l isKnown
  -- The justified checkpoint only moves to a later epoch, so it is still the anchor's.
  have same : l.st.state.justifiedCheckpoint = anchor.justifiedCheckpoint := by
    have advances := (checkpointsAdvance_of_le_direct x w le isKnownFirst isKnown).1
    rw [initial] at advances
    rcases advances with same | later
    · exact same
    · exact absurd early (UInt64.not_le.mpr later)
  obtain ⟨anchorRoot, hashed, -, -, justified, -⟩ := getForkchoiceStore_anchor anchored
  obtain ⟨anchorRoot', hashed', states⟩ := getForkchoiceStore_checkpointStates anchored
  rw [hashed, Except.ok.injEq] at hashed'
  subst hashed'
  have held : anchor.checkpointStates[anchor.justifiedCheckpoint]? = some anchorState := by
    rw [states, justified]
    simp
  refine ⟨anchorState, ?_⟩
  have kept := checkpointStates_of_le_direct x w le isKnownFirst isKnown
    (checkpoint := anchor.justifiedCheckpoint) (by rw [initial]; exact held)
  rw [same]
  simp [Store.checkpointState, kept, pure, Except.pure]

/-- A known store that holds its justified state computes its viable nodes.

It is forward reachable from the anchor, which the head computation reads too.

The epoch of the latest 64-bit time plus the history of mixes must fit in 64 bits. -/
theorem filteredTree_of_justifiedState_direct
    (x : Framework.RealStsMulticastMultisetLog.Exec
      (honestNode config checks sources anchorState anchorBlock assignment genesisTimeMs anchor))
    (anchored : getForkchoiceStore config anchorState anchorBlock = .ok anchor)
    (sound : Invariant anchorState)
    (slots : 0 < config.SLOT_DURATION_MS) (anchorSlot : anchorBlock.slot ≤ anchorState.slot)
    (anchorBoundary : isStartSlotAtEpoch preset anchorBlock.slot = .ok true)
    (seeds : (2 ^ 64 - 1) / (config.SLOT_DURATION_MS.toNat * preset.SLOTS_PER_EPOCH.toNat) +
      preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat < 2 ^ 64)
    (history : 2 ≤ preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    {w : ValidatorIndex} (k : ℕ) {l : Framework.RealStsMulticastMultisetLog.Local _ _ _}
    (isKnown : (x.cfg k).nodes w = some l)
    (unknown : l.st.state.blocks[anchorBlock.parentRoot]? = none)
    {state : BeaconState preset fork}
    (stateOk : l.st.state.checkpointState l.st.state.justifiedCheckpoint = .ok state) :
    Store.ForwardReachable config anchorState anchorBlock l.st.state ∧
      ∃ nodes, l.st.state.getFilteredNodeTree config = .ok nodes := by
  have reached := (forwardReachableWith_direct x
    (fun _ => Store.ForwardReachableWith.anchor anchored) k w l isKnown).1
  have forward := reached.forwardReachable
  -- The justified block is held, as the store holds the justified state.
  obtain ⟨base, -, baseFound, -⟩ :=
    reached.checkpointStatesFromBlocks (Store.checkpointState_ok_iff.mp stateOk)
  exact ⟨forward, getFilteredNodeTree_exists forward sound slots anchorSlot anchorBoundary unknown
    seeds history (forward.reachable.known_of_blockState baseFound)⟩

/-- Each held block reads, on its own chain, a finalized checkpoint its store held earlier.

That checkpoint is at the finalized epoch of the block's state or later.

The earlier store is at a step where the validator's state is known.

The store must stay reachable from the anchor at the steps where it is known. -/
theorem heldFinalized_read_direct
    (x : Framework.RealStsMulticastMultisetLog.Exec
      (honestNode config checks sources anchorState anchorBlock assignment genesisTimeMs anchor))
    (anchored : getForkchoiceStore config anchorState anchorBlock = .ok anchor)
    (sound : Invariant anchorState) (anchorSlot : anchorBlock.slot = anchorState.slot)
    (boundary : isStartSlotAtEpoch preset anchorBlock.slot = .ok true)
    (positive : 0 < preset.SLOTS_PER_EPOCH.toNat)
    (window : 2 * preset.SLOTS_PER_EPOCH.toNat ≤ preset.SLOTS_PER_HISTORICAL_ROOT.toNat)
    (nonzero : Serialization.Ssz.SszType.hashTreeRoot anchorState ≠ .ok (Vector.replicate 32 0))
    {w : ValidatorIndex}
    (reachable : ∀ i li, (x.cfg i).nodes w = some li →
      Store.Reachable config anchorState anchorBlock li.st.state)
    (n : ℕ) {l : Framework.RealStsMulticastMultisetLog.Local _ _ _}
    (isKnown : (x.cfg n).nodes w = some l)
    (unknown : ∀ k ≤ n, ∀ lk, (x.cfg k).nodes w = some lk →
      lk.st.state.blocks[anchorBlock.parentRoot]? = none)
    {root : Root} {state : BeaconState preset fork}
    (held : l.st.state.blockStates[root]? = some state) :
    ∃ i ≤ n, ∃ li, (x.cfg i).nodes w = some li ∧
      li.st.state.getCheckpointBlock root li.st.state.finalizedCheckpoint.epoch =
        .ok li.st.state.finalizedCheckpoint.root ∧
      state.finalizedCheckpoint.epoch ≤ li.st.state.finalizedCheckpoint.epoch := by
  -- The validator came online from the anchor store, and its state is known from then on.
  obtain ⟨first, firstLe, l₀, isKnownFirst, initial⟩ := exists_start_of_nodes x n w l isKnown
  suffices reads : ∀ i, first ≤ i → i ≤ n → ∀ li, (x.cfg i).nodes w = some li →
      ∀ {root : Root} {state : BeaconState preset fork},
        li.st.state.blockStates[root]? = some state →
        ∃ j ≤ i, ∃ lj, (x.cfg j).nodes w = some lj ∧
          lj.st.state.getCheckpointBlock root lj.st.state.finalizedCheckpoint.epoch =
            .ok lj.st.state.finalizedCheckpoint.root ∧
          state.finalizedCheckpoint.epoch ≤ lj.st.state.finalizedCheckpoint.epoch from
    reads n firstLe le_rfl l isKnown held
  intro i low
  induction i, low using Nat.le_induction with
  | base =>
    intro _ li isKnownAt root state held
    rw [isKnownFirst, Option.some.injEq] at isKnownAt
    subst isKnownAt
    have reached := reachable first l₀ isKnownFirst
    refine ⟨first, le_rfl, l₀, isKnownFirst, ?_, (reached.ordered_finalized sound).2 held⟩
    -- The anchor store's finalized checkpoint is at the anchor's epoch.
    refine finalized_read_of_held reached sound anchorSlot boundary
      (unknown first firstLe l₀ isKnownFirst) positive window nonzero held
      fun later => absurd later ?_
    obtain ⟨anchorRoot, -, -, -, -, finalized, -⟩ := getForkchoiceStore_anchor anchored
    rw [initial, finalized]
    exact UInt64.lt_irrefl _
  | succ i low ih =>
    intro bound l₁ isKnownNext root state held
    obtain ⟨li, isKnownAt⟩ := Option.ne_none_iff_exists'.mp
      (nodes_ne_none_between x (q := w) (n := n) low (by omega) (by simp [isKnownFirst])
        (by simp [isKnown]))
    by_cases old : li.st.state.blockStates[root]? = some state
    · obtain ⟨j, le, rest⟩ := ih (by omega) li isKnownAt old
      exact ⟨j, Nat.le_succ_of_le le, rest⟩
    refine ⟨i + 1, Nat.le_refl _, l₁, isKnownNext, ?_,
      ((reachable (i + 1) l₁ isKnownNext).ordered_finalized sound).2 held⟩
    have reached := reachable (i + 1) l₁ isKnownNext
    have keep {s t : Store preset fork} (states : t.blockStates = s.blockStates)
        (before : s = li.st.state) (after : t = l₁.st.state) : False := by
      subst s t
      exact old (states ▸ held)
    rcases state_eq_or_moves x isKnownAt isKnownNext with same | ⟨_, _, moved⟩
    · exact absurd (same ▸ held) old
    change Handles config checks sources _ _ _ _ at moved
    cases moved with
    | tick _ _ a => exact (keep (Store.onTick_frame a).2.2.2 rfl rfl).elim
    | blockAttestation _ _ _ _ a => exact (keep (Store.onAttestation_frame a).2.2.1 rfl rfl).elim
    | blockAttesterSlashing _ _ _ _ a =>
      exact (keep (Store.onAttesterSlashing_frame a).2.2.1 rfl rfl).elim
    | attestation _ a => exact (keep (Store.onAttestation_frame a).2.2.1 rfl rfl).elim
    | attesterSlashing _ a => exact (keep (Store.onAttesterSlashing_frame a).2.2.1 rfl rfl).elim
    | payloadAttestation _ a =>
      exact (keep (Store.onPayloadAttestationMessage_onlyPtcVotes a).frame.2.2 rfl rfl).elim
    | envelope _ a => exact (keep (Store.onExecutionPayloadEnvelope_frame a).2.2 rfl rfl).elim
    | inclusionList _ a => exact (keep (Store.onInclusionList_frame a).2.2 rfl rfl).elim
    | @block signed _ added =>
      have original := added
      rcases Store.onBlock_pulledUp added with same | ⟨blockRoot, inserted, pulled, base, now,
          hashed, fresh, blocks, states, run, -, -, baseFinalized, -, moved⟩
      · exact absurd (same ▸ held) old
      have heldAt := held
      rw [states, Std.TreeMap.getElem?_insert] at heldAt
      split at heldAt
      · rename_i same
        cases heldAt
        obtain rfl : blockRoot = root := Std.LawfulEqCmp.eq_of_compare same
        -- The new finalized checkpoint is the old one, the state's, or its pull-up's.
        have adopted : l₁.st.state.finalizedCheckpoint = base.finalizedCheckpoint ∨
            l₁.st.state.finalizedCheckpoint = pulled.finalizedCheckpoint := by
          rcases moved with ⟨-, eq⟩ | ⟨-, eq⟩ <;> rw [eq]
          · exact (Store.updateCheckpoints_finalizedCheckpoint _ _ _).imp_left
              (·.trans (by simp))
          · exact .inl (by simp)
        have own := finalized_read_of_held reached sound anchorSlot boundary
          (unknown (i + 1) bound l₁ isKnownNext) positive window nonzero held
        rcases adopted with eq | eq
        · rcases baseFinalized with kept | eq'
          · rw [eq, kept]
            obtain ⟨-, ⟨finalizedSlot, startOk, lt⟩, parentRead⟩ :=
              Store.onBlock_checks hashed fresh original
            rcases Store.onBlock_same_or_insert original with same | ⟨-, -, -, -, pre, -, preFound,
                -, -⟩
            · exact absurd (same ▸ held) old
            obtain ⟨parent, parentKnown⟩ :=
              (reachable i li isKnownAt).known_of_blockState preFound
            have grows := fun {r : Root} {b : BeaconBlock preset fork}
                (f : li.st.state.blocks[r]? = some b) =>
              Store.onBlock_blocks_of_found added f
            have found : l₁.st.state.blocks[blockRoot]? = some signed.message := by
              rw [blocks]
              simp
            have parentFound := grows parentKnown
            have parentLower := reached.parentsBelow (UInt64.le_of_eq anchorSlot)
              (unknown (i + 1) bound l₁ isKnownNext) _ _ _ found parentFound
            have unfoldRead : ∀ r, l₁.st.state.getCheckpointBlock r
                li.st.state.finalizedCheckpoint.epoch =
                  (·.root) <$> l₁.st.state.getAncestor ⟨r, .pending⟩ finalizedSlot := by
              intro r
              simp only [Store.getCheckpointBlock, startOk, Except.mapError, bind, Except.bind]
              rfl
            rw [unfoldRead, Store.getAncestor_step found (UInt64.not_le.mpr lt) parentFound
              parentLower, Store.getAncestor_root _ .pending, ← unfoldRead]
            exact Store.getCheckpointBlock_of_blocks grows parentRead
          · exact own fun _ => .inl (eq.trans eq')
        · exact own fun _ => .inr ⟨pulled, run, eq⟩
      · exact absurd heldAt old

/-- A voter for the target of the head is in the committees that the rule reads.

This holds when the block of the target is near, or when the head is in the current epoch. -/
theorem mem_window_of_target_direct
    (x : Framework.RealStsMulticastMultisetLog.Exec
      (honestNode config checks sources anchorState anchorBlock assignment genesisTimeMs anchor))
    (anchored : getForkchoiceStore config anchorState anchorBlock = .ok anchor)
    (anchorSlot : anchorBlock.slot ≤ anchorState.slot)
    (minLookahead : 1 ≤ preset.MIN_SEED_LOOKAHEAD.toNat)
    (maxLookahead : 1 ≤ preset.MAX_SEED_LOOKAHEAD.toNat)
    -- The head state must be before the mix that the seed of the epoch reads is written again.
    (ring : preset.MIN_SEED_LOOKAHEAD.toNat + 1 < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    {w : ValidatorIndex} {k : ℕ} {l : Framework.RealStsMulticastMultisetLog.Local _ _ _}
    (isKnown : (x.cfg k).nodes w = some l) {head : ForkChoiceNode}
    {slot first lastSlot : Slot} {participants : Std.TreeSet ValidatorIndex}
    {v : ValidatorIndex} {attestation : Attestation preset fork}
    (slotOk : l.st.state.getCurrentSlot config = .ok slot)
    (firstOk : computeStartSlotAtEpoch preset (computeEpochAtSlot preset slot) = .ok first)
    (lastOk : subChecked slot 1 = .ok lastSlot)
    -- The rule reads the committees of the current epoch so far, in the state of the head.
    (windowOk : l.st.state.getCommitteesBetweenSlots head.root first lastSlot = .ok participants)
    -- The target is the one of the current epoch, in the chain of the head.
    (targetOk : l.st.state.getCurrentTarget config head.root = .ok attestation.data.target)
    (origin : l.st.state.VoteOrigin config v attestation)
    -- The target state and the state of the head must agree on the committees.
    --
    -- Those are the committees of the epoch of the vote.
    --
    -- That holds in two cases.
    --
    -- The block of the target is at most one epoch before the current epoch.
    --
    -- Then the vote and the head descend from that block.
    --
    -- So the store's committee agreement applies.
    (inReach : (∀ rootBlock : BeaconBlock preset fork,
      l.st.state.blocks[attestation.data.target.root]? = some rootBlock →
      (computeEpochAtSlot preset slot).toNat ≤
        (computeEpochAtSlot preset rootBlock.slot).toNat + 1) ∨
      -- Or the block of the head is in the current epoch.
      --
      -- Then the state of the target checkpoint runs on to the state of the head.
      ∀ headBlock : BeaconBlock preset fork,
        l.st.state.blocks[head.root]? = some headBlock → first ≤ headBlock.slot) :
    v ∈ participants := by
  have reached := (forwardReachableWith_direct x
    (fun _ => Store.ForwardReachableWith.anchor anchored) k w l isKnown).1
  -- The target is the current one, so its epoch is the epoch of the slot.
  obtain ⟨epoch, targetRoot, -, headTarget, targetEq⟩ :=
    Store.getCurrentTarget_eq_ok_iff.mp targetOk
  have epochRead : l.st.state.getCurrentStoreEpoch config =
      .ok (computeEpochAtSlot preset slot) := by
    simp [Store.getCurrentStoreEpoch, slotOk, bind, Except.bind, pure, Except.pure]
  have targetEpoch := Store.epoch_eq_of_getCurrentTarget epochRead targetOk
  have rootEq : attestation.data.target.root = targetRoot := congrArg Checkpoint.root targetEq
  obtain ⟨_, rootBlock, _, rootFound, _, headDescends⟩ :=
    Store.isAncestor_of_getCheckpointBlock headTarget
  have voteTarget := origin.targetRoot
  rw [rootEq] at voteTarget
  obtain ⟨_, _, _, _, _, voteDescends⟩ := Store.isAncestor_of_getCheckpointBlock voteTarget
  rw [← rootEq] at rootFound headDescends voteDescends
  -- The head has a state, at or before the current slot.
  obtain ⟨headBlock, headBlockFound, -⟩ := Store.slot_le_of_isAncestor rootFound headDescends
  obtain ⟨headState, headFound, -, -⟩ := reached.reachable.blockStatesFromParents headBlockFound
  have headLe := reached.forwardReachable.slot_le_of_blockState_of_getCurrentSlot headFound slotOk
  have headCurrent :
      (getCurrentEpoch headState).toNat ≤ (computeEpochAtSlot preset slot).toNat := by
    rw [getCurrentEpoch_toNat]
    exact epoch_le_of_slot_le _ _ (UInt64.le_iff_toNat_le.mp headLe)
  have voteEpoch :
      computeEpochAtSlot preset attestation.data.slot = computeEpochAtSlot preset slot :=
    origin.targetEpoch.symm.trans targetEpoch
  -- The target state and the state of the head agree on the committees of the vote.
  obtain ⟨targetState, index, committee, targetFound, below, committeeOk, member⟩ :=
    origin.exists_mem_committee
  have agree : CommitteesKept (computeEpochAtSlot preset attestation.data.slot) targetState
        headState ∧
      getCommitteeCountPerSlot headState (computeEpochAtSlot preset attestation.data.slot) =
        getCommitteeCountPerSlot targetState (computeEpochAtSlot preset attestation.data.slot) := by
    rcases inReach with near | atOrAfter
    · exact reached.committeesKept_of_voteOrigin anchorSlot minLookahead maxLookahead (by omega)
        rootFound headDescends origin rfl voteDescends
        (by rw [voteEpoch]; exact near rootBlock rootFound) targetFound headFound
        (by rw [voteEpoch]; omega)
    · -- The state of the target checkpoint runs on to the state of the head.
      have startOk : computeStartSlotAtEpoch preset attestation.data.target.epoch = .ok first := by
        rw [targetEpoch]
        exact firstOk
      have checkpoint : l.st.state.getCheckpointBlock head.root
          attestation.data.target.epoch = .ok attestation.data.target.root := by
        rw [targetEq]
        exact headTarget
      have run := reached.runKept_of_checkpointState anchorSlot checkpoint headBlockFound startOk
        (atOrAfter headBlock headBlockFound) targetFound headFound
      -- The target state is in the epoch of the vote or a later one.
      have targetEpochLe := reached.epoch_le_of_checkpointState targetFound origin.targetEpoch
      exact run.committees_count (by omega) (le_activityFixedEpoch maxLookahead (by omega))
        (by rw [voteEpoch]; omega)
  obtain ⟨kept, count⟩ := agree
  -- The slot of the vote is in the range that the rule reads.
  have low : first ≤ attestation.data.slot := by
    have firstNat := (computeStartSlotAtEpoch_ok_iff.mp firstOk).2
    have divLe := Nat.div_mul_le_self attestation.data.slot.toNat preset.SLOTS_PER_EPOCH.toNat
    change (computeEpochAtSlot preset attestation.data.slot).toNat *
      preset.SLOTS_PER_EPOCH.toNat ≤ attestation.data.slot.toNat at divLe
    rw [voteEpoch] at divLe
    exact UInt64.le_iff_toNat_le.mpr (by omega)
  have high : attestation.data.slot ≤ lastSlot := by
    obtain ⟨current, currentOk, past⟩ := origin.past
    have currentEq := Except.ok.inj (currentOk.symm.trans slotOk)
    subst current
    have lastNat := (subChecked_ok_iff.mp lastOk).2
    have pastNat := UInt64.lt_iff_toNat_lt.mp past
    rw [UInt64.le_iff_toNat_le]
    simp only [UInt64.toNat_one] at lastNat
    omega
  exact Store.mem_getCommitteesBetweenSlots windowOk low high
    (Store.blockState_ok_iff.mpr headFound) (count ▸ below)
    ((kept _ _ rfl).trans committeeOk) member

end Honest

end EthLib.Consensus.Models.Network.Direct
