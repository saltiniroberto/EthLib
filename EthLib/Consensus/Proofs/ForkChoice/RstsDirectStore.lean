module

public import EthLib.Consensus.Proofs.ForkChoice.RstsNodes
public import EthLib.Consensus.Proofs.Models.Network.RstsMap
public import EthLib.Consensus.Proofs.ForkChoice.Network
public import EthLib.Consensus.Proofs.ForkChoice.HonestProposal
public import EthLib.Consensus.Proofs.ForkChoice.VoteRecords
import all EthLib.Consensus.Proofs.ForkChoice.Network
import all EthLib.Consensus.Proofs.ForkChoice.HonestProposal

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

end EthLib.Consensus.Models.Network.Direct
