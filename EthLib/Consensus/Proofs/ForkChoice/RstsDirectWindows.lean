module

public import EthLib.Consensus.Proofs.ForkChoice.RstsDirectMiddle
public import EthLib.Consensus.Proofs.ForkChoice.RstsDirectDuties
public import EthLib.Consensus.Proofs.ForkChoice.RstsDirectSigned
public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.DutySupport
public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.DutyWindows
public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.HistoricalCoverage
public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.HistoricalSigners
public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.SourceWindowMargin
import all EthLib.Consensus.Proofs.ForkChoice.RstsDirectMiddle
import all EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.DutySupport
import all EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.SourceWindowMargin

/-!
# Proofs: the duties, windows and finality of honest stores, directly on rsts runs

A store is read at a step where its validator's state is known, at the reading of its own clock.

A signer whose vote is read on the wire is honest when it is not corrupted at that step.

Each theorem holds on every run, with crashes, crashes during a reaction, restarts and corruptions.

The theorems about signed votes take the condition that no envelope forges an honest vote.

Where two validators' clocks are compared, the order is a hypothesis or follows from the stores.
-/

@[expose] public section

namespace EthLib.Consensus.Models.Network.Direct

open Base Uint64 Models Serialization.Ssz

variable {preset : Preset} {fork : Fork}

variable {config : Config} {checks : SignatureChecks} {sources : BlockSources preset fork}
  {anchorState : BeaconState preset fork} {anchorBlock : BeaconBlock preset fork}
  {assignment : Assignment preset} {genesisTimeMs : UInt64} {anchor : Store preset fork}

/-! ## Epochs and finality of one honest store -/

/-- An honest store within the bound reads a current epoch, at most the horizon.

The store is read at a step where its validator's own clock reads at most the time. -/
private theorem current_epoch_in_horizon_direct
    (x : Framework.RealStsMulticastMultisetLog.Exec
      (honestNode config checks sources anchorState anchorBlock assignment genesisTimeMs anchor))
    {time : ℕ} {horizon : Epoch}
    (anchored : getForkchoiceStore config anchorState anchorBlock = .ok anchor)
    (slots : 0 < config.SLOT_DURATION_MS) (anchorSlot : anchorBlock.slot = anchorState.slot)
    (inHorizon : ∀ u j l t, (x.cfg j).nodes u = some l → (x.cfg j).clock u = some t → t ≤ time →
      ∀ epoch, l.st.state.getCurrentStoreEpoch config = .ok epoch → epoch ≤ horizon)
    {u : ValidatorIndex} {j : ℕ} {l : Framework.RealStsMulticastMultisetLog.Local _ _ _}
    (known : (x.cfg j).nodes u = some l) {t : ℕ} (clock : (x.cfg j).clock u = some t)
    (before : t ≤ time) :
    ∃ epoch, l.st.state.getCurrentStoreEpoch config = .ok epoch ∧ epoch ≤ horizon := by
  have forward := (forwardReachable_direct x
    (fun _ => Store.ForwardReachable.anchor anchored) j u l known).1
  obtain ⟨current, currentOk, _, _⟩ :=
    forward.slots_le_current slots (UInt64.le_of_eq anchorSlot)
  have epochOk : l.st.state.getCurrentStoreEpoch config =
      .ok (computeEpochAtSlot preset current) := by
    simp [Store.getCurrentStoreEpoch, currentOk, bind, Except.bind, pure, Except.pure]
  exact ⟨_, epochOk, inHorizon u j l t known clock before _ epochOk⟩

/-- Viability places earlier finalized checkpoints below the root unless justification covers it.

The store is read at a step where its validator's own clock reads at most the time.

The earlier checkpoints are those of the same validator's stores at earlier steps. -/
theorem rootFinal_or_justified_covers_direct
    (x : Framework.RealStsMulticastMultisetLog.Exec
      (honestNode config checks sources anchorState anchorBlock assignment genesisTimeMs anchor))
    (anchored : getForkchoiceStore config anchorState anchorBlock = .ok anchor)
    (anchorSlot : anchorBlock.slot = anchorState.slot) {last : ℕ}
    (chain : ∀ w i k li lk tk, i ≤ k → (x.cfg i).nodes w = some li →
      (x.cfg k).nodes w = some lk → (x.cfg k).clock w = some tk → tk ≤ last →
      lk.st.state.getCheckpointBlock lk.st.state.justifiedCheckpoint.root
        li.st.state.finalizedCheckpoint.epoch = .ok li.st.state.finalizedCheckpoint.root)
    {w : ValidatorIndex} {k : ℕ} {l : Framework.RealStsMulticastMultisetLog.Local _ _ _}
    (receiverKnown : (x.cfg k).nodes w = some l) {t : ℕ}
    (receiverClock : (x.cfg k).clock w = some t) (bounded : t ≤ last)
    (lower : l.st.state.ParentsBelow)
    {root : Root} {rootBlock : BeaconBlock preset fork}
    (known : l.st.state.blocks[root]? = some rootBlock)
    {nodes : List ForkChoiceNode}
    (treeOk : l.st.state.getFilteredNodeTree config = .ok nodes)
    (covered : l.st.state.isAncestor
        ⟨l.st.state.justifiedCheckpoint.root, .pending⟩ ⟨root, .pending⟩ = .ok true ∨
      (⟨root, .pending⟩ : ForkChoiceNode) ∈ nodes) :
    l.st.state.isAncestor
        ⟨l.st.state.justifiedCheckpoint.root, .pending⟩ ⟨root, .pending⟩ = .ok true ∨
      ∀ k' ≤ k, ∀ l', (x.cfg k').nodes w = some l' → ∃ boundary,
        computeStartSlotAtEpoch preset l'.st.state.finalizedCheckpoint.epoch =
          .ok boundary ∧ boundary ≤ rootBlock.slot ∧
        l.st.state.getCheckpointBlock root l'.st.state.finalizedCheckpoint.epoch =
          .ok l'.st.state.finalizedCheckpoint.root := by
  rcases covered with covers | inTree
  · exact .inl covers
  have reached := (reachable_direct x
    (fun _ => Store.Reachable.anchor anchored) k w l receiverKnown).1
  have split {r c : Root} {ep : Epoch}
      (read : l.st.state.getCheckpointBlock r ep = .ok c) :
      ∃ boundary anc, computeStartSlotAtEpoch preset ep = .ok boundary ∧
        l.st.state.getAncestor ⟨r, .pending⟩ boundary = .ok anc ∧ anc.root = c := by
    unfold Store.getCheckpointBlock at read
    simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq] at read
    obtain ⟨boundary, boundaryOk, anc, walk, eq⟩ := read
    exact ⟨boundary, anc, mapError_ok_iff.mp boundaryOk, walk, eq⟩
  have walkTo {tip node : Root} {tipBlock nodeBlock : BeaconBlock preset fork}
      (tipFound : l.st.state.blocks[tip]? = some tipBlock)
      (nodeFound : l.st.state.blocks[node]? = some nodeBlock)
      (above : (Store.blockTree lower).Ancestor (some node) (some tip)) :
      ∃ status, l.st.state.getAncestor ⟨tip, .pending⟩ nodeBlock.slot =
        .ok ⟨node, status⟩ := by
    obtain ⟨anc, walk⟩ := Store.getAncestor_ok_of_orphans_le lower (slot := nodeBlock.slot)
      (node := ⟨tip, .pending⟩)
      (fun r b found orphan => reached.orphans_le (UInt64.le_of_eq anchorSlot) found orphan
        nodeFound) tipFound
    have ancRoot := Store.getAncestor_root_eq (lower := lower) (node := ⟨node, .pending⟩)
      nodeFound walk above
    obtain ⟨r, status⟩ := anc
    simp only at ancRoot
    subst ancRoot
    exact ⟨status, walk⟩
  set justified := l.st.state.justifiedCheckpoint
  have treeWalk : l.st.state.filterNodeTree config ⟨justified.root, .pending⟩ =
      .ok nodes := treeOk
  obtain ⟨justifiedIn, -, -⟩ := Store.filterNodeTree_mem treeWalk _ inTree
  obtain ⟨-, ⟨justifiedBlock, justifiedFound⟩, -⟩ :=
    Store.filterNodeTree_mem treeWalk _ justifiedIn
  have below := Store.filterNodeTree_root_ancestor lower treeWalk _ inTree
  by_cases same : root = justified.root
  · left
    subst same
    exact Store.isAncestor_self (node := ⟨justified.root, .pending⟩) known
  right
  obtain ⟨rootStatus, rootWalk⟩ := walkTo known justifiedFound below
  have descends : l.st.state.isAncestor ⟨root, .pending⟩
      ⟨justified.root, .pending⟩ = .ok true := by
    by_cases gloas : .glamsterdam ≤ fork
    · simp [Store.isAncestor_pending gloas, Store.block_ok_iff.mpr justifiedFound, rootWalk, bind,
        Except.bind, pure, Except.pure]
    · have pending := Store.getAncestor_pending_of_lt (Nat.lt_of_not_le gloas) rfl rootWalk
      simp only at pending
      subst pending
      simp [Store.isAncestor, Store.block_ok_iff.mpr justifiedFound, rootWalk, gloas, bind,
        Except.bind, pure, Except.pure]
  obtain ⟨rootBlock', rootFound', justifiedLe⟩ :=
    Store.slot_le_of_isAncestor justifiedFound descends
  rw [known, Option.some.injEq] at rootFound'
  subst rootBlock'
  intro k' earlier l' earlierKnown
  -- The validator's finalized checkpoint only advances from the earlier step.
  have finalLe := (checkpointsAdvance_of_le_direct x w earlier earlierKnown
    receiverKnown).2.epoch_le
  have read := chain w k' k l' l t earlier earlierKnown receiverKnown receiverClock bounded
  obtain ⟨boundary, anc, boundaryOk, walk, ancRoot⟩ := split read
  refine ⟨boundary, boundaryOk, ?_⟩
  by_cases early : boundary ≤ justifiedBlock.slot
  · exact ⟨UInt64.le_trans early justifiedLe,
      Store.getCheckpointBlock_of_isAncestor justifiedFound descends boundaryOk early read⟩
  have late : justifiedBlock.slot ≤ boundary := UInt64.le_of_lt (UInt64.not_le.mp early)
  rw [Store.getAncestor_of_le justifiedFound late, Except.ok.injEq] at walk
  subst walk
  have finalRoot : l'.st.state.finalizedCheckpoint.root = justified.root := ancRoot.symm
  have readNow := chain w k k l l t le_rfl receiverKnown receiverKnown receiverClock bounded
  obtain ⟨boundaryNow, ancNow, boundaryNowOk, walkNow, ancNowRoot⟩ := split readNow
  have boundaryLe : boundary ≤ boundaryNow := by
    have h1 := computeStartSlotAtEpoch_ok_iff.mp boundaryOk
    have h2 := computeStartSlotAtEpoch_ok_iff.mp boundaryNowOk
    have h3 := UInt64.le_iff_toNat_le.mp finalLe
    apply UInt64.le_iff_toNat_le.mpr
    rw [h1.2, h2.2]
    exact Nat.mul_le_mul_right _ h3
  have lateNow : justifiedBlock.slot ≤ boundaryNow := UInt64.le_trans late boundaryLe
  rw [Store.getAncestor_of_le justifiedFound lateNow, Except.ok.injEq] at walkNow
  subst walkNow
  have notGenesis : l.st.state.finalizedCheckpoint.epoch ≠ GENESIS_EPOCH := by
    intro genesis
    have h := (computeStartSlotAtEpoch_ok_iff.mp boundaryNowOk).2
    rw [genesis] at h
    have zero : boundaryNow.toNat = 0 := by simpa [GENESIS_EPOCH] using h
    have := UInt64.lt_iff_toNat_lt.mp (UInt64.not_le.mp early)
    have := UInt64.le_iff_toNat_le.mp boundaryLe
    omega
  obtain ⟨leaf, leafIn, viable, leafAbove⟩ :=
    Store.viable_leaf_below lower treeWalk _ inTree
  obtain ⟨-, ⟨leafBlock, leafFound⟩, -⟩ := Store.filterNodeTree_mem treeWalk _ leafIn
  have leafRead := (Store.isViableLeaf_finalized viable).resolve_left notGenesis
  obtain ⟨boundaryLeaf, ancLeaf, boundaryLeafOk, leafWalk, ancLeafRoot⟩ := split leafRead
  rw [boundaryNowOk, Except.ok.injEq] at boundaryLeafOk
  subst boundaryLeafOk
  obtain ⟨leafStatus, ancLeafEq⟩ : ∃ status, ancLeaf = ⟨justified.root, status⟩ := by
    obtain ⟨r, s⟩ := ancLeaf
    have nowRoot : l.st.state.finalizedCheckpoint.root = justified.root :=
      ancNowRoot.symm
    simp only at ancLeafRoot
    exact ⟨s, by rw [ancLeafRoot, nowRoot]⟩
  rw [ancLeafEq] at leafWalk
  obtain ⟨leafRootStatus, leafToRoot⟩ := walkTo leafFound known leafAbove
  have rootLate : boundaryNow < rootBlock.slot := by
    by_contra notLate
    have le := UInt64.not_lt.mp notLate
    have through := Store.getAncestor_trans le leafWalk
    rw [leafToRoot, Store.getAncestor_of_le (node := ⟨justified.root, leafStatus⟩) justifiedFound
      justifiedLe, Except.ok.injEq] at through
    exact same (congrArg ForkChoiceNode.root through)
  refine ⟨UInt64.le_trans boundaryLe (UInt64.le_of_lt rootLate), ?_⟩
  have viaRoot := Store.getAncestor_trans
    (UInt64.le_trans boundaryLe (UInt64.le_of_lt rootLate)) leafToRoot
  have viaJustified := Store.getAncestor_trans boundaryLe leafWalk
  rw [Store.getAncestor_of_le (node := ⟨justified.root, leafStatus⟩) justifiedFound late]
    at viaJustified
  rw [viaJustified] at viaRoot
  -- The checkpoint read walks from the pending node of the root, which reaches the same root.
  have rootRoots := Store.getAncestor_root (store := l.st.state)
    ⟨root, leafRootStatus⟩ .pending boundary
  rw [← viaRoot] at rootRoots
  simp only [Store.getCheckpointBlock, boundaryOk, Except.mapError, bind, Except.bind]
  change (·.root) <$> l.st.state.getAncestor ⟨root, .pending⟩ boundary = _
  rw [← rootRoots]
  simp [finalRoot, Functor.map, Except.map]

/-- An honest justified epoch within the bound is at most the horizon.

The store is read at a step where its validator's own clock reads at most the time. -/
private theorem justified_epoch_in_horizon_direct
    (x : Framework.RealStsMulticastMultisetLog.Exec
      (honestNode config checks sources anchorState anchorBlock assignment genesisTimeMs anchor))
    {time : ℕ} {horizon : Epoch}
    (anchored : getForkchoiceStore config anchorState anchorBlock = .ok anchor)
    (sound : Invariant anchorState)
    (slots : 0 < config.SLOT_DURATION_MS) (anchorSlot : anchorBlock.slot = anchorState.slot)
    (inHorizon : ∀ u j l t, (x.cfg j).nodes u = some l → (x.cfg j).clock u = some t → t ≤ time →
      ∀ epoch, l.st.state.getCurrentStoreEpoch config = .ok epoch → epoch ≤ horizon)
    {u : ValidatorIndex} {j : ℕ} {l : Framework.RealStsMulticastMultisetLog.Local _ _ _}
    (known : (x.cfg j).nodes u = some l) {t : ℕ} (clock : (x.cfg j).clock u = some t)
    (before : t ≤ time) :
    l.st.state.justifiedCheckpoint.epoch ≤ horizon := by
  have forward := (forwardReachable_direct x
    (fun _ => Store.ForwardReachable.anchor anchored) j u l known).1
  obtain ⟨epoch, epochOk, inside⟩ :=
    current_epoch_in_horizon_direct x anchored slots anchorSlot inHorizon known clock before
  exact UInt64.le_trans (forward.justified_epoch_le_current sound slots
    (UInt64.le_of_eq anchorSlot) epochOk).1 inside

/-- An honest justified state within the bound has its registry within the limit.

From Gloas, the room covers the deposits of each epoch from the anchor's epoch to the horizon.

The store is read at a step where its validator's own clock reads at most the time. -/
private theorem justified_registry_within_limit_direct
    (x : Framework.RealStsMulticastMultisetLog.Exec
      (honestNode config checks sources anchorState anchorBlock assignment genesisTimeMs anchor))
    {time : ℕ} {horizon : Epoch}
    (anchored : getForkchoiceStore config anchorState anchorBlock = .ok anchor)
    (sound : Invariant anchorState)
    (slots : 0 < config.SLOT_DURATION_MS) (anchorSlot : anchorBlock.slot = anchorState.slot)
    (inHorizon : ∀ u j l t, (x.cfg j).nodes u = some l → (x.cfg j).clock u = some t → t ≤ time →
      ∀ epoch, l.st.state.getCurrentStoreEpoch config = .ok epoch → epoch ≤ horizon)
    (room : .glamsterdam ≤ fork → AnchorRegistryRoom preset anchorState horizon)
    {u : ValidatorIndex} {j : ℕ} {l : Framework.RealStsMulticastMultisetLog.Local _ _ _}
    (known : (x.cfg j).nodes u = some l) {t : ℕ} (clock : (x.cfg j).clock u = some t)
    (before : t ≤ time) {state : BeaconState preset fork}
    (stateOk : l.st.state.checkpointState l.st.state.justifiedCheckpoint = .ok state) :
    state.RegistryWithinLimit := by
  by_cases gloas : .glamsterdam ≤ fork
  · have forward := (forwardReachable_direct x
      (fun _ => Store.ForwardReachable.anchor anchored) j u l known).1
    obtain ⟨epoch, epochOk, inside⟩ :=
      current_epoch_in_horizon_direct x anchored slots anchorSlot inHorizon known clock before
    exact (forward.registriesWithinLimit_of_room gloas sound (UInt64.le_of_eq anchorSlot) epochOk
      inside (room gloas)).2 state stateOk
  · exact BeaconState.registryWithinLimit_of_lt (Nat.lt_of_not_le gloas) state

/-- Finalized-prefix compatibility, restricted to ordered steps of one honest validator.

Each store is read at a step where its validator's own clock reads at most the time.

The earlier step's reading is at most the later one's, since a clock only grows. -/
private theorem finalized_prefix_of_chain_direct
    (x : Framework.RealStsMulticastMultisetLog.Exec
      (honestNode config checks sources anchorState anchorBlock assignment genesisTimeMs anchor))
    {time : ℕ} {horizon : Epoch}
    (anchored : getForkchoiceStore config anchorState anchorBlock = .ok anchor)
    (sound : Invariant anchorState)
    (slots : 0 < config.SLOT_DURATION_MS) (anchorSlot : anchorBlock.slot = anchorState.slot)
    (chain : ∀ u w n k lu lw tu tw, (x.cfg n).nodes u = some lu → (x.cfg n).clock u = some tu →
      tu ≤ time → (x.cfg k).nodes w = some lw → (x.cfg k).clock w = some tw → tw ≤ time →
      ∀ checkpoint : Checkpoint,
      (checkpoint = lw.st.state.justifiedCheckpoint ∨
        checkpoint = lw.st.state.unrealizedJustifiedCheckpoint) →
      lu.st.state.finalizedCheckpoint.epoch ≤ checkpoint.epoch →
      checkpoint.epoch ≤ horizon →
      lw.st.state.getCheckpointBlock checkpoint.root lu.st.state.finalizedCheckpoint.epoch =
        .ok lu.st.state.finalizedCheckpoint.root)
    (inHorizon : ∀ w k l t, (x.cfg k).nodes w = some l → (x.cfg k).clock w = some t → t ≤ time →
      ∀ epoch, l.st.state.getCurrentStoreEpoch config = .ok epoch → epoch ≤ horizon) :
    ∀ u i j li lj tj, i ≤ j → (x.cfg i).nodes u = some li →
      (x.cfg j).nodes u = some lj → (x.cfg j).clock u = some tj → tj ≤ time →
      lj.st.state.getCheckpointBlock lj.st.state.justifiedCheckpoint.root
        li.st.state.finalizedCheckpoint.epoch = .ok li.st.state.finalizedCheckpoint.root := by
  intro u i j li lj tj le earlierKnown known clock bounded
  have forward := (forwardReachable_direct x
    (fun _ => Store.ForwardReachable.anchor anchored) j u lj known).1
  -- The validator's clock at the earlier step reads at most its reading at the later one.
  obtain ⟨ti, earlierClock⟩ := clock_of_known x (i := i) (q := u) (by simp [earlierKnown])
  have earlierBound : ti ≤ time := (own_clock_mono x earlierClock clock le).trans bounded
  exact chain u u i j li lj ti tj earlierKnown earlierClock earlierBound known clock bounded _
    (.inl rfl)
    (UInt64.le_trans (checkpointsAdvance_of_le_direct x u le earlierKnown known).2.epoch_le
      (forward.reachable.finalized_le_justified sound))
    (justified_epoch_in_horizon_direct x anchored sound slots anchorSlot inHorizon known clock
      bounded)

/-- The anchor block has a nonzero state root, and honest justified epochs stay in the horizon.

They follow from a store whose own clock reads the time, and the bounds up to that time.

Each store is read at a step where its validator's own clock reads at most the time. -/
private theorem duty_prefix_bounds_direct
    (x : Framework.RealStsMulticastMultisetLog.Exec
      (honestNode config checks sources anchorState anchorBlock assignment genesisTimeMs anchor))
    {time : ℕ} {horizon : Epoch}
    (anchored : getForkchoiceStore config anchorState anchorBlock = .ok anchor)
    (sound : Invariant anchorState)
    (slots : 0 < config.SLOT_DURATION_MS) (anchorSlot : anchorBlock.slot = anchorState.slot)
    (inHorizon : ∀ u j l t, (x.cfg j).nodes u = some l → (x.cfg j).clock u = some t → t ≤ time →
      ∀ epoch, l.st.state.getCurrentStoreEpoch config = .ok epoch → epoch ≤ horizon)
    (nonzero : ∀ u j l t, (x.cfg j).nodes u = some l → (x.cfg j).clock u = some t → t ≤ time →
      ∀ (r : Root) (b : BeaconBlock preset fork),
        l.st.state.blocks[r]? = some b → b.stateRoot ≠ Vector.replicate 32 0)
    {w : ValidatorIndex} {k : ℕ} {l : Framework.RealStsMulticastMultisetLog.Local _ _ _}
    (receiverKnown : (x.cfg k).nodes w = some l) {t : ℕ}
    (receiverClock : (x.cfg k).clock w = some t) (atTime : t = time) :
    anchorBlock.stateRoot ≠ Vector.replicate 32 0 ∧
    ∀ u j l t, (x.cfg j).nodes u = some l → (x.cfg j).clock u = some t → t ≤ time →
      l.st.state.justifiedCheckpoint.epoch ≤ horizon := by
  obtain ⟨anchorRoot, _, anchorKnown⟩ := (forwardReachable_direct x
    (fun _ => Store.ForwardReachable.anchor anchored) k w l
      receiverKnown).1.reachable.anchor_known
  refine ⟨nonzero w k l t receiverKnown receiverClock (by omega) anchorRoot anchorBlock
    anchorKnown, ?_⟩
  intro u j l' t' known clock before
  exact justified_epoch_in_horizon_direct x anchored sound slots anchorSlot inHorizon known clock
    before

/-! ## The duties of honest signers -/

/-- A duty signed inside an honest head-coverage window puts the signer's head above the root.

The signer's checkpoint block is that head's block at the target epoch.

The signer is read at a step where its own clock reads a time inside the window, at most `time`.

An honest store holds the target's block. -/
theorem signerHead_of_duty_direct
    (x : Framework.RealStsMulticastMultisetLog.Exec
      (honestNode config checks sources anchorState anchorBlock assignment genesisTimeMs anchor))
    (anchored : getForkchoiceStore config anchorState anchorBlock = .ok anchor)
    (anchorSlot : anchorBlock.slot = anchorState.slot)
    (anchorBoundary : isStartSlotAtEpoch preset anchorBlock.slot = .ok true)
    {ΔW since time first T : ℕ}
    (roots : HeldBlockStateRootsNonzero x time)
    {root : Root} (covers : HonestHeadsCover x 0 ΔW root since first T)
    {v w : ValidatorIndex} {k k' : ℕ} {lv lw : Framework.RealStsMulticastMultisetLog.Local _ _ _}
    (signerKnown : (x.cfg k').nodes v = some lv) {tv : ℕ}
    (signerClock : (x.cfg k').clock v = some tv) (receiverKnown : (x.cfg k).nodes w = some lw)
    {data : AttestationData}
    (duty : MaySign config checks sources anchorState anchorBlock assignment genesisTimeMs v
      tv lv.st.view lv.st.state data)
    -- The signer's last tick before the signing step meets the receiver condition.
    (signerCondition : ∀ m < k', x.lbl m = .tick v → (∀ j, m < j → j < k' → x.lbl j ≠ .tick v) →
      ∀ lm : Framework.RealStsMulticastMultisetLog.Local _ _ _,
        (x.cfg (m + 1)).nodes v = some lm → (x.cfg (m + 1)).clock v = some tv →
        lm.st.state = lv.st.state → lm.st.view ⊆ lv.st.view →
        ReceiverCondition x 0 ΔW v since m tv)
    (low : first ≤ tv) (lt : tv < T) (k'Bound : tv ≤ time)
    {checkpointBlock : BeaconBlock preset fork}
    (checkpointKnown : lw.st.state.blocks[data.target.root]? = some checkpointBlock) :
    ∃ head, lv.st.state.isAncestor ⟨head, .pending⟩ ⟨root, .pending⟩ = .ok true ∧
      lv.st.state.getCheckpointBlock head data.target.epoch = .ok data.target.root := by
  obtain ⟨_, -, -, -, current, honestData, -⟩ := duty
  have reachedV := (reachable_direct x (fun _ => Store.Reachable.anchor anchored) k' v lv
    signerKnown).1
  have reachedW := (reachable_direct x (fun _ => Store.Reachable.anchor anchored) k w lw
    receiverKnown).1
  obtain ⟨signerHead, signerHeadOk, targetRead⟩ := honestData.target_read reachedV anchorSlot
    anchorBoundary (roots v k' lv tv signerKnown signerClock k'Bound) reachedW checkpointKnown
  have supports := covers tv low lt v k' lv tv signerHead signerKnown signerClock rfl
    signerCondition current signerHeadOk
  rw [Store.isAncestor_getHead_root signerHeadOk] at supports
  exact ⟨signerHead.root, supports, targetRead⟩

/-- A duty between the call and the store's time puts the store's justified block above the root.

The duty's target is the store's justified checkpoint, at or after the root's block.

Otherwise two honest stores collide on a block.

The caller, the signer and the store are each read at the reading of their own clocks. -/
theorem justified_descends_of_duty_direct
    (x : Framework.RealStsMulticastMultisetLog.Exec
      (honestNode config checks sources anchorState anchorBlock assignment genesisTimeMs anchor))
    {ΔW since time T : ℕ} {root : Root} {u : ValidatorIndex} {n : ℕ}
    {block : BeaconBlock preset fork}
    (anchored : getForkchoiceStore config anchorState anchorBlock = .ok anchor)
    (anchorSlot : anchorBlock.slot = anchorState.slot)
    (anchorBoundary : isStartSlotAtEpoch preset anchorBlock.slot = .ok true)
    (roots : HeldBlockStateRootsNonzero x time)
    {lu : Framework.RealStsMulticastMultisetLog.Local _ _ _}
    (callerKnown : (x.cfg n).nodes u = some lu) {tu : ℕ} (callerClock : (x.cfg n).clock u = some tu)
    (callerHeld : lu.st.state.blocks[root]? = some block) (callerTime : tu ≤ time)
    (covers : HonestHeadsCover x 0 ΔW root since tu T) (high : T ≤ time)
    {w : ValidatorIndex} {k : ℕ} {lw : Framework.RealStsMulticastMultisetLog.Local _ _ _}
    (receiverKnown : (x.cfg k).nodes w = some lw) {tw : ℕ}
    (receiverClock : (x.cfg k).clock w = some tw) (atTime : tw = T)
    (justifiedKnown : ∃ b, lw.st.state.blocks[lw.st.state.justifiedCheckpoint.root]? = some b)
    -- The root's block is at or before the first slot of the checkpoint's epoch.
    (blockLe : block.slot.toNat ≤
      lw.st.state.justifiedCheckpoint.epoch.toNat * preset.SLOTS_PER_EPOCH.toNat)
    {v : ValidatorIndex} {k' : ℕ} {lv : Framework.RealStsMulticastMultisetLog.Local _ _ _}
    (signerKnown : (x.cfg k').nodes v = some lv) {tv : ℕ}
    (signerClock : (x.cfg k').clock v = some tv) {data : AttestationData}
    (duty : MaySign config checks sources anchorState anchorBlock assignment genesisTimeMs v
      tv lv.st.view lv.st.state data)
    -- The signer meets the receiver condition before its signings with a reading in the window.
    (signerCondition : ∀ n (l : Framework.RealStsMulticastMultisetLog.Local _ _ _) t data,
        (x.cfg n).nodes v = some l → (x.cfg n).clock v = some t →
        MaySign config checks sources anchorState anchorBlock assignment genesisTimeMs v t
          l.st.view l.st.state data →
        tu ≤ t → t < T →
        ∀ m < n, x.lbl m = .tick v → (∀ j, m < j → j < n → x.lbl j ≠ .tick v) →
          ∀ lm : Framework.RealStsMulticastMultisetLog.Local _ _ _,
            (x.cfg (m + 1)).nodes v = some lm → (x.cfg (m + 1)).clock v = some t →
            lm.st.state = l.st.state → lm.st.view ⊆ l.st.view →
            ReceiverCondition x 0 ΔW v since m t)
    (target : data.target = lw.st.state.justifiedCheckpoint)
    -- The duty falls between the call and the store's time.
    (afterCall : tu ≤ tv)
    (beforeStore : tv < tw) :
    lw.st.state.isAncestor
      ⟨lw.st.state.justifiedCheckpoint.root, .pending⟩ ⟨root, .pending⟩ = .ok true ∨
      HonestCollision x time := by
  rcases blocksAgree_or_collision_direct x time with agree | collision
  swap
  · exact .inr collision
  refine .inl ?_
  have k'Bound : tv ≤ time := by omega
  have reachedV := (reachable_direct x (fun _ => Store.Reachable.anchor anchored) k' v lv
    signerKnown).1
  have reachedW := (reachable_direct x (fun _ => Store.Reachable.anchor anchored) k w lw
    receiverKnown).1
  -- The store holds its justified block, which is the signer's target.
  obtain ⟨justifiedBlock, justifiedKnown⟩ := justifiedKnown
  rw [← target] at justifiedKnown blockLe ⊢
  -- The coverage at the duty puts the signer's head above the root.
  --
  -- The checkpoint is that head's block at the first slot of its epoch, so it sits above the root.
  --
  -- The store agrees with the signer on that walk, as honest stores agree on blocks.
  obtain ⟨head, supports, targetRead⟩ := signerHead_of_duty_direct x anchored anchorSlot
    anchorBoundary roots covers signerKnown signerClock receiverKnown duty
    (signerCondition k' lv tv data signerKnown signerClock duty afterCall (by omega)) afterCall
    (by omega) k'Bound justifiedKnown
  -- The signer holds the root, as the same block as the caller.
  have rootRead := supports
  unfold Store.isAncestor at rootRead
  obtain ⟨b', b'Ok, -⟩ := bind_ok_iff.mp rootRead
  have b'Found := Store.block_ok_iff.mp b'Ok
  rw [agree v u k' n lv lu tv tu signerKnown signerClock k'Bound callerKnown callerClock
    callerTime root b' block b'Found callerHeld] at b'Found
  -- The target is the head's ancestor at the first slot of its epoch, which is above the block.
  have up := Store.isAncestor_of_getCheckpointBlock_above b'Found supports targetRead
      blockLe
  -- The store agrees with the signer on the walk.
  exact Store.isAncestor_of_same_blocks reachedW
    (agree v w k' k lv lw tv tw signerKnown signerClock k'Bound receiverKnown receiverClock
      (by omega)) b'Found
    (reachedV.anchorSlot_le (UInt64.le_of_eq anchorSlot) b'Found) ⟨_, justifiedKnown⟩ up

/-- A duty at or after the call's slot, and before the store's slot, falls in the store's window.

The signer's clock then reads at least the start of the call's slot.

It reads less than the clock of the up-to-date store, since the signer signs at its deadline.

The deadline is before the next slot starts, so before the store's clock. -/
theorem duty_window_of_slot_le_direct
    (x : Framework.RealStsMulticastMultisetLog.Exec
      (honestNode config checks sources anchorState anchorBlock assignment genesisTimeMs anchor))
    {Δ : ℕ} {callSlot current : Slot} {callStart : UInt64} {w v : ValidatorIndex} {k k' : ℕ}
    {data : AttestationData} (fits : DelayFits fork config genesisTimeMs Δ)
    (callStartOk : computeTimeAtSlotMs config genesisTimeMs callSlot = .ok callStart)
    {lw : Framework.RealStsMulticastMultisetLog.Local _ _ _}
    (receiverKnown : (x.cfg k).nodes w = some lw) {tw : ℕ}
    (_receiverClock : (x.cfg k).clock w = some tw)
    (upToDate : UpToDate config checks sources tw lw.st.view lw.st.state)
    (currentOk : lw.st.state.getCurrentSlot config = .ok current)
    {lv : Framework.RealStsMulticastMultisetLog.Local _ _ _}
    (signerKnown : (x.cfg k').nodes v = some lv) {tv : ℕ}
    (_signerClock : (x.cfg k').clock v = some tv)
    (duty : MaySign config checks sources anchorState anchorBlock assignment genesisTimeMs v
      tv lv.st.view lv.st.state data)
    (after : callSlot ≤ data.slot) (before : data.slot < current) :
    callStart.toNat ≤ tv ∧ tv < tw := by
  obtain ⟨_, -, deadline, genesis, -, -, -⟩ := duty
  have deadlineCopy := deadline
  obtain ⟨dutyStart, due, dutyStartOk, -, timeEq⟩ := deadlineCopy
  obtain ⟨callStart', callStartOk', -, callLe⟩ := exists_timeAtSlotMs_of_le after dutyStartOk
  rw [callStartOk, Except.ok.injEq] at callStartOk'
  subst callStart'
  -- The deadline and the delay fall before the next slot, which starts by the store's clock.
  obtain ⟨nextOk, following, followingOk, followingLe⟩ := Store.nextSlotStart_le_clock
    (genesisTimeMs_eq_of_honest_direct x signerKnown genesis w k lw receiverKnown) currentOk
    before
  have bound := fits.before_boundary nextOk dutyStartOk followingOk deadline
  refine ⟨?_, ?_⟩
  · have := UInt64.le_iff_toNat_le.mp callLe
    omega
  · rw [← upToDate.1]
    omega

/-! ## Coverage of honest heads and finality of receivers -/

/-- Coverage up to each time follows from a step at each time that may use all earlier coverage.

A step at a time covers the up-to-date heads of the stores whose own clocks read that time. -/
private theorem cover_of_steps_direct
    {x : Framework.RealStsMulticastMultisetLog.Exec
      (honestNode config checks sources anchorState anchorBlock assignment genesisTimeMs anchor)}
    {GST ΔW : ℕ} {root : Root} {since first last : ℕ} {P : Prop}
    (step : ∀ T, first ≤ T → T ≤ last → HonestHeadsCover x GST ΔW root since first T →
      ∀ a i l t hd, (x.cfg i).nodes a = some l → (x.cfg i).clock a = some t → t = T →
        (∀ m < i, x.lbl m = .tick a → (∀ j, m < j → j < i → x.lbl j ≠ .tick a) →
          ∀ lm, (x.cfg (m + 1)).nodes a = some lm → (x.cfg (m + 1)).clock a = some t →
          lm.st.state = l.st.state → lm.st.view ⊆ l.st.view →
          ReceiverCondition x GST ΔW a since m t) →
        UpToDate config checks sources t l.st.view l.st.state →
        l.st.state.getHead config = .ok hd →
        l.st.state.isAncestor hd ⟨root, .pending⟩ = .ok true ∨ P) :
    HonestHeadsCover x GST ΔW root since first (last + 1) ∨ P := by
  by_cases alternative : P
  · exact .inr alternative
  left
  -- Coverage up to each bound `T ≤ last + 1`, by induction on `T`.
  have all : ∀ T, T ≤ last + 1 → HonestHeadsCover x GST ΔW root since first T := by
    intro T
    induction T with
    | zero => intro _ earlier low high; omega
    | succ T ih =>
      intro bound earlier low high a i l t hd known clock atTime restarts upToDate headOk
      by_cases before : earlier < T
      · exact ih (by omega) earlier low before a i l t hd known clock atTime restarts upToDate
          headOk
      have same : earlier = T := by omega
      subst same
      exact (step earlier low (by omega) (ih (by omega)) a i l t hd known clock atTime restarts
        upToDate headOk).resolve_right alternative
  exact all (last + 1) le_rfl

/-- A receiver that keeps the root viable relates it to each earlier finalized checkpoint.

The receiver is read at a step where its own clock reads at most the time. -/
private theorem receiverFinality_of_viable_direct
    (x : Framework.RealStsMulticastMultisetLog.Exec
      (honestNode config checks sources anchorState anchorBlock assignment genesisTimeMs anchor))
    {last : ℕ}
    (anchored : getForkchoiceStore config anchorState anchorBlock = .ok anchor)
    (anchorSlot : anchorBlock.slot = anchorState.slot)
    (absent : AnchorParentAbsent x last)
    -- This same-store family places each earlier finalized checkpoint below the justified block.
    (family : ∀ w i k li lk tk, i ≤ k → (x.cfg i).nodes w = some li →
      (x.cfg k).nodes w = some lk → (x.cfg k).clock w = some tk → tk ≤ last →
      lk.st.state.getCheckpointBlock lk.st.state.justifiedCheckpoint.root
        li.st.state.finalizedCheckpoint.epoch = .ok li.st.state.finalizedCheckpoint.root)
    {w : ValidatorIndex} {k : ℕ} {lw : Framework.RealStsMulticastMultisetLog.Local _ _ _}
    (receiverKnown : (x.cfg k).nodes w = some lw) {tw : ℕ}
    (receiverClock : (x.cfg k).clock w = some tw) (bounded : tw ≤ last)
    {root : Root} {block : BeaconBlock preset fork}
    (known : lw.st.state.blocks[root]? = some block)
    {nodes : List ForkChoiceNode}
    (tree : lw.st.state.getFilteredNodeTree config = .ok nodes)
    (route : lw.st.state.isAncestor
        ⟨lw.st.state.justifiedCheckpoint.root, .pending⟩ ⟨root, .pending⟩ = .ok true ∨
      (⟨root, .pending⟩ : ForkChoiceNode) ∈ nodes) :
    ReceiverFinalityCovers x w k root block := by
  have reached := (reachable_direct x (fun _ => Store.Reachable.anchor anchored) k w lw
    receiverKnown).1
  have lower := reached.parentsBelow (UInt64.le_of_eq anchorSlot)
    (absent w k lw tw receiverKnown receiverClock bounded)
  -- The root is below the justified block, or in the filtered tree.
  --
  -- When the root is in the filtered tree, the viable-leaf argument of the duty step applies.
  rcases rootFinal_or_justified_covers_direct x anchored anchorSlot family receiverKnown
      receiverClock bounded lower known tree route with below | final
  swap
  · intro l same k' earlier l' _ earlierKnown _ _
    obtain rfl : l = lw := Option.some.inj (same.symm.trans receiverKnown)
    exact .inl (final k' earlier l' earlierKnown)
  intro l same k' earlier l' _ earlierKnown _ _
  obtain rfl : l = lw := Option.some.inj (same.symm.trans receiverKnown)
  -- The walk from the justified block to the root's slot reaches the root.
  obtain ⟨reached, walk, rooted⟩ := Store.getAncestor_of_isAncestor known below
  -- The walk from the justified block to the boundary reaches the finalized block.
  have read := family w k' k l' l tw earlier earlierKnown receiverKnown receiverClock bounded
  obtain ⟨boundary, reachedNode, boundaryOk, boundaryWalk, reachedRoot⟩ :=
    Store.getCheckpointBlock_walk_root read
  -- When the root is below the justified block, the checkpoint is below the root or above it.
  --
  -- Below the root, the root's walk reaches it.
  --
  -- Above the root, it descends from the root.
  by_cases early : boundary ≤ block.slot
  · -- The boundary is at or below the root: the root reads the justified block's checkpoint.
    exact .inl ⟨boundary, boundaryOk, early,
      Store.getCheckpointBlock_of_descendant known below boundaryOk early read⟩
  · -- The boundary is above the root: the finalized block's walk passes the root.
    right
    have late : block.slot ≤ boundary := UInt64.le_of_lt (UInt64.not_le.mp early)
    have through := Store.getAncestor_trans late boundaryWalk
    rw [walk] at through
    obtain ⟨pendingReached, pendingWalk, pendingRoot⟩ :=
      Store.getAncestor_pending_root through.symm
    rw [reachedRoot] at pendingWalk
    exact Store.isAncestor_of_getAncestor_root known rfl pendingWalk (pendingRoot.trans rooted)

/-- An honest signer of a vote of a later epoch signed it in the window of an up-to-date store.

Its clock then reads at least the start of the call's slot, and less than the store's clock.

The signer is not corrupted at a step whose wire carries the vote, and no envelope forges a vote.

The signer signs at its deadline, before the next slot starts, so before the store's clock. -/
private theorem signer_duty_window_direct
    (x : Framework.RealStsMulticastMultisetLog.Exec
      (honestNode config checks sources anchorState anchorBlock assignment genesisTimeMs anchor))
    (unforgeable : UnforgeableOnRun x)
    {Δ : ℕ} {callSlot current : Slot} {callStart : UInt64} {callEpoch : Epoch}
    {w v : ValidatorIndex} {k i : ℕ} {m : Message preset fork} {data : AttestationData}
    (fits : DelayFits fork config genesisTimeMs Δ)
    (callStartOk : computeTimeAtSlotMs config genesisTimeMs callSlot = .ok callStart)
    (callEpochEq : computeEpochAtSlot preset callSlot = callEpoch)
    {lw : Framework.RealStsMulticastMultisetLog.Local _ _ _}
    (receiverKnown : (x.cfg k).nodes w = some lw) {tw : ℕ}
    (receiverClock : (x.cfg k).clock w = some tw)
    (upToDate : UpToDate config checks sources tw lw.st.view lw.st.state)
    (currentOk : lw.st.state.getCurrentSlot config = .ok current) (honest : v ∉ (x.cfg i).adv)
    (sent : m ∈ sentOf (x.cfg i))
    (member : (v, data) ∈ statements config checks anchorState anchorBlock m)
    (later : callEpoch < data.target.epoch) (before : data.slot < current) :
    ∃ k' lv tv, (x.cfg k').nodes v = some lv ∧ (x.cfg k').clock v = some tv ∧
      callStart.toNat ≤ tv ∧ tv < tw ∧
      MaySign config checks sources anchorState anchorBlock assignment genesisTimeMs v
        tv lv.st.view lv.st.state data := by
  obtain ⟨k', -, lv, tv, signerKnown, signerClock, duty⟩ :=
    exists_maySign_of_signed_direct x unforgeable sent member honest
  have dutyCopy := duty
  obtain ⟨_, -, -, -, -, made, -⟩ := dutyCopy
  obtain ⟨_, _, _, _, -, -, -, -, dataOk⟩ := made
  -- The duty slot is after the call's slot, as its epoch is later.
  have slotLt : callSlot < data.slot := by
    have epochLt := UInt64.lt_iff_toNat_lt.mp later
    rw [← callEpochEq, target_epoch_eq_of_getAttestationData dataOk] at epochLt
    simp only [computeEpochAtSlot, UInt64.toNat_div] at epochLt
    exact UInt64.lt_iff_toNat_lt.mpr (Nat.lt_of_div_lt_div epochLt)
  obtain ⟨low, high⟩ := duty_window_of_slot_le_direct x fits callStartOk receiverKnown
    receiverClock upToDate currentOk signerKnown signerClock duty (UInt64.le_of_lt slotLt) before
  exact ⟨k', lv, tv, signerKnown, signerClock, low, high, duty⟩

/-- An honest signer of the store's justified checkpoint puts its justified block above the root.

The signer is not corrupted at a step whose wire carries the vote, and no envelope forges a vote.

The caller is read at the start of the call's slot, the store at the end of the coverage window.

Otherwise two honest stores collide on a block. -/
private theorem justified_descends_of_signer_direct
    (x : Framework.RealStsMulticastMultisetLog.Exec
      (honestNode config checks sources anchorState anchorBlock assignment genesisTimeMs anchor))
    (unforgeable : UnforgeableOnRun x)
    (hclock : Framework.RealStsMulticastMultisetLog.ClockAtTime x.toObservedRun)
    (hacts : Framework.RealStsMulticastMultisetLog.ActsWithinSkew 0 x.toObservedRun)
    {Δ ΔW since time T : ℕ} {root : Root} {callEpoch : Epoch} {callSlot : Slot} {callStart : UInt64}
    {u : ValidatorIndex} {n : ℕ} {block : BeaconBlock preset fork}
    (anchored : getForkchoiceStore config anchorState anchorBlock = .ok anchor)
    (anchorSlot : anchorBlock.slot = anchorState.slot)
    (anchorBoundary : isStartSlotAtEpoch preset anchorBlock.slot = .ok true)
    (positive : 0 < preset.SLOTS_PER_EPOCH.toNat)
    (fits : DelayFits fork config genesisTimeMs Δ)
    (roots : HeldBlockStateRootsNonzero x time)
    {lu : Framework.RealStsMulticastMultisetLog.Local _ _ _}
    (callerKnown : (x.cfg n).nodes u = some lu) {tu : ℕ} (callerClock : (x.cfg n).clock u = some tu)
    (callerHeld : lu.st.state.blocks[root]? = some block)
    (callerTime : tu ≤ time)
    (callStartOk : computeTimeAtSlotMs config genesisTimeMs callSlot = .ok callStart)
    (timeEq : tu = callStart.toNat) (blockLe : block.slot ≤ callSlot)
    (callEpochEq : computeEpochAtSlot preset callSlot = callEpoch)
    (covers : HonestHeadsCover x 0 ΔW root since tu T) (high : T ≤ time)
    {w : ValidatorIndex} {k : ℕ} {head : ForkChoiceNode} {current : Slot}
    {lw : Framework.RealStsMulticastMultisetLog.Local _ _ _}
    (receiverKnown : (x.cfg k).nodes w = some lw) {tw : ℕ}
    (receiverClock : (x.cfg k).clock w = some tw)
    (atTime : tw = T)
    (upToDate : UpToDate config checks sources tw lw.st.view lw.st.state)
    (headOk : lw.st.state.getHead config = .ok head)
    (currentOk : lw.st.state.getCurrentSlot config = .ok current)
    (later : callEpoch < lw.st.state.justifiedCheckpoint.epoch)
    {anchorTime : UInt64}
    (anchorTimeOk : computeTimeAtSlotMs config genesisTimeMs anchorBlock.slot = .ok anchorTime)
    {signLo : ℕ} (signLoAnchor : signLo ≤ anchorTime.toNat) (signLoSince : signLo ≤ since)
    (signRoom : ΔW ≤ signLo)
    (signer : ∃ v ∈ UpHonest x (signLo - ΔW) time, UpAtSlotStarts x v since time ∧
      ∃ i, v ∉ (x.cfg i).adv ∧ x.stamp i ≤ x.stamp k ∧ ∃ m ∈ sentOf (x.cfg i),
      ∃ data, (v, data) ∈ statements config checks anchorState anchorBlock m ∧
        data.target = lw.st.state.justifiedCheckpoint ∧ data.slot < current) :
    lw.st.state.isAncestor
      ⟨lw.st.state.justifiedCheckpoint.root, .pending⟩ ⟨root, .pending⟩ = .ok true ∨
      HonestCollision x time := by
  obtain ⟨v, mem, up, i, honest, -, m, sent, data, member, target, before⟩ := signer
  have laterData : callEpoch < data.target.epoch := target ▸ later
  -- The signer voted for the checkpoint at its duty, after the call and before the store's time.
  obtain ⟨k', lv, tv, signerKnown, signerClock, low', high', duty⟩ :=
    signer_duty_window_direct x unforgeable fits callStartOk callEpochEq receiverKnown
      receiverClock upToDate currentOk honest sent member laterData before
  -- The store holds its justified block, at the end of its head's walk.
  have justifiedKnown : ∃ b, lw.st.state.blocks[
      lw.st.state.justifiedCheckpoint.root]? = some b := by
    exact Store.held_of_isAncestor (Store.isAncestor_getHead headOk)
  -- The first slot of a later epoch is above the call slot, hence above the block.
  have boundaryLe : block.slot.toNat ≤
      lw.st.state.justifiedCheckpoint.epoch.toNat * preset.SLOTS_PER_EPOCH.toNat := by
    have epochLt := UInt64.lt_iff_toNat_lt.mp later
    rw [← callEpochEq] at epochLt
    simp only [computeEpochAtSlot, UInt64.toNat_div] at epochLt
    have blockNat := UInt64.le_iff_toNat_le.mp blockLe
    have below : callSlot.toNat < callSlot.toNat / preset.SLOTS_PER_EPOCH.toNat *
        preset.SLOTS_PER_EPOCH.toNat + preset.SLOTS_PER_EPOCH.toNat :=
      Nat.lt_div_mul_add positive
    have above := Nat.mul_le_mul_right preset.SLOTS_PER_EPOCH.toNat (Nat.succ_le_of_lt epochLt)
    rw [Nat.succ_mul] at above
    omega
  -- The anchor block's slot starts by the call: the caller holds the root's block, at or after it.
  have anchorLe : anchorTime.toNat ≤ tu := by
    have callerReached := (reachable_direct x (fun _ => Store.Reachable.anchor anchored) n u lu
      callerKnown).1
    have anchorSlotLe := callerReached.anchorSlot_le (UInt64.le_of_eq anchorSlot) callerHeld
    obtain ⟨anchorTime', anchorTimeOk', -, anchorLeStart⟩ :=
      exists_timeAtSlotMs_of_le (UInt64.le_trans anchorSlotLe blockLe) callStartOk
    rw [anchorTimeOk, Except.ok.injEq] at anchorTimeOk'
    subst anchorTime'
    have := UInt64.le_iff_toNat_le.mp anchorLeStart
    omega
  -- The signer is in the moved honest set, so it meets the condition at its signings after a call.
  have signerCondition := signerCondition_of_upHonest x hclock hacts signRoom signLoSince mem up
  -- The coverage at that time puts the signer's head above the root.
  --
  -- The checkpoint is that head's block at the start of a later epoch, so it sits above the root.
  --
  -- The store agrees with the signer on that walk, as honest stores agree on blocks.
  exact justified_descends_of_duty_direct x anchored anchorSlot anchorBoundary roots
    callerKnown callerClock callerHeld callerTime covers high receiverKnown receiverClock atTime
    justifiedKnown boundaryLe signerKnown signerClock duty
    (fun n l t data known clock may low lt =>
      signerCondition n l t data known clock may (signLoAnchor.trans (anchorLe.trans low))
        (Nat.lt_of_lt_of_le lt high))
    target (by omega) high'

/-! ## The stake where honest stores count votes -/

/-- A state where a store counts votes has active stake above one and a half increments.

The store is read at a step where its validator's own clock reads at most the time. -/
private theorem counted_stake_large_direct
    (x : Framework.RealStsMulticastMultisetLog.Exec
      (honestNode config checks sources anchorState anchorBlock assignment genesisTimeMs anchor))
    {g : ForkedBeaconState preset} {horizon : Epoch} {last : ℕ}
    (anchored : getForkchoiceStore config anchorState anchorBlock = .ok anchor)
    (anchorSlot : anchorBlock.slot = anchorState.slot)
    (genesis : Genesis config checks g) (pre : Run config checks g ⟨fork, anchorState⟩)
    (absent : AnchorParentAbsent x last) (heldEarly : HeldStatesBeforeUpgrade x last)
    (enough : HeldRunStakeFloor x pre horizon last)
    (terminal : HeldTerminalStakeFloor x horizon last)
    {w : ValidatorIndex} {k : ℕ} {l : Framework.RealStsMulticastMultisetLog.Local _ _ _}
    (known : (x.cfg k).nodes w = some l) {t : ℕ} (clock : (x.cfg k).clock w = some t)
    (bound : t ≤ last)
    {root : Root} {base counted : BeaconState preset fork}
    (held : l.st.state.blockStates[root]? = some base)
    (shape : counted = base ∨
      ∃ (state : BeaconState preset fork) (childRoot : Root) (child : BeaconBlock preset fork),
        l.st.state.blocks[childRoot]? = some child ∧ child.parentRoot = root ∧
        state.slot < child.slot ∧
        (state = base ∨ ∃ slot, processSlots config checks base slot = .ok state) ∧
        (state.slot.toNat + 1) % preset.SLOTS_PER_EPOCH.toNat = 0 ∧
        processSlot state = .ok counted)
    -- The count is after the first two epochs.
    (later : GENESIS_EPOCH + 1 < getCurrentEpoch counted)
    (upper : (getCurrentEpoch counted).toNat ≤ horizon.toNat + 1) :
    3 * preset.EFFECTIVE_BALANCE_INCREMENT.toNat <
      2 * stake (fun index => balanceAt counted index.toNat)
        (getActiveValidatorIndices counted (getCurrentEpoch counted)).toFinset := by
  have reached := (forwardReachableWith_direct x
    (fun _ => Store.ForwardReachableWith.anchor anchored) k w l known).1
  have early : ∀ next ∈ config.nextFork fork, ∀ ⦃root : Root⦄ ⦃state : BeaconState preset fork⦄,
      l.st.state.blockStates[root]? = some state →
      state.slot.toNat < next.2.toNat * preset.SLOTS_PER_EPOCH.toNat :=
    fun next scheduled root state found =>
      heldEarly w k l t known clock bound next scheduled root state found
  rcases shape with rfl | ⟨state, childRoot, child, childFound, parent, before, path, boundary,
    countedOk⟩
  -- A pull-up counts in a held state, where the terminal floor bounds the stake of the keys.
  --
  -- Distinct keys make the stake of the keys that of the indices.
  · -- A pull-up: the terminal floor, with distinct keys.
    have floor := terminal w k l t known clock bound root counted held upper later
    rw [stake_activeKeys_eq (reached.pubkeysDistinct_of_blockState (UInt64.le_of_eq anchorSlot)
      (absent w k l t known clock bound) early pre genesis held)] at floor
    exact floor
  -- An epoch step on the way to a held child counts in an epoch call of the run to that child.
  --
  -- There the run floor bounds it.
  · -- An epoch step: the run floor at the epoch call.
    exact reached.countedRun_enoughStake (UInt64.le_of_eq anchorSlot)
      (absent w k l t known clock bound) early pre (enough w k l t known clock bound) genesis held
      childFound parent before path boundary countedOk later upper

/-! ## The caller's finalized checkpoints -/

/-- Honest stores up to a time are reachable and agree on their blocks, or two of them collide.

A store is up to the time at a step where its validator's own clock reads at most the time. -/
private theorem historical_stores_or_collision_direct
    (x : Framework.RealStsMulticastMultisetLog.Exec
      (honestNode config checks sources anchorState anchorBlock assignment genesisTimeMs anchor))
    (anchored : getForkchoiceStore config anchorState anchorBlock = .ok anchor) (time : ℕ) :
    ((∀ a i l, (x.cfg i).nodes a = some l →
        Store.Reachable config anchorState anchorBlock l.st.state) ∧
      ∀ a b i j la lb ta tb, (x.cfg i).nodes a = some la → (x.cfg i).clock a = some ta →
        ta ≤ time → (x.cfg j).nodes b = some lb → (x.cfg j).clock b = some tb → tb ≤ time →
        ∀ (r : Root) (left right : BeaconBlock preset fork),
          la.st.state.blocks[r]? = some left → lb.st.state.blocks[r]? = some right →
          left = right) ∨
      HonestCollision x time := by
  rcases blocksAgree_or_collision_direct x time with agree | collision
  · exact .inl ⟨fun a i l known => (reachable_direct x
      (fun _ => Store.Reachable.anchor anchored) i a l known).1, agree⟩
  · exact .inr collision

/-- The caller's finalized checkpoints from any earlier step fit a block below its head.

The caller is read at a step where its own clock reads at most the time.

The earlier checkpoints are those of the caller's stores at earlier steps. -/
private theorem caller_fits_below_head_direct
    (x : Framework.RealStsMulticastMultisetLog.Exec
      (honestNode config checks sources anchorState anchorBlock assignment genesisTimeMs anchor))
    (anchored : getForkchoiceStore config anchorState anchorBlock = .ok anchor)
    (sound : Invariant anchorState)
    (slots : 0 < config.SLOT_DURATION_MS) (anchorSlot : anchorBlock.slot = anchorState.slot)
    {last : ℕ}
    (chain : ∀ w i k li lk tk, i ≤ k → (x.cfg i).nodes w = some li →
      (x.cfg k).nodes w = some lk → (x.cfg k).clock w = some tk → tk ≤ last →
      lk.st.state.getCheckpointBlock lk.st.state.justifiedCheckpoint.root
        li.st.state.finalizedCheckpoint.epoch = .ok li.st.state.finalizedCheckpoint.root)
    (absent : ∀ a i l t, (x.cfg i).nodes a = some l → (x.cfg i).clock a = some t → t ≤ last →
      l.st.state.blocks[anchorBlock.parentRoot]? = none)
    {u : ValidatorIndex} {n : ℕ} {lu : Framework.RealStsMulticastMultisetLog.Local _ _ _}
    (callerKnown : (x.cfg n).nodes u = some lu) {tu : ℕ}
    (callerClock : (x.cfg n).clock u = some tu) (bounded : tu ≤ last)
    {head : ForkChoiceNode} (headOk : lu.st.state.getHead config = .ok head)
    {below : Root} {belowBlock : BeaconBlock preset fork}
    (belowFound : lu.st.state.blocks[below]? = some belowBlock)
    (headDescends : lu.st.state.isAncestor head ⟨below, .pending⟩ = .ok true)
    {epoch : Epoch} (epochOk : lu.st.state.getCurrentStoreEpoch config = .ok epoch)
    -- The block's epoch is at most one before the caller's current epoch.
    (near : epoch.toNat ≤ (computeEpochAtSlot preset belowBlock.slot).toNat + 1) :
    ∀ k' ≤ n, ∀ l', (x.cfg k').nodes u = some l' → ∃ boundary,
      computeStartSlotAtEpoch preset l'.st.state.finalizedCheckpoint.epoch =
        .ok boundary ∧ boundary ≤ belowBlock.slot ∧
      lu.st.state.getCheckpointBlock below l'.st.state.finalizedCheckpoint.epoch =
        .ok l'.st.state.finalizedCheckpoint.root := by
  intro k' le l' earlierKnown
  set store := lu.st.state
  have forward := (forwardReachable_direct x
    (fun _ => Store.ForwardReachable.anchor anchored) n u lu callerKnown).1
  have reached := forward.reachable
  -- The finalized epoch is at most the current one's predecessor, or the anchor's.
  have finalBound := forward.finalized_epoch_le_previous sound slots (UInt64.le_of_eq anchorSlot)
    epochOk
  have advanced := (checkpointsAdvance_of_le_direct x u le earlierKnown callerKnown).2.epoch_le
  have earlier := UInt64.le_iff_toNat_le.mp advanced
  have anchorBelow := reached.anchorSlot_le (UInt64.le_of_eq anchorSlot) belowFound
  have anchorEpoch : (getCurrentEpoch anchorState).toNat ≤
      (computeEpochAtSlot preset belowBlock.slot).toNat := by
    rw [getCurrentEpoch, ← anchorSlot]
    exact epoch_le_of_slot_le _ _ (UInt64.le_iff_toNat_le.mp anchorBelow)
  set finalEpoch := l'.st.state.finalizedCheckpoint.epoch
  have epochLe : finalEpoch.toNat ≤ (computeEpochAtSlot preset belowBlock.slot).toNat := by
    have := Nat.le_trans earlier finalBound
    omega
  -- So the boundary of that epoch exists and lies at or before the block.
  have boundaryFits : finalEpoch.toNat * preset.SLOTS_PER_EPOCH.toNat ≤ belowBlock.slot.toNat := by
    have scaled := Nat.mul_le_mul_right preset.SLOTS_PER_EPOCH.toNat epochLe
    simp only [computeEpochAtSlot, UInt64.toNat_div] at scaled
    exact scaled.trans (Nat.div_mul_le_self _ _)
  have boundaryOk : computeStartSlotAtEpoch preset finalEpoch =
      .ok (finalEpoch * preset.SLOTS_PER_EPOCH) := by
    have := belowBlock.slot.toNat_lt
    refine computeStartSlotAtEpoch_ok_iff.mpr ⟨by omega, ?_⟩
    rw [UInt64.toNat_mul, Nat.mod_eq_of_lt (by omega)]
  have boundaryLe : finalEpoch * preset.SLOTS_PER_EPOCH ≤ belowBlock.slot := by
    have := belowBlock.slot.toNat_lt
    rw [UInt64.le_iff_toNat_le, UInt64.toNat_mul, Nat.mod_eq_of_lt (by omega)]
    exact boundaryFits
  refine ⟨_, boundaryOk, boundaryLe, ?_⟩
  -- The block's walk back then reaches the finalized block.
  --
  -- The justified block reads the finalized block at that epoch.
  have justifiedRead := chain u k' n l' lu tu le earlierKnown callerKnown callerClock bounded
  have lower := reached.parentsBelow (UInt64.le_of_eq anchorSlot)
    (absent u n lu tu callerKnown callerClock bounded)
  -- The head is the justified block or a viable node of the filtered tree.
  have headPending : store.isAncestor ⟨head.root, .pending⟩ ⟨below, .pending⟩ = .ok true := by
    rw [← Store.isAncestor_getHead_root headOk]
    exact headDescends
  obtain ⟨headBlock, headFound, -⟩ := Store.slot_le_of_isAncestor belowFound headPending
  have headRead := headOk
  unfold Store.getHead at headOk
  cases tree : store.getFilteredNodeTree config with
  | error err => simp [store, tree, bind, Except.bind] at headOk
  | ok nodes =>
    simp only [store, tree, bind, Except.bind] at headOk
    have atJustified (same : head.root = store.justifiedCheckpoint.root) :
        store.isAncestor ⟨store.justifiedCheckpoint.root, .pending⟩ ⟨head.root, .pending⟩ =
          .ok true := by
      rw [same]
      exact Store.isAncestor_self (same ▸ headFound)
    have covered : store.isAncestor ⟨store.justifiedCheckpoint.root, .pending⟩
          ⟨head.root, .pending⟩ = .ok true ∨ (⟨head.root, .pending⟩ : ForkChoiceNode) ∈ nodes := by
      split at headOk
      · -- From Gloas with no viable node, the head is the justified block's empty node.
        simp only [pure, Except.pure, Except.ok.injEq] at headOk
        exact .inl (atJustified (by rw [← headOk]))
      rcases Store.getHeadFrom_mem headOk with same | member
      · exact .inl (atJustified (by rw [same]))
      right
      by_cases gloas : .glamsterdam ≤ fork
      · exact pending_mem_of_mem_filtered lower gloas tree member
      · have pending := Store.getHead_pending (Nat.lt_of_not_le gloas) headRead
        obtain ⟨headRoot, status⟩ := head
        simp only at pending
        subst pending
        exact member
    -- The walk passes through the justified block when that block covers it.
    --
    -- Otherwise it passes through the viable head.
    rcases rootFinal_or_justified_covers_direct x anchored anchorSlot chain callerKnown callerClock
        bounded lower headFound tree covered with justifiedCovers | fits
    · -- The justified block descends from the head, so from the block below it.
      have belowJustified := Store.isAncestor_trans (middle := ⟨head.root, .pending⟩)
        headFound belowFound justifiedCovers headPending
      exact Store.getCheckpointBlock_of_descendant belowFound belowJustified boundaryOk boundaryLe
        justifiedRead
    · obtain ⟨boundary', boundaryOk', -, headFinal⟩ := fits k' le l' earlierKnown
      exact Store.getCheckpointBlock_of_descendant belowFound headPending boundaryOk boundaryLe
        headFinal

end EthLib.Consensus.Models.Network.Direct
