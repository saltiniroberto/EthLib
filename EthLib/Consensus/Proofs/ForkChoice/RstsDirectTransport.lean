module

public import EthLib.Consensus.Proofs.ForkChoice.RstsDirectMiddle
public import EthLib.Consensus.Proofs.ForkChoice.RstsDirectStore
public import EthLib.Consensus.Proofs.ForkChoice.RstsDirectViews
public import EthLib.Consensus.Proofs.ForkChoice.RstsDirectDuties
public import EthLib.Consensus.Proofs.ForkChoice.RstsDirectHistorical
public import EthLib.Consensus.Proofs.ForkChoice.RstsDirectSigned
public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.HistoricalTransport
public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.ReceiverExits
import EthLib.Consensus.Proofs.ForkChoice.SiblingCap
import EthLib.Consensus.Proofs.Transition.FfgStake
import Batteries.Data.UInt
import all EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.HistoricalTransport
import all EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.ReceiverExits

/-!
# Proofs: the windows that honest receivers read, directly on the runs of the rsts framework

A receiver reads the committees of a window above a parent, and the stake of the voters in it.

The time of a store is the reading of its validator's own clock at the step where it is read.

A counted validator, or a signer on the wire, is honest at a step when not corrupted there.

Each theorem holds on every run, with crashes, crashes during a reaction, restarts and corruptions.

Where two validators' clocks are compared, the order is a hypothesis.
-/

@[expose] public section

namespace EthLib.Consensus.Models.Network.Direct

open Base Uint64 Models Serialization.Ssz

variable {preset : Preset} {fork : Fork}

variable {config : Config} {checks : SignatureChecks} {sources : BlockSources preset fork}
  {anchorState : BeaconState preset fork} {anchorBlock : BeaconBlock preset fork}
  {assignment : Assignment preset} {genesisTimeMs : UInt64} {anchor : Store preset fork}

/-! ## The voters of a head's window -/

/-- Each voter below the parent is in the head's window, given the premise for newly active ones.

A vote two epochs after the parent has a window that holds the whole epoch before its target.

The heads are those of stores at steps where their own clocks read from the first time to the last.
-/
theorem votersInHeadWindow_of_newlyActive_direct
    (x : Framework.RealStsMulticastMultisetLog.Exec
      (honestNode config checks sources anchorState anchorBlock assignment genesisTimeMs anchor))
    {parentRoot : Root} {first last : ℕ}
    (anchorStore : getForkchoiceStore config anchorState anchorBlock = .ok anchor)
    (anchorSlot : anchorBlock.slot ≤ anchorState.slot)
    (positive : 0 < preset.SLOTS_PER_EPOCH.toNat)
    (minLookahead : 1 ≤ preset.MIN_SEED_LOOKAHEAD.toNat)
    (maxLookahead : 1 ≤ preset.MAX_SEED_LOOKAHEAD.toNat)
    (ring : preset.MIN_SEED_LOOKAHEAD.toNat + 3 < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    (newVoters : NewlyActiveVotersInHeadWindow x parentRoot first last) :
    VotersInHeadWindow x parentRoot first last := by
  intro w k l t known clock after time parent members v attestation inWindow
  obtain ⟨head, current, first, finish, epoch, headRead, parentFound, descends, slotRead,
    epochRead, horizon, firstOk, lastOk, window, origin, voteDescends, low, high⟩ := id inWindow
  have reached := (forwardReachableWith_direct x
    (fun _ => Store.ForwardReachableWith.anchor anchorStore) k w l known).1
  obtain ⟨headState, headFound⟩ := headState_of_descends reached parentFound descends
  by_cases near : attestation.data.target.epoch.toNat ≤
      (computeEpochAtSlot preset parent.slot).toNat + 1
  · exact mem_window_of_near_vote reached anchorSlot minLookahead maxLookahead ring headFound
      parentFound descends slotRead epochRead horizon firstOk window origin voteDescends low high
      near
  -- The target is the current epoch, two epochs after the ancestor.
  obtain ⟨slot, slotOk, past⟩ := origin.past
  rw [slotRead, Except.ok.injEq] at slotOk
  subst slot
  have epochEq : computeEpochAtSlot preset current = epoch := by
    simpa [Store.getCurrentStoreEpoch, slotRead, bind, Except.bind, pure, Except.pure]
      using epochRead
  have targetNat : attestation.data.target.epoch.toNat =
      attestation.data.slot.toNat / preset.SLOTS_PER_EPOCH.toNat := by
    rw [origin.targetEpoch, computeEpochAtSlot, UInt64.toNat_div]
  have currentNat : epoch.toNat = current.toNat / preset.SLOTS_PER_EPOCH.toNat := by
    rw [← epochEq, computeEpochAtSlot, UInt64.toNat_div]
  have parentNat : (computeEpochAtSlot preset parent.slot).toNat =
      parent.slot.toNat / preset.SLOTS_PER_EPOCH.toNat := by
    rw [computeEpochAtSlot, UInt64.toNat_div]
  have targetLe : attestation.data.target.epoch.toNat ≤ epoch.toNat := by
    rw [targetNat, currentNat]
    exact Nat.div_le_div_right (UInt64.le_of_lt past |> UInt64.le_iff_toNat_le.mp)
  have far : (computeEpochAtSlot preset parent.slot).toNat + 2 =
      attestation.data.target.epoch.toNat := by omega
  obtain ⟨targetState, -, stored, -⟩ := origin.committees
  let previous : Epoch := attestation.data.target.epoch - 1
  have previousNat : previous.toNat + 1 = attestation.data.target.epoch.toNat := by
    have one : (1 : Epoch) ≤ attestation.data.target.epoch :=
      UInt64.le_iff_toNat_le.mpr (by simp only [UInt64.toNat_one]; omega)
    simp only [previous, UInt64.toNat_sub_of_le _ _ one, UInt64.toNat_one]
    omega
  rcases reached.active_or_newlyActive_of_voteOrigin anchorSlot maxLookahead parentFound descends
      origin voteDescends (by omega) previousNat stored (Store.blockState_ok_iff.mp headFound)
    with active | ⟨voter, voterFound, fresh⟩
  · -- The window holds the whole epoch before the target.
    have firstNat := (addChecked_ok_iff.mp firstOk).2
    have finishNat := (subChecked_ok_iff.mp lastOk)
    simp only [UInt64.toNat_one] at firstNat finishNat
    have parentLt : parent.slot.toNat < previous.toNat * preset.SLOTS_PER_EPOCH.toNat := by
      have := Nat.lt_div_mul_add (a := parent.slot.toNat) positive
      rw [← parentNat] at this
      have same : previous.toNat = (computeEpochAtSlot preset parent.slot).toNat + 1 := by omega
      rw [same, Nat.succ_mul]
      exact this
    have currentLe : attestation.data.target.epoch.toNat * preset.SLOTS_PER_EPOCH.toNat ≤
        current.toNat := by
      have := Nat.div_mul_le_self current.toNat preset.SLOTS_PER_EPOCH.toNat
      rw [← currentNat] at this
      exact Nat.le_trans (Nat.mul_le_mul_right _ targetLe) this
    exact Store.mem_getCommitteesBetweenSlots_of_active positive window headFound
      (by omega) (by rw [previousNat]; omega) active
  · exact newVoters w k l t known clock after time parent members v attestation targetState voter
      inWindow far stored voterFound fresh

/-- Every child supporter lies in the actual window, through the window-membership premise.

The store is read at a step where its validator's own clock reads within the premise's interval.
-/
private theorem mem_window_of_mem_supporters_direct
    {x : Framework.RealStsMulticastMultisetLog.Exec
      (honestNode config checks sources anchorState anchorBlock assignment genesisTimeMs anchor)}
    {since last n : ℕ} {u : ValidatorIndex}
    {parentRoot : Root} (membership : VotersInHeadWindow x parentRoot since last)
    {lu : Framework.RealStsMulticastMultisetLog.Local _ _ _}
    (callerKnown : (x.cfg n).nodes u = some lu) {tu : ℕ}
    (callerClock : (x.cfg n).clock u = some tu) (after : since ≤ tu) (time : tu ≤ last)
    (reached : Store.ForwardReachableWith config checks anchorState anchorBlock lu.st.state)
    (lower : lu.st.state.ParentsBelow)
    {head : ForkChoiceNode} {parent : BeaconBlock preset fork}
    {current first finish : Slot} {epoch : Epoch} {members : Std.TreeSet ValidatorIndex}
    {nodes : List ForkChoiceNode} {state : BeaconState preset fork} {c : Option Root} {i : ℕ}
    (headRead : lu.st.state.getHead config = .ok head)
    (parentFound : lu.st.state.blocks[parentRoot]? = some parent)
    (descends : lu.st.state.isAncestor ⟨head.root, .pending⟩ ⟨parentRoot, .pending⟩ = .ok true)
    (slotRead : lu.st.state.getCurrentSlot config = .ok current)
    (epochRead : lu.st.state.getCurrentStoreEpoch config = .ok epoch)
    (horizon : epoch.toNat ≤ (computeEpochAtSlot preset parent.slot).toNat + 2)
    (firstOk : addChecked parent.slot 1 = .ok first)
    (lastOk : subChecked current 1 = .ok finish)
    (window : lu.st.state.getCommitteesBetweenSlots head.root first finish = .ok members)
    (child : (Store.blockTree lower).IsChild c (some parentRoot))
    (supporter : i ∈ Models.ForkChoice.supporters (Store.voters state)
      (Store.view lower nodes) c) : i.toUInt64 ∈ members := by
  obtain ⟨childRoot, childBlock, attestation, -, childFound, childParent, origin, above⟩ :=
    reached.exists_voteOrigin_of_mem_supporters child supporter
  obtain ⟨low, high⟩ := Store.slot_mem_range_of_voteOrigin lower parentFound childFound childParent
    slotRead firstOk lastOk origin above
  obtain ⟨voted, votedFound, -⟩ := origin.voted
  have isChild : (Store.blockTree lower).IsChild (some childRoot) (some parentRoot) :=
    Store.blockTree_isChild_iff.mpr ⟨childBlock, childFound, childParent⟩
  have voteDescends := Store.isAncestor_of_blockTree_ancestor (lower := lower)
    votedFound parentFound (isChild.ancestor.trans above)
  exact membership u n lu tu callerKnown callerClock after time parent members _ attestation
    ⟨head, current, first, finish, epoch, headRead, parentFound, descends, slotRead, epochRead,
      horizon, firstOk, lastOk, window, origin, voteDescends, low, high⟩

open Models.ForkChoice in
/-- From Gloas, each supporter of a strict descendant of the parent's pending node is in the window.

Its vote is for the parent with a payload status after the parent's slot, or for a later block.

The store is read at a step where its validator's own clock reads within the premise's interval.
-/
private theorem mem_window_of_mem_nodeSupporters_direct
    {x : Framework.RealStsMulticastMultisetLog.Exec
      (honestNode config checks sources anchorState anchorBlock assignment genesisTimeMs anchor)}
    {since last n : ℕ} {u : ValidatorIndex}
    {parentRoot : Root} (membership : VotersInHeadWindow x parentRoot since last)
    {lu : Framework.RealStsMulticastMultisetLog.Local _ _ _}
    (callerKnown : (x.cfg n).nodes u = some lu) {tu : ℕ}
    (callerClock : (x.cfg n).clock u = some tu) (after : since ≤ tu) (time : tu ≤ last)
    (reached : Store.ForwardReachableWith config checks anchorState anchorBlock lu.st.state)
    (lower : lu.st.state.ParentsBelow) (gloas : .glamsterdam ≤ fork)
    {head : ForkChoiceNode} {parent : BeaconBlock preset fork}
    {current first finish : Slot} {epoch : Epoch} {members : Std.TreeSet ValidatorIndex}
    {nodes : List ForkChoiceNode} {state : BeaconState preset fork}
    {c : Option Root × Status} {i : ℕ}
    (headRead : lu.st.state.getHead config = .ok head)
    (parentFound : lu.st.state.blocks[parentRoot]? = some parent)
    (descends : lu.st.state.isAncestor ⟨head.root, .pending⟩ ⟨parentRoot, .pending⟩ = .ok true)
    (slotRead : lu.st.state.getCurrentSlot config = .ok current)
    (epochRead : lu.st.state.getCurrentStoreEpoch config = .ok epoch)
    (horizon : epoch.toNat ≤ (computeEpochAtSlot preset parent.slot).toNat + 2)
    (firstOk : addChecked parent.slot 1 = .ok first)
    (lastOk : subChecked current 1 = .ok finish)
    (window : lu.st.state.getCommitteesBetweenSlots head.root first finish = .ok members)
    (below : (Store.nodeTree lower).Ancestor (some parentRoot, none) c)
    (strict : c ≠ (some parentRoot, none))
    (supporter : i ∈ supporters (Store.voters state) (Store.nodeView lower nodes) c) :
    i.toUInt64 ∈ members := by
  classical
  simp only [supporters, Finset.mem_filter] at supporter
  obtain ⟨-, m, latest, above⟩ := supporter
  change lu.st.state.latestNode i.toUInt64 = some m at latest
  unfold Store.latestNode at latest
  split at latest
  · exact absurd latest (by simp)
  cases messageFound : lu.st.state.latestMessages[i.toUInt64]? with
  | none => simp [messageFound] at latest
  | some message =>
  cases supportedOk : lu.st.state.getSupportedNode message with
  | error err => simp [messageFound, supportedOk, Except.toOption] at latest
  | ok node =>
  simp only [messageFound, supportedOk, Option.bind_some, Except.toOption, Option.map_some,
    Option.some.injEq] at latest
  subst latest
  obtain ⟨attestation, rfl, origin⟩ := reached.forwardReachable.votesHaveOrigins messageFound
  have rooted : node.root = attestation.data.beaconBlockRoot :=
    Store.getSupportedNode_root supportedOk
  have blockBelow : (Store.blockTree lower).Ancestor (some parentRoot)
      (some attestation.data.beaconBlockRoot) :=
    rooted ▸ BlockTree.payloadTree_ancestor_fst (below.trans above)
  obtain ⟨voted, votedFound, votedLe⟩ := origin.voted
  have voteDescends := Store.isAncestor_of_blockTree_ancestor (lower := lower)
    votedFound parentFound blockBelow
  obtain ⟨current', currentOk, past⟩ := origin.past
  rw [slotRead] at currentOk
  cases currentOk
  have firstNat := Uint64.addChecked_ok_iff.mp firstOk
  obtain ⟨le, eq⟩ := subChecked_ok_iff.mp lastOk
  have pastNat := UInt64.lt_iff_toNat_lt.mp past
  simp only [UInt64.toNat_one] at le eq firstNat
  have high : attestation.data.slot ≤ finish := by
    rw [UInt64.le_iff_toNat_le]
    omega
  -- The vote is after the parent's slot: a payload node of the parent, or a later block.
  have later : parent.slot < attestation.data.slot := by
    by_cases same : attestation.data.beaconBlockRoot = parentRoot
    · by_contra notLater
      have pending := Store.getSupportedNode_of_same_slot gloas
        (message := LatestMessage.ofAttestation attestation)
        (by simpa [LatestMessage.ofAttestation, same] using parentFound)
        (by simpa [LatestMessage.ofAttestation] using UInt64.not_lt.mp notLater)
      rw [supportedOk, Except.ok.injEq] at pending
      subst pending
      apply strict
      have top : (ForkChoiceNode.toModel ⟨(LatestMessage.ofAttestation attestation).root,
          .pending⟩) = (some parentRoot, none) := by
        simp [ForkChoiceNode.toModel, LatestMessage.ofAttestation, same, PayloadStatus.toStatus]
      rw [top] at above
      exact (below.antisymm above).symm
    · obtain ⟨child, isChild, chain⟩ := blockBelow.exists_child (by simpa using Ne.symm same)
      rcases child with _ | childRoot
      · exact absurd rfl isChild.1
      obtain ⟨childBlock, childFound, childParent⟩ := Store.blockTree_isChild_iff.mp isChild
      have parentLower := lower _ childBlock parent childFound (childParent ▸ parentFound)
      have heights := chain.height_le
      rw [Store.blockTree_height_of childFound, Store.blockTree_height_of votedFound] at heights
      exact UInt64.lt_of_lt_of_le parentLower
        (UInt64.le_trans (UInt64.le_iff_toNat_le.mpr (by omega)) votedLe)
  have low : first ≤ attestation.data.slot := by
    have := UInt64.lt_iff_toNat_lt.mp later
    rw [UInt64.le_iff_toNat_le]
    omega
  exact membership u n lu tu callerKnown callerClock after time parent members _ attestation
    ⟨head, current, first, finish, epoch, headRead, parentFound, descends, slotRead, epochRead,
      horizon, firstOk, lastOk, window, origin, voteDescends, low, high⟩

open Models.ForkChoice Classical in
/-- A finite-window margin makes a block heavier than a sibling, including the boost.

The store is read at a step where its validator's own clock reads within the premise's interval.

The margin counts the parent voters of any set. -/
private theorem sibling_weight_lt_of_window_margin_direct
    {x : Framework.RealStsMulticastMultisetLog.Exec
      (honestNode config checks sources anchorState anchorBlock assignment genesisTimeMs anchor)}
    {since last n : ℕ} {u : ValidatorIndex} {root : Root} {block parent : BeaconBlock preset fork}
    {J : Set ValidatorIndex}
    (membership : VotersInHeadWindow x block.parentRoot since last)
    {lu : Framework.RealStsMulticastMultisetLog.Local _ _ _}
    (callerKnown : (x.cfg n).nodes u = some lu) {tu : ℕ}
    (callerClock : (x.cfg n).clock u = some tu) (after : since ≤ tu) (time : tu ≤ last)
    (reached : Store.ForwardReachableWith config checks anchorState anchorBlock lu.st.state)
    (lower : lu.st.state.ParentsBelow)
    {head : ForkChoiceNode} {state : BeaconState preset fork}
    (within : state.RegistryWithinLimit)
    (nodes : List ForkChoiceNode) (boosted : Option (Option Root)) (score : ℕ)
    {sibling : Option Root}
    {current first finish shortLast : Slot} {epoch : Epoch}
    {members participants : Std.TreeSet ValidatorIndex}
    (headRead : lu.st.state.getHead config = .ok head)
    (found : lu.st.state.blocks[root]? = some block)
    (parentFound : lu.st.state.blocks[block.parentRoot]? = some parent)
    (descends : lu.st.state.isAncestor ⟨head.root, .pending⟩
      ⟨block.parentRoot, .pending⟩ = .ok true)
    (slotRead : lu.st.state.getCurrentSlot config = .ok current)
    (epochRead : lu.st.state.getCurrentStoreEpoch config = .ok epoch)
    (horizon : epoch.toNat ≤ (computeEpochAtSlot preset parent.slot).toNat + 2)
    (firstOk : addChecked parent.slot 1 = .ok first)
    (lastOk : subChecked current 1 = .ok finish)
    (window : lu.st.state.getCommitteesBetweenSlots head.root first finish = .ok members)
    (shortWindow : lu.st.state.getCommitteesBetweenSlots head.root first shortLast =
      .ok participants)
    (shortBefore : shortLast ≤ finish)
    (siblingChild : sibling ∈ children (Store.view lower nodes) (some block.parentRoot))
    (distinct : sibling ≠ some root)
    (margin : stake (fun v => balanceAt state v.toNat) (Store.activeMembers state members) +
      score < 2 * weight (Store.voters state).insertNone (boostStake (balanceAt state) score)
        ((Store.view lower nodes).withBoost boosted) (some root) +
      stake (fun v => balanceAt state v.toNat)
        {v ∈ lu.st.state.parentVotersOf state participants block parent | v ∈ J}) :
    weight (Store.voters state).insertNone (boostStake (balanceAt state) score)
        ((Store.view lower nodes).withBoost boosted) sibling <
      weight (Store.voters state).insertNone (boostStake (balanceAt state) score)
        ((Store.view lower nodes).withBoost boosted) (some root) := by
  classical
  have bound := Store.weight_add_weight_add_stake_le_stake_withBoost lower within nodes boosted
    score found rfl siblingChild distinct (window := Store.activeMembers state members)
    (fun i member => by
      have child : ∃ c, (Store.blockTree lower).IsChild c (some block.parentRoot) ∧
          i ∈ supporters (Store.voters state) (Store.view lower nodes) c := by
        rcases Finset.mem_union.mp member with first | second
        · exact ⟨_, Store.blockTree_isChild_iff.mpr ⟨block, found, rfl⟩, first⟩
        · exact ⟨_, (mem_children.mp siblingChild).2, second⟩
      obtain ⟨c, isChild, supporter⟩ := child
      have member := mem_window_of_mem_supporters_direct membership callerKnown callerClock
        after time reached lower headRead parentFound descends slotRead epochRead horizon firstOk
        lastOk window isChild supporter
      obtain ⟨below, validator, atIndex, active⟩ :=
        Store.active_of_mem_voters (Finset.mem_of_mem_filter _ supporter)
      have back := toNat_toUInt64_of_lt within below
      exact Store.mem_activeMembers.mpr ⟨member, validator, by simpa only [back] using atIndex,
        active⟩)
    (N := {v ∈ lu.st.state.parentVotersOf state participants block parent | v ∈ J})
    (fun v member => by
      obtain ⟨inShort, validator, _⟩ := Store.mem_parentVotersOf.mp
        (Finset.mem_filter.mp member).1
      obtain ⟨entry, atIndex, _, active⟩ := validator
      exact Store.mem_activeMembers.mpr
        ⟨Store.mem_getCommitteesBetweenSlots_of_le shortWindow window shortBefore inShort,
          entry, atIndex, active⟩)
    (fun v member =>
      ⟨Store.not_mem_supporters_of_mem_parentVotersOf
        (Store.blockTree_isChild_iff.mpr ⟨block, found, rfl⟩) (Finset.mem_filter.mp member).1,
      Store.not_mem_supporters_of_mem_parentVotersOf (mem_children.mp siblingChild).2
        (Finset.mem_filter.mp member).1⟩)
  omega

/-! ## Reads of the receiver's own window -/

/-- A nonempty caller range supplies arithmetic for the receiver's full-window maximum.

The receiver's finalized checkpoint must be on its justified chain; from Gloas, registries fit.

The caller and the receiver are each read at a step where their own clocks read at most `time`.

Otherwise two honest stores collide on the parent's root. -/
theorem receiver_fullMaximum_of_head_window_direct
    (x : Framework.RealStsMulticastMultisetLog.Exec
      (honestNode config checks sources anchorState anchorBlock assignment genesisTimeMs anchor))
    (anchorStore : getForkchoiceStore config anchorState anchorBlock = .ok anchor)
    (sound : Invariant anchorState) (anchorSlot : anchorBlock.slot = anchorState.slot)
    (boundary : isStartSlotAtEpoch preset anchorBlock.slot = .ok true)
    (positive : 0 < preset.SLOTS_PER_EPOCH.toNat) {time : ℕ}
    (ceiling : CheckpointStakeCeiling x (2 * 10 ^ 17) time)
    (registries : .glamsterdam ≤ fork → HonestRegistriesWithinLimit x time)
    (absent : AnchorParentAbsent x time)
    {u w : ValidatorIndex} {n k : ℕ} {lu lw : Framework.RealStsMulticastMultisetLog.Local _ _ _}
    (callerKnown : (x.cfg n).nodes u = some lu) (receiverKnown : (x.cfg k).nodes w = some lw)
    {tu tw : ℕ} (callerClock : (x.cfg n).clock u = some tu)
    (receiverClock : (x.cfg k).clock w = some tw)
    (callerTime : tu ≤ time) (inTime : tw ≤ time)
    (finalizedRead : lw.st.state.getCheckpointBlock lw.st.state.justifiedCheckpoint.root
      lw.st.state.finalizedCheckpoint.epoch = .ok lw.st.state.finalizedCheckpoint.root)
    {head : ForkChoiceNode} {state source : BeaconState preset fork} {callerHead : Root}
    {parent : BeaconBlock preset fork} {parentRoot : Root}
    {current first last finish : Slot}
    {window : Std.TreeSet ValidatorIndex} {maximum : Gwei}
    (parentOk : lu.st.state.block parentRoot = .ok parent)
    (parentSafe : lw.st.state.isAncestor head ⟨parentRoot, .pending⟩ = .ok true)
    (firstOk : addChecked parent.slot 1 = .ok first)
    (headOk : lw.st.state.getHead config = .ok head)
    (cached : lw.st.state.checkpointState lw.st.state.justifiedCheckpoint = .ok state)
    (lastOk : subChecked current 1 = .ok finish)
    (windowOk : lw.st.state.getCommitteesBetweenSlots head.root first finish = .ok window)
    (nonempty : first ≤ last)
    (read : lu.st.state.computeCommitteeWeightBetweenSlots callerHead source first last =
      .ok maximum) :
    (∃ result, lw.st.state.computeCommitteeWeightBetweenSlots head.root state first finish =
      .ok result) ∨
    HonestCollision x time := by
  have forwardU := (forwardReachableWith_direct x
    (fun _ => Store.ForwardReachableWith.anchor anchorStore) n u lu callerKnown).1
  have forwardW := (forwardReachableWith_direct x
    (fun _ => Store.ForwardReachableWith.anchor anchorStore) k w lw receiverKnown).1
  rcases parent_read_or_collision forwardU.reachable forwardW.reachable
      (Store.block_ok_iff.mp parentOk) parentSafe with parentFound | collision
  swap
  · obtain ⟨leftBlock, rightBlock, found, _, _, _⟩ := collision
    exact .inr ⟨u, w, n, k, lu, lw, tu, tw, callerKnown, callerClock, callerTime, receiverKnown,
      receiverClock, inTime, parentRoot, (parentRoot, leftBlock, rightBlock), found⟩
  left
  have afterOk := addChecked_one_of_subChecked lastOk
  -- Only the range arithmetic is reused; the balance state and committee read are the receiver's.
  obtain ⟨covered, coverage⟩ := coverage_exists_of_maximum nonempty read afterOk
  have stakeBound := ceiling w k lw tw receiverKnown receiverClock inTime _ state cached
  obtain ⟨heldWithin, within⟩ :=
    honestRegistries_of_gated_direct registries w k lw tw receiverKnown receiverClock inTime
  obtain ⟨total, totalOk⟩ := getTotalActiveBalance_exists
    (within state cached) (by change _ ≤ _ at stakeBound; omega)
  exact maximum_exists_of_total coverage windowOk totalOk
    (registry_of_head_window_direct x anchorStore sound anchorSlot boundary
      (UInt64.lt_iff_toNat_lt.mpr positive) receiverKnown heldWithin finalizedRead parentFound
      (absent w k lw tw receiverKnown receiverClock inTime) firstOk headOk cached windowOk)

/-! ## Latest votes of honest validators -/

/-- Equal-rank honest latest votes agree, even across different stores.

From Gloas the rank is the slot.

The voter is not corrupted at the step of either store, where each vote is on the wire.

The run forges no vote of an honest validator, and no crash cuts a reaction. -/
theorem latest_eq_of_rank_eq_direct
    (x : Framework.RealStsMulticastMultisetLog.Exec
      (honestNode config checks sources anchorState anchorBlock assignment genesisTimeMs anchor))
    (unforgeable : UnforgeableOnRun x)
    (noCut : Framework.RealStsMulticastMultisetLog.NoCrashDuring x.toObservedRun)
    (slots : 0 < config.SLOT_DURATION_MS)
    (anchorStore : getForkchoiceStore config anchorState anchorBlock = .ok anchor)
    {u w v : ValidatorIndex} {n k : ℕ} {lu lw : Framework.RealStsMulticastMultisetLog.Local _ _ _}
    (callerKnown : (x.cfg n).nodes u = some lu) (receiverKnown : (x.cfg k).nodes w = some lw)
    (honest : v ∉ (x.cfg n).adv) (honestSecond : v ∉ (x.cfg k).adv)
    {first second : LatestMessage fork}
    (firstOk : lu.st.state.latestMessages[v]? = some first)
    (secondOk : lw.st.state.latestMessages[v]? = some second)
    (rank : first.rank = second.rank) : first = second := by
  obtain ⟨a, firstMessage, seenFirst, rfl, signedFirst, firstOrigin⟩ :=
    exists_signed_origin_of_latestMessages_direct x anchorStore callerKnown firstOk
  obtain ⟨b, secondMessage, seenSecond, rfl, signedSecond, secondOrigin⟩ :=
    exists_signed_origin_of_latestMessages_direct x anchorStore receiverKnown secondOk
  have epoch : a.data.target.epoch = b.data.target.epoch := by
    by_cases gloas : .glamsterdam ≤ fork
    · -- Equal slots put both targets in the epoch of that slot.
      have slotEq : a.data.slot = b.data.slot := by
        simpa [LatestMessage.rank, LatestMessage.ofAttestation, gloas] using rank
      rw [firstOrigin.targetEpoch, secondOrigin.targetEpoch, slotEq]
    · simpa [LatestMessage.rank, LatestMessage.ofAttestation, gloas] using rank
  have same := data_eq_of_signed_of_target_epoch_direct x unforgeable noCut slots
    (view_subset_sentOf x callerKnown seenFirst) (view_subset_sentOf x receiverKnown seenSecond)
    signedFirst signedSecond honest honestSecond epoch
  simp only [LatestMessage.ofAttestation, same]

/-! ## The exits that a near receiver's window can see -/

/-- The near exit bound of a call, from the call's source on the parent's chain.

Each full epoch of a near receiver's window omits at most the near exit reserve of source stake.

The receivers are read from the reading of the caller's own clock at the call to the horizon.

The alternative is a block collision between two honest stores by the horizon. -/
theorem receiverWindowExitsNear_of_sourceOnParentChain_direct
    (x : Framework.RealStsMulticastMultisetLog.Exec
      (honestNode config checks sources anchorState anchorBlock assignment genesisTimeMs anchor))
    (anchored : getForkchoiceStore config anchorState anchorBlock = .ok anchor)
    (anchorSlot : anchorBlock.slot = anchorState.slot)
    -- The bound needs a seed lookahead of at least three.
    (positive : 0 < preset.SLOTS_PER_EPOCH.toNat) (fixedWindow : preset.SeedLookaheadAtLeastThree)
    {ΔW since time : ℕ} {u : ValidatorIndex} {n : ℕ}
    {lu : Framework.RealStsMulticastMultisetLog.Local _ _ _}
    (callerKnown : (x.cfg n).nodes u = some lu) {tu : ℕ}
    (callerClock : (x.cfg n).clock u = some tu) (callerTime : tu ≤ time)
    {checkpoint : Checkpoint}
    {source : BeaconState preset fork} {block parent : BeaconBlock preset fork} {first : Slot}
    (sourceOk : lu.st.state.checkpointState checkpoint = .ok source)
    -- The source state's registry is within the limit.
    --
    -- From Gloas the type of the registry does not give it.
    (within : source.RegistryWithinLimit)
    (parentOk : lu.st.state.block block.parentRoot = .ok parent)
    (firstOk : addChecked parent.slot 1 = .ok first)
    -- The bound needs a checkpoint at most two epochs before the parent.
    (onChain : SourceOnParentChain lu.st.state checkpoint block.parentRoot parent)
    (parentCovers : HonestHeadsCover x 0 ΔW block.parentRoot since tu (time + 1)) :
    ReceiverWindowExitsNearWith x ΔW (computeEpochAtSlot preset parent.slot) source first
        since tu time (exitReserveNear source) ∨
      HonestCollision x time := by
  -- The honest stores by the horizon agree on their blocks, or two of them collide.
  rcases blocksAgree_or_collision_direct x time with agree | collision
  swap
  · exact .inr collision
  left
  intro w k lw tw head current finish receiverEpoch receiverKnown receiverClock lowK highK
    restarts upToDate headOk currentOk finishOk epochOk nearParent
  have same : ∀ (r : Root) left right, lu.st.state.blocks[r]? = some left →
      lw.st.state.blocks[r]? = some right → left = right :=
    agree u w n k lu lw tu tw callerKnown callerClock callerTime receiverKnown receiverClock highK
  have parentLow := onChain.1
  have parentHigh := onChain.2.1
  have parentEpochNat : (computeEpochAtSlot preset parent.slot).toNat =
      parent.slot.toNat / preset.SLOTS_PER_EPOCH.toNat := by
    simp only [computeEpochAtSlot, UInt64.toNat_div]
  -- The receiver's head descends from the parent.
  have descends : lw.st.state.isAncestor head ⟨block.parentRoot, .pending⟩ = .ok true :=
    parentCovers _ lowK (by omega) w k lw tw head receiverKnown receiverClock rfl restarts upToDate
      headOk
  obtain ⟨headState, headStateFound, run, sourceEpoch⟩ :=
    headRun_of_sourceOnParentChain_direct x anchored anchorSlot positive callerKnown receiverKnown
      same sourceOk parentOk onChain descends
  refine windowExitBoundWith_of_activeKept _ source head.root first finish within
    positive fixedWindow (Store.blockState_ok_iff.mpr headStateFound) run.active ?_
  -- A full epoch of the window is after the parent's epoch and before the receiver's.
  intro epoch epochStart next epochEnd startOk nextOk endOk firstLe lastLe
  have startNat := (computeStartSlotAtEpoch_ok_iff.mp startOk).2
  have nextNat := (addChecked_ok_iff.mp nextOk).2
  have endNat := subChecked_ok_iff.mp endOk
  have firstNat := (addChecked_ok_iff.mp firstOk).2
  have finishNat := subChecked_ok_iff.mp finishOk
  simp only [UInt64.toNat_one] at endNat firstNat finishNat
  have firstLe' := UInt64.le_iff_toNat_le.mp firstLe
  have lastLe' := UInt64.le_iff_toNat_le.mp lastLe
  have receiverNat : receiverEpoch.toNat = current.toNat / preset.SLOTS_PER_EPOCH.toNat := by
    rw [Store.getCurrentStoreEpoch_eq currentOk epochOk]
    simp only [computeEpochAtSlot, UInt64.toNat_div]
  -- The epoch starts after the parent's slot, so it is after the parent's epoch.
  have afterParent : (computeEpochAtSlot preset parent.slot).toNat < epoch.toNat := by
    rw [parentEpochNat]
    apply (Nat.div_lt_iff_lt_mul positive).mpr
    omega
  -- The epoch ends before the receiver's slot, so it is before the receiver's epoch.
  have beforeReceiver : epoch.toNat + 1 ≤ receiverEpoch.toNat := by
    rw [receiverNat]
    apply (Nat.le_div_iff_mul_le positive).mpr
    rw [Nat.succ_mul]
    omega
  rw [sourceEpoch, UInt64.le_iff_toNat_le]
  omega

end EthLib.Consensus.Models.Network.Direct
