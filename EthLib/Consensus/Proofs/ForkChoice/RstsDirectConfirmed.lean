module

public import EthLib.Consensus.Proofs.ForkChoice.RstsDirectCalls
public import EthLib.Consensus.Proofs.ForkChoice.RstsDirectHistorical
public import EthLib.Consensus.Proofs.ForkChoice.RstsDirectSigned
public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.ConfirmedCalls
public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.ConfirmedWalk
import all EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.ConfirmedCalls

/-!
# Proofs: the calls of one validator and the coverage of a walk, directly on rsts runs

A run of calls is one validator running the fast confirmation rule at the steps of a list.

The validator is up at every step of the list.

A store's time is the reading of its validator's own clock at the step where it is read.

Each theorem holds on every run, with crashes, crashes during a reaction, restarts and corruptions.
-/

@[expose] public section

namespace EthLib.Consensus.Models.Network.Direct

open Base Uint64 Models Serialization.Ssz ConfirmedCalls

variable {preset : Preset} {fork : Fork}

variable {config : Config} {checks : SignatureChecks} {sources : BlockSources preset fork}
  {anchorState : BeaconState preset fork} {anchorBlock : BeaconBlock preset fork}
  {assignment : Assignment preset} {genesisTimeMs : UInt64} {anchor : Store preset fork}

/-! ## The calls of one validator -/

/-- A call after the first one has the call before it, whose result the call reads. -/
theorem callAt_previous_direct
    {x : Framework.RealStsMulticastMultisetLog.Exec
      (honestNode config checks sources anchorState anchorBlock assignment genesisTimeMs anchor)}
    {u : ValidatorIndex} {optimistic : ℕ → OptimisticStore preset fork} {events : List ℕ}
    {first : FastConfirmationStore} {j n : ℕ} {fcr after : FastConfirmationStore}
    (calls : CallAt x u optimistic events first (j + 1) n fcr after) :
    ∃ m fcr', CallAt x u optimistic events first j m fcr' fcr := by
  obtain ⟨up, found, run, called⟩ := calls
  have lt : j < events.length := by
    obtain ⟨bound, _⟩ := List.getElem?_eq_some_iff.mp found
    omega
  refine ⟨events[j], ?_⟩
  rw [List.take_add_one, List.getElem?_eq_getElem lt, Option.toList_some, List.map_append,
    List.foldlM_append] at run
  obtain ⟨fcr', before, step⟩ := bind_ok_iff.mp run
  simp only [List.map_cons, List.map_nil, List.foldlM_cons, List.foldlM_nil, bind_ok_iff] at step
  obtain ⟨last, lastOk, eq⟩ := step
  simp only [pure, Except.pure, Except.ok.injEq] at eq
  subst eq
  exact ⟨fcr', up, List.getElem?_eq_getElem lt, before, lastOk⟩

/-- The first call reads the base's fast confirmation store.

Its observed checkpoint is the base's finalized one. -/
theorem call_zero_direct (long : 1 < preset.SLOTS_PER_EPOCH)
    {x : Framework.RealStsMulticastMultisetLog.Exec
      (honestNode config checks sources anchorState anchorBlock assignment genesisTimeMs anchor)}
    {u : ValidatorIndex} {optimistic : ℕ → OptimisticStore preset fork} {events : List ℕ}
    {base : Store preset fork} {n : ℕ} {fcr after : FastConfirmationStore}
    (calls : CallAt x u optimistic events (getFastConfirmationStore base) 0 n fcr after) :
    fcr = getFastConfirmationStore base ∧
      after.currentEpochObservedJustifiedCheckpoint = base.finalizedCheckpoint := by
  obtain ⟨-, -, run, called⟩ := calls
  simp only [List.take_zero, List.map_nil, List.foldlM_nil, pure, Except.pure,
    Except.ok.injEq] at run
  subst run
  refine ⟨rfl, ?_⟩
  obtain ⟨slot, slotOk, -, keepPrev, atStart, notStart⟩ :=
    Store.onFastConfirmation_checkpoints called
  by_cases zero : slot.toNat % preset.SLOTS_PER_EPOCH.toNat = 0
  · have st : isStartSlotAtEpoch preset slot = .ok true := by
      rw [isStartSlotAtEpoch_eq]
      simp [zero]
    obtain ⟨next, nextOk⟩ := next_exists called slotOk
    rw [(atStart st).1, keepPrev next nextOk (isStartSlotAtEpoch_next_eq_false long nextOk st)]
    rfl
  · have st : isStartSlotAtEpoch preset slot = .ok false := by
      rw [isStartSlotAtEpoch_eq]
      simp [zero]
    rw [(notStart st).1]
    rfl

/-- Every step of a run of calls is no later than the slot after the last step.

Each step is read at the caller's own clock there, which reads the start of the step's slot. -/
private theorem time_le_following_direct
    {x : Framework.RealStsMulticastMultisetLog.Exec
      (honestNode config checks sources anchorState anchorBlock assignment genesisTimeMs anchor)}
    {u : ValidatorIndex} {events : List ℕ} {firstSlot : Slot}
    (atSlots : ∀ i n l, events[i]? = some n → (x.cfg n).nodes u = some l → ∃ slot begin,
      l.st.state.getCurrentSlot config = .ok slot ∧
      slot.toNat = firstSlot.toNat + i ∧
      computeTimeAtSlotMs config genesisTimeMs slot = .ok begin ∧
      (x.cfg n).clock u = some begin.toNat)
    {n : ℕ} {ln : Framework.RealStsMulticastMultisetLog.Local _ _ _} {slot next : Slot}
    {following : UInt64}
    (lastEvent : events.getLast? = some n) (lastKnown : (x.cfg n).nodes u = some ln)
    (slotOk : ln.st.state.getCurrentSlot config = .ok slot)
    (nextOk : addChecked slot 1 = .ok next)
    (followingOk : computeTimeAtSlotMs config genesisTimeMs next = .ok following)
    {i m : ℕ} {lm : Framework.RealStsMulticastMultisetLog.Local _ _ _} {tm : ℕ}
    (event : events[i]? = some m) (known : (x.cfg m).nodes u = some lm)
    (clock : (x.cfg m).clock u = some tm) :
    tm ≤ following.toNat := by
  have lastAt : events[events.length - 1]? = some n := by
    rw [← List.getLast?_eq_getElem?]; exact lastEvent
  obtain ⟨slotL, -, slotOkL, slotEqL, -, -⟩ := atSlots _ _ _ lastAt lastKnown
  rw [slotOk] at slotOkL
  cases slotOkL
  obtain ⟨slotI, beginI, -, slotEqI, beginOkI, timeEqI⟩ := atSlots _ _ _ event known
  have iLt : i < events.length := (List.getElem?_eq_some_iff.mp event).1
  have nextEq := (addChecked_ok_iff.mp nextOk).2
  have le : slotI ≤ next := UInt64.le_iff_toNat_le.mpr (by simp at nextEq; omega)
  obtain ⟨start, startOk, -, startLe⟩ := exists_timeAtSlotMs_of_le le followingOk
  rw [beginOkI] at startOk
  cases startOk
  rw [clock, Option.some.injEq] at timeEqI
  rw [timeEqI]
  exact UInt64.le_iff_toNat_le.mp startLe

/-! ## The honest supporters of a confirmed block -/

open Classical in
/-- Lemmas 4 and 3 of the paper for a block that the store of an honest validator confirms.

The store is read at a tick of its validator, and honest stake is up and honest through a window.

The anchor store lists no equivocator, no crash cuts a reaction, and slots last a positive time.

One clock is shared by all, and signatures of honest validators are not forged on the run. -/
theorem lt_two_mul_honest_supportersOf_of_isOneConfirmed_direct
    (x : Framework.RealStsMulticastMultisetLog.Exec
      (honestNode config checks sources anchorState anchorBlock assignment genesisTimeMs anchor))
    (unforgeable : UnforgeableOnRun x)
    (noCut : Framework.RealStsMulticastMultisetLog.NoCrashDuring x.toObservedRun)
    (hclock : Framework.RealStsMulticastMultisetLog.ClockAtTime x.toObservedRun)
    (hacts : Framework.RealStsMulticastMultisetLog.ActsWithinSkew 0 x.toObservedRun)
    (slots : 0 < config.SLOT_DURATION_MS) (start : ∀ v, v ∉ anchor.equivocatingIndices) (n : ℕ)
    {u : ValidatorIndex} (callTick : x.lbl n = .tick u)
    {l : Framework.RealStsMulticastMultisetLog.Local _ _ _}
    (receiver : (x.cfg n).nodes u = some l) {tu : ℕ} (callerClock : (x.cfg n).clock u = some tu)
    {first last : ℕ} (ordered : first ≤ last) (callerWithin : tu ≤ last)
    {optimistic : ℕ → OptimisticStore preset fork}
    {head root : Root} {balanceSource : BeaconState preset fork}
    {currentSlot firstSlot lastSlot startSlot : Slot} {block parentBlock : BeaconBlock preset fork}
    {participants : Std.TreeSet ValidatorIndex}
    {proposerScore maximumSupport discount adversary : Gwei}
    (within : balanceSource.RegistryWithinLimit)
    (slotOk : l.st.state.getCurrentSlot config = .ok currentSlot)
    (blockOk : l.st.state.block root = .ok block)
    (parentOk : l.st.state.block block.parentRoot = .ok parentBlock)
    (boostOk : computeProposerScore config balanceSource = .ok proposerScore)
    (firstOk : addChecked parentBlock.slot 1 = .ok firstSlot)
    (lastOk : subChecked currentSlot 1 = .ok lastSlot)
    (maximumOk : l.st.state.computeCommitteeWeightBetweenSlots head balanceSource
      firstSlot lastSlot = .ok maximumSupport)
    (discountOk : l.st.state.computeEmptySlotSupportDiscount config head balanceSource
      root = .ok discount)
    (adversaryOk : l.st.state.getAdversarialWeight config head balanceSource root =
      .ok adversary)
    (rangeOk : l.st.state.computeAdversarialWeight config head balanceSource startSlot
      lastSlot = .ok adversary)
    (participantsOk : l.st.state.getCommitteesBetweenSlots head startSlot lastSlot =
      .ok participants)
    (confirmed : l.st.state.isOneConfirmed config (optimistic n) head balanceSource
      (l.st.state.tallyVotes balanceSource) root = .ok true)
    (supportersIn : ∀ v ∈ l.st.state.supportersOf balanceSource ⟨root, .pending⟩,
      v ∈ participants)
    (aligned : EffectiveBalancesAligned balanceSource)
    (increment : preset.EFFECTIVE_BALANCE_INCREMENT.toNat % 100 = 0)
    (byzantine : ByzantineStakeAtMost (fun v => balanceAt balanceSource v.toNat)
      (Store.activeMembers balanceSource participants) (UpHonest x first last)
      config.CONFIRMATION_BYZANTINE_THRESHOLD.toNat 100) :
    maximumSupport.toNat + proposerScore.toNat <
      discount.toNat + 2 * stake (fun v => balanceAt balanceSource v.toNat)
        {v ∈ l.st.state.supportersOf balanceSource ⟨root, .pending⟩ |
          v ∈ UpHonest x first last} := by
  -- The call is a tick of the caller, taken at the real time of its reading, within the window.
  --
  -- The window reaches the step: the clock reads at most its end.
  have callTime : x.stamp n ≤ last :=
    (tick_at_real_time x hclock hacts callerClock callTick).2.trans (by exact_mod_cast callerWithin)
  exact Store.lt_two_mul_honest_supportersOf_of_isOneConfirmed (J := UpHonest x first last)
    within slotOk blockOk parentOk boostOk firstOk lastOk maximumOk discountOk adversaryOk rangeOk
    participantsOk confirmed supportersIn aligned increment
    -- The store-level form of Lemmas 4 and 3 assumes that no known equivocator is honest.
    --
    -- On a run, each equivocator that the store lists is corrupted at its step.
    --
    -- So it is outside the window's honest set.
    (fun v listed honest =>
      UpHonest.not_adv honest ordered callTime
        (equivocatingIndices_honest_direct x unforgeable noCut slots start n receiver v listed))
    byzantine

/-! ## The coverage of the anchor and of a walk -/

/-- Every up-to-date honest head by the limit descends from the anchor's finalized root.

A head is read at a step where its validator's own clock reads at most the limit. -/
private theorem anchor_cover_direct
    {x : Framework.RealStsMulticastMultisetLog.Exec
      (honestNode config checks sources anchorState anchorBlock assignment genesisTimeMs anchor)}
    {ΔW since limit : ℕ}
    (anchored : getForkchoiceStore config anchorState anchorBlock = .ok anchor)
    (anchorSlot : anchorBlock.slot = anchorState.slot)
    (anchorBoundary : isStartSlotAtEpoch preset anchorBlock.slot = .ok true)
    (absent : AnchorParentAbsent x limit) :
    HonestHeadsCover x 0 ΔW anchor.finalizedCheckpoint.root since 0 (limit + 1) := by
  intro time _ lt a i l t hd known clock atTime _ _ headOk
  have bound : t ≤ limit := by omega
  have reached := (reachable_direct x (fun _ => Store.Reachable.anchor anchored) i a l known).1
  have toJustified := Store.isAncestor_getHead headOk
  obtain ⟨justifiedBlock, justifiedFound⟩ := Store.held_of_isAncestor toJustified
  obtain ⟨headBlock, headFound, -⟩ := Store.slot_le_of_isAncestor justifiedFound toJustified
  obtain ⟨anchorRoot, hashed, -, -, -, final, -⟩ := getForkchoiceStore_anchor anchored
  have read := reached.getCheckpointBlock_anchor anchorSlot anchorBoundary
    (absent a i l t known clock bound) headFound hashed
  obtain ⟨-, -, -, -, -, descends⟩ := Store.isAncestor_of_getCheckpointBlock read
  rw [Store.isAncestor_getHead_root headOk, final]
  exact descends

/-- Coverage of a walk, from the coverage of its start and a step for each member.

A head is read at a step where its validator's own clock reads a time in the interval. -/
theorem walk_covers_direct
    {x : Framework.RealStsMulticastMultisetLog.Exec
      (honestNode config checks sources anchorState anchorBlock assignment genesisTimeMs anchor)}
    {GST ΔW since first last : ℕ} {P : Prop} {start : Root} (members : List Root)
    (parentOf : Root → Root)
    -- The walk starts after a start block and lists its roots oldest first.
    --
    -- Each member's parent is the member before it.
    --
    -- The first member's parent is the start.
    (parents : ∀ i (h : i < members.length), parentOf members[i] =
      if _ : i = 0 then start else members[i - 1]'(by omega))
    (startCovers : HonestHeadsCover x GST ΔW start since first (last + 1))
    -- The step covers a member up to one more time, from its parent's coverage up to that time.
    --
    -- It may also read the coverage of every member before that time.
    --
    -- The step may fail with an alternative `P` instead.
    --
    -- The result then holds `P`.
    (step : ∀ T, T ≤ last → (∀ m ∈ members, HonestHeadsCover x GST ΔW m since first T) →
      ∀ m ∈ members, HonestHeadsCover x GST ΔW (parentOf m) since first (T + 1) →
        HonestHeadsCover x GST ΔW m since first (T + 1) ∨ P) :
    (∀ m ∈ members, HonestHeadsCover x GST ΔW m since first (last + 1)) ∨ P := by
  by_cases alternative : P
  · exact Or.inr alternative
  refine Or.inl ?_
  -- Every member is covered up to each time up to `last + 1`, by induction on the time.
  have upTo : ∀ T, T ≤ last + 1 → ∀ m ∈ members, HonestHeadsCover x GST ΔW m since first T := by
    intro T
    induction T with
    | zero =>
      -- No time lies before 0.
      intro _ m _ earlier _ below
      exact absurd below (Nat.not_lt_zero _)
    | succ T ih =>
      intro within
      have before := ih (Nat.le_of_succ_le within)
      -- At this time, each member is covered, by induction on its position.
      have atIndex : ∀ i (h : i < members.length),
          HonestHeadsCover x GST ΔW members[i] since first (T + 1) := by
        intro i
        induction i using Nat.strong_induction_on with
        | _ i ihIndex =>
        intro h
        have parentCovers :
            HonestHeadsCover x GST ΔW (parentOf members[i]) since first (T + 1) := by
          rw [parents i h]
          split
          · exact honestHeadsCover_mono_direct startCovers le_rfl within
          · exact ihIndex (i - 1) (by omega) (by omega)
        exact (step T (by omega) before members[i] (List.getElem_mem h) parentCovers).resolve_right
          alternative
      intro m mem
      obtain ⟨i, h, rfl⟩ := List.getElem_of_mem mem
      exact atIndex i h
  exact upTo (last + 1) le_rfl

end EthLib.Consensus.Models.Network.Direct
