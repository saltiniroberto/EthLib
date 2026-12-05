module

public import EthLib.Consensus.Proofs.ForkChoice.RstsDirectTime
public import EthLib.Consensus.Proofs.ForkChoice.RstsDirectViews
public import EthLib.Consensus.Proofs.ForkChoice.VoteDelivery
public import EthLib.Consensus.Proofs.ForkChoice.HonestProposalHead
import EthLib.Consensus.Proofs.Time
import all EthLib.Consensus.Proofs.ForkChoice.VoteDelivery

/-!
# Proofs: the clocks, votes and proposals of honest validators, directly on rsts runs

The time at which a validator acts, or is read up to date, is the reading of its own clock there.

A vote and a proposal are a tick of their validator that puts them on the wire.

Each theorem holds on every run, with crashes, crashes during a reaction, restarts and corruptions.

No theorem takes a condition on runs, and any clocks are allowed.

Where two validators' clocks are compared, the order is a hypothesis.
-/

@[expose] public section

namespace EthLib.Consensus.Models.Network.Direct

open Base Uint64 Models Serialization.Ssz

variable {preset : Preset} {fork : Fork}

/-! ## The store's time against its validator's clock -/

section ForkChoice

variable {ν κ : Type} [DecidableEq ν] {config : Config} {checks : SignatureChecks}
  {sources : BlockSources preset fork} {signed : Message preset fork → Set (ν × κ)}
  {sends : ν → ℕ → Set (Message preset fork) → Store preset fork → Message preset fork → Prop}
  {initial : ν → Store preset fork}

/-- A known store keeps the genesis time of its validator's start store.

Its time is at least the start store's, and at most the greater of that and its own clock. -/
theorem clock_bounds_direct
    (x : Framework.RealStsMulticastMultisetLog.Exec
      ((forkChoice config checks sources signed sends).toRsts initial))
    (v : ν) (i : ℕ) {l : Framework.RealStsMulticastMultisetLog.Local _ _ _}
    (isKnown : (x.cfg i).nodes v = some l) :
    ∃ t, (x.cfg i).clock v = some t ∧
      l.st.state.genesisTimeMs = (initial v).genesisTimeMs ∧
      (initial v).timeMs ≤ l.st.state.timeMs ∧
      l.st.state.timeMs.toNat ≤ max (initial v).timeMs.toNat t := by
  have bounds {time : ℕ} {view} {s t : Store preset fork}
      (h : Handles config checks sources time view s t) :
      t.genesisTimeMs = s.genesisTimeMs ∧ s.timeMs ≤ t.timeMs ∧
        t.timeMs.toNat ≤ max s.timeMs.toNat time := by
    have same (h : Store.SameClock s t) :
        t.genesisTimeMs = s.genesisTimeMs ∧ s.timeMs ≤ t.timeMs ∧
          t.timeMs.toNat ≤ max s.timeMs.toNat time := by
      rw [h.1, h.2]
      exact ⟨rfl, UInt64.le_refl _, Nat.le_max_left _ _⟩
    cases h with
    | tick le fits tick =>
      have g : t.genesisTimeMs = s.genesisTimeMs := by
        unfold Store.onTick at tick
        simp only [bind_ok_iff] at tick
        obtain ⟨_, _, _, catchup, perSlot⟩ := tick
        exact (Store.onTickPerSlot_frame perSlot).2.1.trans (Store.catchUp_frame catchup).1
      have tm : t.timeMs.toNat = time := by
        rw [(Store.onTick_frame tick).1]
        exact UInt64.toNat_ofNat_of_lt' fits
      exact ⟨g, UInt64.le_iff_toNat_le.mpr (tm ▸ le), by rw [tm]; omega⟩
    | block _ h => exact same (Store.onBlock_sameClock h)
    | blockAttestation _ _ _ _ h => exact same (Store.onAttestation_sameClock h)
    | blockAttesterSlashing _ _ _ _ h => exact same (Store.onAttesterSlashing_sameClock h)
    | attestation _ h => exact same (Store.onAttestation_sameClock h)
    | attesterSlashing _ h => exact same (Store.onAttesterSlashing_sameClock h)
    | payloadAttestation _ h => exact same (Store.onPayloadAttestationMessage_sameClock h)
    | envelope _ h => exact same (Store.onExecutionPayloadEnvelope_sameClock h)
    | inclusionList _ h => exact same (Store.onInclusionList_sameClock h)
  -- The validator came online from its start store at a step `m`, and is known from then on.
  obtain ⟨m, hm, l₀, at₀, start₀⟩ := exists_start_of_nodes x i v l isKnown
  have claim : ∀ j, m ≤ j → j ≤ i → ∀ lj, (x.cfg j).nodes v = some lj →
      ∃ t, (x.cfg j).clock v = some t ∧
        lj.st.state.genesisTimeMs = (initial v).genesisTimeMs ∧
        (initial v).timeMs ≤ lj.st.state.timeMs ∧
        lj.st.state.timeMs.toNat ≤ max (initial v).timeMs.toNat t := by
    intro j hmj
    induction j, hmj using Nat.le_induction with
    | base =>
      intro _ lj hlj
      rw [at₀] at hlj
      cases hlj
      obtain ⟨t, ht⟩ := clock_of_known x (i := m) (q := v) (by simp [at₀])
      refine ⟨t, ht, ?_, ?_, ?_⟩
      · rw [start₀]
      · rw [start₀]
        exact UInt64.le_refl _
      · rw [start₀]
        exact Nat.le_max_left _ _
    | succ j hmj ih =>
      intro hji lj hlj
      obtain ⟨lk, hlk⟩ := Option.ne_none_iff_exists'.mp
        (nodes_ne_none_between x (q := v) hmj (Nat.le_of_succ_le hji) (by simp [at₀])
          (by simp [isKnown]))
      obtain ⟨t, ht, g, lo, hi⟩ := ih (Nat.le_of_succ_le hji) lk hlk
      obtain ⟨t', ht'⟩ := clock_of_known x (i := j + 1) (q := v) (by simp [hlj])
      -- The validator's own clock only grows.
      have tle : t ≤ t' := own_clock_mono x ht ht' (Nat.le_succ j)
      refine ⟨t', ht', ?_⟩
      rcases state_eq_or_moves_at_clock x hlk hlj with same | ⟨r, hr, moved⟩
      · rw [same]
        exact ⟨g, lo, by omega⟩
      · rw [ht] at hr
        cases hr
        have b := bounds moved
        exact ⟨b.1.trans g, UInt64.le_trans lo b.2.1, by omega⟩
  exact claim i hm le_rfl l isKnown

end ForkChoice

/-! ## Honest validators that run the fork choice and vote, from the anchor store -/

section Honest

variable {config : Config} {checks : SignatureChecks} {sources : BlockSources preset fork}
  {anchorState : BeaconState preset fork} {anchorBlock : BeaconBlock preset fork}
  {assignment : Assignment preset} {genesisTimeMs : UInt64} {anchor : Store preset fork}

/-- A store whose clock reads a slot start computes that slot as its current slot.

It must be up to date at its own clock's reading, and run on the genesis time of the slot's start.

A slot must have a duration. -/
theorem getCurrentSlot_of_slot_start_direct
    (x : Framework.RealStsMulticastMultisetLog.Exec
      (honestNode config checks sources anchorState anchorBlock assignment genesisTimeMs anchor))
    (slots : 0 < config.SLOT_DURATION_MS)
    {w : ValidatorIndex} {j : ℕ} {l : Framework.RealStsMulticastMultisetLog.Local _ _ _}
    (_isKnown : (x.cfg j).nodes w = some l) {t : ℕ} (_clock : (x.cfg j).clock w = some t)
    {slot : Slot} {begin : UInt64}
    (genesis : l.st.state.genesisTimeMs = genesisTimeMs)
    (beginOk : computeTimeAtSlotMs config genesisTimeMs slot = .ok begin)
    (atTime : t = begin.toNat)
    (upToDate : UpToDate config checks sources t l.st.view l.st.state) :
    l.st.state.getCurrentSlot config = .ok slot := by
  unfold Store.getCurrentSlot
  rw [genesis]
  have clock : l.st.state.timeMs = begin := UInt64.toNat_inj.mp (upToDate.1.trans atTime)
  rw [clock]
  exact mapError_ok_iff.mpr (computeSlotAtTimeMs_computeTimeAtSlotMs slots beginOk)

/-- Two honest stores, the later one up to date, have ordered current slots.

The earlier store's clock reads at most the later store's clock, each at its own step. -/
theorem currentSlot_le_of_time_le_direct
    (x : Framework.RealStsMulticastMultisetLog.Exec
      (honestNode config checks sources anchorState anchorBlock assignment genesisTimeMs anchor))
    {u w : ValidatorIndex} {n k : ℕ} {lu lw : Framework.RealStsMulticastMultisetLog.Local _ _ _}
    (callerKnown : (x.cfg n).nodes u = some lu) (receiverKnown : (x.cfg k).nodes w = some lw)
    {tu tw : ℕ} (callerClock : (x.cfg n).clock u = some tu)
    (receiverClock : (x.cfg k).clock w = some tw) (later : tu ≤ tw)
    (updated : UpToDate config checks sources tw lw.st.view lw.st.state)
    {slot current : Slot}
    (callerSlot : lu.st.state.getCurrentSlot config = .ok slot)
    (receiverSlot : lw.st.state.getCurrentSlot config = .ok current) :
    slot ≤ current := by
  obtain ⟨tu', hu, cg, -, chi⟩ := clock_bounds_direct x u n callerKnown
  obtain ⟨tw', hw, rg, rlo, -⟩ := clock_bounds_direct x w k receiverKnown
  rw [callerClock] at hu
  cases hu
  rw [receiverClock] at hw
  cases hw
  have clockLe : lu.st.state.timeMs ≤ lw.st.state.timeMs := by
    have initial := UInt64.le_iff_toNat_le.mp rlo
    have now := updated.1
    exact UInt64.le_iff_toNat_le.mpr (by omega)
  have callerRead := mapError_ok_iff.mp callerSlot
  have receiverRead := mapError_ok_iff.mp receiverSlot
  change computeSlotAtTimeMs config _ _ = .ok slot at callerRead
  change computeSlotAtTimeMs config _ _ = .ok current at receiverRead
  rw [cg] at callerRead
  rw [rg] at receiverRead
  exact computeSlotAtTimeMs_mono clockLe callerRead receiverRead

/-- Two honest stores, the later one up to date, have ordered predecessor slots.

The earlier store's clock reads at most the later store's clock, each at its own step. -/
theorem previousSlot_le_of_time_le_direct
    (x : Framework.RealStsMulticastMultisetLog.Exec
      (honestNode config checks sources anchorState anchorBlock assignment genesisTimeMs anchor))
    {u w : ValidatorIndex} {n k : ℕ} {lu lw : Framework.RealStsMulticastMultisetLog.Local _ _ _}
    (callerKnown : (x.cfg n).nodes u = some lu) (receiverKnown : (x.cfg k).nodes w = some lw)
    {tu tw : ℕ} (callerClock : (x.cfg n).clock u = some tu)
    (receiverClock : (x.cfg k).clock w = some tw) (later : tu ≤ tw)
    (updated : UpToDate config checks sources tw lw.st.view lw.st.state)
    {slot current oldLast last : Slot}
    (callerSlot : lu.st.state.getCurrentSlot config = .ok slot)
    (receiverSlot : lw.st.state.getCurrentSlot config = .ok current)
    (callerLast : subChecked slot 1 = .ok oldLast)
    (receiverLast : subChecked current 1 = .ok last) : oldLast ≤ last := by
  have slots := currentSlot_le_of_time_le_direct x callerKnown receiverKnown callerClock
    receiverClock later updated callerSlot receiverSlot
  have := (subChecked_ok_iff.mp callerLast).2
  have := (subChecked_ok_iff.mp receiverLast).2
  have := UInt64.le_iff_toNat_le.mp slots
  exact UInt64.le_iff_toNat_le.mpr (by omega)

/-- Every known honest store runs on the genesis time that one known honest store runs on.

All honest stores start from the same anchor, and no move changes the genesis time. -/
theorem genesisTimeMs_eq_of_honest_direct
    (x : Framework.RealStsMulticastMultisetLog.Exec
      (honestNode config checks sources anchorState anchorBlock assignment genesisTimeMs anchor))
    {v : ValidatorIndex} {i : ℕ} {l : Framework.RealStsMulticastMultisetLog.Local _ _ _}
    (isKnown : (x.cfg i).nodes v = some l)
    (genesis : l.st.state.genesisTimeMs = genesisTimeMs) (w : ValidatorIndex) :
    ∀ j lw, (x.cfg j).nodes w = some lw → lw.st.state.genesisTimeMs = genesisTimeMs := by
  intro j lw receiverKnown
  obtain ⟨-, -, left, -⟩ := clock_bounds_direct x v i isKnown
  obtain ⟨-, -, right, -⟩ := clock_bounds_direct x w j receiverKnown
  exact right.trans (left.symm.trans genesis)

/-! ### Collisions of honest stores -/

/-- Honest stores up to a time agree on every block they both hold, or two of them collide.

A store is up to the time at a step where its validator's own clock reads at most the time. -/
theorem blocksAgree_or_collision_direct
    (x : Framework.RealStsMulticastMultisetLog.Exec
      (honestNode config checks sources anchorState anchorBlock assignment genesisTimeMs anchor))
    (time : ℕ) :
    (∀ a b i j la lb ta tb, (x.cfg i).nodes a = some la → (x.cfg i).clock a = some ta →
      ta ≤ time → (x.cfg j).nodes b = some lb → (x.cfg j).clock b = some tb → tb ≤ time →
      ∀ (r : Root) (left right : BeaconBlock preset fork),
      la.st.state.blocks[r]? = some left → lb.st.state.blocks[r]? = some right → left = right) ∨
      HonestCollision x time := by
  classical
  -- An index is a validator and a step, read through its local state there.
  rcases Store.blocks_agree_or_collision
      (fun k : ValidatorIndex × ℕ =>
        match (x.cfg k.2).nodes k.1 with
        | some l => l.st.state
        | none => anchor)
      (fun k => ∃ l t, (x.cfg k.2).nodes k.1 = some l ∧ (x.cfg k.2).clock k.1 = some t ∧
        t ≤ time) with agree | collision
  · refine .inl fun a b i j la lb ta tb hla hta hti hlb htb htj r left right hl hr => ?_
    have := agree (a, i) ⟨la, ta, hla, hta, hti⟩ (b, j) ⟨lb, tb, hlb, htb, htj⟩ r left right
    simp only [hla, hlb] at this
    exact this hl hr
  · obtain ⟨⟨a, i⟩, ⟨la, ta, hla, hta, hti⟩, ⟨b, j⟩, ⟨lb, tb, hlb, htb, htj⟩, r, evidence,
      searched⟩ := collision
    simp only [hla, hlb] at searched
    exact .inr ⟨a, b, i, j, la, lb, ta, tb, hla, hta, hti, hlb, htb, htj, r, evidence, searched⟩

/-- Honest stores up to a time that agree on every block they both hold do not collide. -/
theorem not_honestCollision_of_agree_direct
    {x : Framework.RealStsMulticastMultisetLog.Exec
      (honestNode config checks sources anchorState anchorBlock assignment genesisTimeMs anchor)}
    {time : ℕ}
    (agree : ∀ a b i j la lb ta tb, (x.cfg i).nodes a = some la → (x.cfg i).clock a = some ta →
      ta ≤ time → (x.cfg j).nodes b = some lb → (x.cfg j).clock b = some tb → tb ≤ time →
      ∀ (r : Root) (left right : BeaconBlock preset fork),
      la.st.state.blocks[r]? = some left → lb.st.state.blocks[r]? = some right → left = right) :
    ¬HonestCollision x time := by
  rintro ⟨a, b, i, j, la, lb, ta, tb, hla, hta, hti, hlb, htb, htj, _, ⟨r, left, right⟩, found⟩
  obtain ⟨leftFound, rightFound, different⟩ := Store.findBlockCollision_held found
  exact different (agree a b i j la lb ta tb hla hta hti hlb htb htj r left right leftFound
    rightFound)

/-- Two honest stores read equal cached target states, or their bounded stores name a collision.

Each store is at a step where its validator's own clock reads at most the time. -/
theorem targetStates_eq_or_collision_direct
    (x : Framework.RealStsMulticastMultisetLog.Exec
      (honestNode config checks sources anchorState anchorBlock assignment genesisTimeMs anchor))
    (anchored : getForkchoiceStore config anchorState anchorBlock = .ok anchor) {last : ℕ}
    {u w : ValidatorIndex} {n k : ℕ} {lu lw : Framework.RealStsMulticastMultisetLog.Local _ _ _}
    (first : (x.cfg n).nodes u = some lu) (second : (x.cfg k).nodes w = some lw) {tu tw : ℕ}
    (firstClock : (x.cfg n).clock u = some tu) (secondClock : (x.cfg k).clock w = some tw)
    (nBound : tu ≤ last) (kBound : tw ≤ last)
    {target : Checkpoint} {leftStore rightStore : Store preset fork}
    {left right : BeaconState preset fork}
    (leftStored : lu.st.state.storeTargetCheckpointState config checks target = .ok leftStore)
    (leftRead : leftStore.checkpointState target = .ok left)
    (rightStored : lw.st.state.storeTargetCheckpointState config checks target = .ok rightStore)
    (rightRead : rightStore.checkpointState target = .ok right) : left = right ∨
    ∃ a b i j la lb ta tb, (x.cfg i).nodes a = some la ∧ (x.cfg i).clock a = some ta ∧
      ta ≤ last ∧ (x.cfg j).nodes b = some lb ∧ (x.cfg j).clock b = some tb ∧ tb ≤ last ∧
      ∃ root collision, Store.findBlockCollision la.st.state lb.st.state [root] =
        some collision := by
  rcases blocksAgree_or_collision_direct x last with agree | collision
  swap
  · exact .inr collision
  left
  obtain ⟨leftBase, leftSlot, leftFound, leftSlotOk, leftRun⟩ :=
    targetState_fixedChecks_direct x anchored first leftStored leftRead
  obtain ⟨rightBase, rightSlot, rightFound, rightSlotOk, rightRun⟩ :=
    targetState_fixedChecks_direct x anchored second rightStored rightRead
  have baseEq := blockStates_eq_direct x anchored rfl rfl first second
    (agree u w n k lu lw tu tw first firstClock nBound second secondClock kBound)
    leftFound rightFound
  have slotEq := Except.ok.inj (leftSlotOk.symm.trans rightSlotOk)
  subst rightBase
  subst rightSlot
  exact Except.ok.inj (leftRun.symm.trans rightRun)

/-! ### Votes -/

/-- A duty vote names the head used by its voter and a block no later than its duty slot. -/
theorem VoteAt.data_head_direct
    {x : Framework.RealStsMulticastMultisetLog.Exec
      (honestNode config checks sources anchorState anchorBlock assignment genesisTimeMs anchor)}
    (anchored : getForkchoiceStore config anchorState anchorBlock = .ok anchor)
    (anchorSlot : anchorBlock.slot ≤ anchorState.slot) {v : ValidatorIndex} {slot : Slot}
    {committeeIndex : CommitteeIndex} {time n : ℕ}
    {l : Framework.RealStsMulticastMultisetLog.Local _ _ _}
    {attestation : Attestation preset fork} {indexed : IndexedAttestation preset fork}
    (vote : VoteAt x v slot committeeIndex time n l attestation indexed)
    (deadline : IsAttestationDeadline fork config genesisTimeMs slot time) {due : UInt64}
    (dueOk : getAttestationDueMs config fork = .ok due) (inSlot : due < config.SLOT_DURATION_MS) :
    attestation.data.slot = slot ∧
      attestation.data.target.epoch = computeEpochAtSlot preset slot ∧
      ∃ head block, l.st.state.getHead config = .ok head ∧
        l.st.state.blocks[head.root]? = some block ∧
        attestation.data.beaconBlockRoot = head.root ∧ block.slot ≤ slot := by
  obtain ⟨startTime, due', startOk, dueOk', timeEq⟩ := deadline
  rw [dueOk, Except.ok.injEq] at dueOk'
  subst due'
  have current : l.st.state.getCurrentSlot config = .ok slot := by
    unfold Store.getCurrentSlot
    rw [vote.genesis]
    exact mapError_ok_iff.mpr (computeSlotAtTimeMs_inside startOk
      (vote.upToDate.1.trans timeEq) inSlot)
  have forward := (forwardReachable_direct x
    (fun _ => Store.ForwardReachable.anchor anchored) n v l vote.known).1
  have positive : 0 < config.SLOT_DURATION_MS := by
    have := UInt64.lt_iff_toNat_lt.mp inSlot
    exact UInt64.lt_iff_toNat_lt.mpr (by simp; omega)
  obtain ⟨currentSlot, currentOk, blocks, states⟩ :=
    forward.slots_le_current positive anchorSlot
  rw [current, Except.ok.injEq] at currentOk
  subst currentSlot
  obtain ⟨head, block, headState, state, headOk, known, stateOk, advanced, made⟩ :=
    vote.honestData
  have stateBound : headState.slot ≤ slot :=
    states head.root headState (Store.blockState_ok_iff.mp stateOk)
  have atSlot : state.slot = slot := by
    unfold lookaheadState at advanced
    split at advanced
    · exact (processSlots_slot (mapError_ok_iff.mp advanced)).2
    · simp only [pure, Except.pure, Except.ok.injEq] at advanced
      subst state
      exact UInt64.le_antisymm stateBound (UInt64.not_lt.mp ‹¬ headState.slot < slot›)
  obtain ⟨-, -, dataSlot, dataRoot, -, epoch⟩ := getAttestationData_eq_ok_iff.mp made
  exact ⟨dataSlot.trans atSlot, by simpa [getCurrentEpoch, atSlot] using epoch,
    head, block, headOk, known, dataRoot, blocks head.root block known⟩

/-- A duty vote's block reads the target checkpoint at the target epoch.

The anchor starts at an epoch boundary; nonzero state roots prevent repeated header filling. -/
theorem VoteAt.data_target_direct
    {x : Framework.RealStsMulticastMultisetLog.Exec
      (honestNode config checks sources anchorState anchorBlock assignment genesisTimeMs anchor)}
    (anchored : getForkchoiceStore config anchorState anchorBlock = .ok anchor)
    (anchorSlot : anchorBlock.slot = anchorState.slot)
    (anchorAtBoundary : isStartSlotAtEpoch preset anchorBlock.slot = .ok true)
    {v : ValidatorIndex} {slot : Slot} {committeeIndex : CommitteeIndex} {time n : ℕ}
    {l : Framework.RealStsMulticastMultisetLog.Local _ _ _}
    {attestation : Attestation preset fork} {indexed : IndexedAttestation preset fork}
    (vote : VoteAt x v slot committeeIndex time n l attestation indexed)
    (nonzero : ∀ (root : Root) (block : BeaconBlock preset fork),
      l.st.state.blocks[root]? = some block → block.stateRoot ≠ Vector.replicate 32 0) :
    l.st.state.getCheckpointBlock attestation.data.beaconBlockRoot
      attestation.data.target.epoch = .ok attestation.data.target.root := by
  have reachable := (reachable_direct x (fun _ => Store.Reachable.anchor anchored) n v l
    vote.known).1
  -- The voter reads its own attestation, so it holds the target block.
  have known : ∃ targetBlock,
      l.st.state.blocks[attestation.data.target.root]? = some targetBlock := by
    obtain ⟨withTarget, targetState, storing, reading, -⟩ := vote.reads
    unfold Store.storeTargetCheckpointState at storing
    split at storing
    · simp only [pure, Except.pure, Except.ok.injEq] at storing
      subst withTarget
      obtain ⟨base, _, held, -⟩ := reachable.checkpointStatesFromBlocks
        (Store.checkpointState_ok_iff.mp reading)
      exact reachable.known_of_blockState held
    · simp only [bind_ok_iff] at storing
      obtain ⟨computedState, computed, -⟩ := storing
      unfold Store.computeCheckpointState Store.blockStateAtEpoch at computed
      simp only [bind_ok_iff] at computed
      obtain ⟨base, held, -⟩ := computed
      exact reachable.known_of_blockState (Store.blockState_ok_iff.mp held)
  obtain ⟨targetBlock, targetKnown⟩ := known
  obtain ⟨head, headOk, read⟩ := vote.honestData.target_read reachable anchorSlot
    anchorAtBoundary nonzero reachable targetKnown
  -- The vote names the same head.
  obtain ⟨head', _, _, _, headOk', -, -, -, made⟩ := vote.honestData
  rw [headOk, Except.ok.injEq] at headOk'
  subst head'
  rw [(getAttestationData_eq_ok_iff.mp made).2.2.2.1]
  exact read

/-- An honest duty vote is on the wire after its step, in a message that signs its own data. -/
theorem VoteAt.signed_sent_direct
    {x : Framework.RealStsMulticastMultisetLog.Exec
      (honestNode config checks sources anchorState anchorBlock assignment genesisTimeMs anchor)}
    (anchored : getForkchoiceStore config anchorState anchorBlock = .ok anchor)
    {v : ValidatorIndex} {slot : Slot} {committee : CommitteeIndex} {deadline n : ℕ}
    {l : Framework.RealStsMulticastMultisetLog.Local _ _ _}
    {attestation : Attestation preset fork} {indexed : IndexedAttestation preset fork}
    (vote : VoteAt x v slot committee deadline n l attestation indexed) :
    Message.attestation attestation ∈ sentOf (x.cfg (n + 1)) ∧
      (v, attestation.data) ∈
        statements config checks anchorState anchorBlock (Message.attestation attestation) := by
  obtain ⟨envelope, fresh, carries⟩ := vote.sends
  refine ⟨⟨envelope, Multiset.mem_of_le (Multiset.sub_le_self _ _) fresh, carries⟩, ?_⟩
  obtain ⟨_, _, _, _, indexedOk, _⟩ := vote.reads
  obtain ⟨attesters, attestersOk, _⟩ := getAttestingIndices_of_getIndexedAttestation indexedOk
  obtain ⟨indexed', indexedOk', _, dataEq, _⟩ :=
    getIndexedAttestation_of_getAttestingIndices attestersOk
  rw [indexedOk, Except.ok.injEq] at indexedOk'
  subst indexedOk'
  have reached := (reachable_direct x (fun _ => Store.Reachable.anchor anchored) n v l
    vote.known).1
  refine ⟨l.st.state, indexed, reached, vote.reads, ?_, dataEq.symm⟩
  have alone := vote.alone
  simp only [← Array.mem_toList_iff, alone, List.mem_singleton]

/-- A held, timely duty attestation is accepted, or bounded honest stores name a collision.

The voter's and the receiver's own clocks each read at most the time, at their own steps. -/
theorem VoteAt.accepted_of_target_known_direct
    {x : Framework.RealStsMulticastMultisetLog.Exec
      (honestNode config checks sources anchorState anchorBlock assignment genesisTimeMs anchor)}
    (anchored : getForkchoiceStore config anchorState anchorBlock = .ok anchor) {last : ℕ}
    {v w : ValidatorIndex} {slot : Slot} {committeeIndex : CommitteeIndex} {deadline n k : ℕ}
    {l lw : Framework.RealStsMulticastMultisetLog.Local _ _ _}
    {attestation : Attestation preset fork} {indexed : IndexedAttestation preset fork}
    (vote : VoteAt x v slot committeeIndex deadline n l attestation indexed)
    (committees : ∀ withTarget targetState,
      l.st.state.storeTargetCheckpointState config checks attestation.data.target =
        .ok withTarget →
      withTarget.checkpointState attestation.data.target = .ok targetState →
      checkAttestationCommittees targetState attestation = .ok ())
    (receiverKnown : (x.cfg k).nodes w = some lw) {tn tk : ℕ}
    (voterClock : (x.cfg n).clock v = some tn) (receiverClock : (x.cfg k).clock w = some tk)
    (nBound : tn ≤ last) (kBound : tk ≤ last)
    {targetBlock : BeaconBlock preset fork}
    (known : lw.st.state.blocks[attestation.data.target.root]? = some targetBlock)
    (valid : lw.st.state.validateOnAttestation config attestation false = .ok ()) :
    ((∃ after, lw.st.state.onAttestation config checks attestation false = .ok after) ∧
      ReadsAttestation config checks lw.st.state attestation indexed) ∨
    ∃ a b i j la lb ta tb, (x.cfg i).nodes a = some la ∧ (x.cfg i).clock a = some ta ∧
      ta ≤ last ∧ (x.cfg j).nodes b = some lb ∧ (x.cfg j).clock b = some tb ∧ tb ≤ last ∧
      ∃ root collision, Store.findBlockCollision la.st.state lb.st.state [root] =
        some collision := by
  rcases blocksAgree_or_collision_direct x last with agree | collision
  swap
  · exact .inr collision
  obtain ⟨sourceStore, sourceState, sourceStored, sourceRead, indexedOk, signed⟩ := vote.reads
  obtain ⟨base, boundary, baseFound, boundaryOk, ran⟩ :=
    targetState_fixedChecks_direct x anchored vote.known sourceStored sourceRead
  have reached := (reachable_direct x (fun _ => Store.Reachable.anchor anchored) k w lw
    receiverKnown).1
  obtain ⟨receiverBase, receiverBaseFound, _, _⟩ := reached.blockStatesFromParents known
  have baseEq := blockStates_eq_direct x anchored rfl rfl vote.known receiverKnown
    (agree v w n k l lw tn tk vote.known voterClock nBound receiverKnown receiverClock kBound)
    baseFound receiverBaseFound
  subst receiverBase
  have computed : lw.st.state.computeCheckpointState config checks
      attestation.data.target = .ok sourceState := by
    simpa [Store.computeCheckpointState, Store.blockStateAtEpoch,
      Store.blockState_ok_iff.mpr receiverBaseFound,
      boundaryOk, lookaheadState, bind, Except.bind, Except.mapError] using ran
  obtain ⟨withTarget, targetState, stored, read⟩ := Store.exists_storeTargetCheckpointState computed
  rcases targetStates_eq_or_collision_direct x anchored vote.known receiverKnown voterClock
      receiverClock nBound kBound sourceStored sourceRead stored read with stateEq | collision
  swap
  · exact .inr collision
  subst targetState
  have committees := committees sourceStore sourceState sourceStored sourceRead
  left
  refine ⟨⟨withTarget.updateLatestMessages indexed.attestingIndices.data.toList attestation, ?_⟩,
    ⟨withTarget, sourceState, stored, read, indexedOk, signed⟩⟩
  simp [Store.onAttestation, valid, stored, read, committees, indexedOk, signed,
    bind, Except.bind, Except.mapError, pure, Except.pure]

/-- A timely duty attestation before the receiver's current slot is accepted or names a collision.

The voter's and the receiver's own clocks each read at most the time, at their own steps. -/
theorem VoteAt.accepted_at_slot_of_payloadVote_direct
    {x : Framework.RealStsMulticastMultisetLog.Exec
      (honestNode config checks sources anchorState anchorBlock assignment genesisTimeMs anchor)}
    (anchored : getForkchoiceStore config anchorState anchorBlock = .ok anchor) {last : ℕ}
    {v w : ValidatorIndex} {slot current : Slot} {committeeIndex : CommitteeIndex}
    {deadline n arrival : ℕ} {l lw : Framework.RealStsMulticastMultisetLog.Local _ _ _}
    {attestation : Attestation preset fork} {indexed : IndexedAttestation preset fork}
    (vote : VoteAt x v slot committeeIndex deadline n l attestation indexed)
    (committees : ∀ withTarget targetState,
      l.st.state.storeTargetCheckpointState config checks attestation.data.target =
        .ok withTarget →
      withTarget.checkpointState attestation.data.target = .ok targetState →
      checkAttestationCommittees targetState attestation = .ok ())
    (receiverKnown : (x.cfg arrival).nodes w = some lw)
    (currentOk : lw.st.state.getCurrentSlot config = .ok current)
    (recent : attestation.data.target.epoch = computeEpochAtSlot preset current ∨
      attestation.data.target.epoch = saturatingSub (computeEpochAtSlot preset current) 1)
    (past : attestation.data.slot < current) {tn ta : ℕ}
    (voterClock : (x.cfg n).clock v = some tn)
    (receiverClock : (x.cfg arrival).clock w = some ta)
    (arrivalBound : ta ≤ last) (nBound : tn ≤ last)
    {voted : BeaconBlock preset fork}
    (votedKnown : lw.st.state.blocks[attestation.data.beaconBlockRoot]? = some voted)
    (notFuture : voted.slot ≤ attestation.data.slot)
    (payload : ∀ gloas : .glamsterdam ≤ fork,
      lw.st.state.validatePayloadVote gloas attestation voted = .ok ())
    (checkpoint : lw.st.state.getCheckpointBlock attestation.data.beaconBlockRoot
      attestation.data.target.epoch = .ok attestation.data.target.root) :
    ((∃ after, lw.st.state.onAttestation config checks attestation false = .ok after) ∧
      ReadsAttestation config checks lw.st.state attestation indexed) ∨
    HonestCollision x last := by
  obtain ⟨_, target, _, targetKnown, _, _⟩ := Store.isAncestor_of_getCheckpointBlock checkpoint
  -- The honest vote's data puts its target at the epoch of its slot.
  have epoch : attestation.data.target.epoch = computeEpochAtSlot preset attestation.data.slot := by
    obtain ⟨_, _, _, _, _, _, _, _, made⟩ := vote.honestData
    exact target_epoch_eq_of_getAttestationData made
  have valid := validateOnAttestation_of_facts currentOk recent epoch targetKnown votedKnown
    notFuture payload checkpoint past
  exact vote.accepted_of_target_known_direct anchored committees receiverKnown voterClock
    receiverClock nBound arrivalBound targetKnown valid

/-- A timely duty attestation at the receiver's next slot is accepted or names a collision.

The voter's and the receiver's own clocks each read at most the time, at their own steps. -/
theorem VoteAt.accepted_at_next_slot_of_payloadVote_direct
    {x : Framework.RealStsMulticastMultisetLog.Exec
      (honestNode config checks sources anchorState anchorBlock assignment genesisTimeMs anchor)}
    (anchored : getForkchoiceStore config anchorState anchorBlock = .ok anchor) {last : ℕ}
    {v w : ValidatorIndex} {slot next : Slot} {committeeIndex : CommitteeIndex}
    {deadline n arrival : ℕ} {l lw : Framework.RealStsMulticastMultisetLog.Local _ _ _}
    {attestation : Attestation preset fork} {indexed : IndexedAttestation preset fork}
    (vote : VoteAt x v slot committeeIndex deadline n l attestation indexed)
    (committees : ∀ withTarget targetState,
      l.st.state.storeTargetCheckpointState config checks attestation.data.target =
        .ok withTarget →
      withTarget.checkpointState attestation.data.target = .ok targetState →
      checkAttestationCommittees targetState attestation = .ok ())
    (dataSlot : attestation.data.slot = slot)
    (nextOk : addChecked slot 1 = .ok next)
    (receiverKnown : (x.cfg arrival).nodes w = some lw)
    (currentOk : lw.st.state.getCurrentSlot config = .ok next) {tn ta : ℕ}
    (voterClock : (x.cfg n).clock v = some tn)
    (receiverClock : (x.cfg arrival).clock w = some ta)
    (arrivalBound : ta ≤ last) (nBound : tn ≤ last)
    {voted : BeaconBlock preset fork}
    (votedKnown : lw.st.state.blocks[attestation.data.beaconBlockRoot]? = some voted)
    (notFuture : voted.slot ≤ slot)
    (payload : ∀ gloas : .glamsterdam ≤ fork,
      lw.st.state.validatePayloadVote gloas attestation voted = .ok ())
    (checkpoint : lw.st.state.getCheckpointBlock attestation.data.beaconBlockRoot
      attestation.data.target.epoch = .ok attestation.data.target.root) :
    ((∃ after, lw.st.state.onAttestation config checks attestation false = .ok after) ∧
      ReadsAttestation config checks lw.st.state attestation indexed) ∨
    HonestCollision x last := by
  -- The honest vote's data puts its target at the epoch of its slot.
  have epoch : attestation.data.target.epoch = computeEpochAtSlot preset slot := by
    obtain ⟨_, _, _, _, _, _, _, _, made⟩ := vote.honestData
    exact dataSlot ▸ target_epoch_eq_of_getAttestationData made
  have past : attestation.data.slot < next := UInt64.lt_iff_toNat_lt.mpr (by
    have sum := (addChecked_ok_iff.mp (dataSlot ▸ nextOk)).2
    simp only [UInt64.toNat_one] at sum
    omega)
  exact vote.accepted_at_slot_of_payloadVote_direct anchored committees receiverKnown currentOk
    ((epoch.trans (congrArg (computeEpochAtSlot preset) dataSlot).symm) ▸
      epoch_recent_at_next_slot (dataSlot ▸ nextOk))
    past voterClock receiverClock arrivalBound nBound votedKnown (dataSlot ▸ notFuture) payload
    checkpoint

/-- Before Gloas, a timely duty attestation at the receiver's next slot is accepted.

Otherwise two honest stores collide, each at a step where its own clock reads at most the time.

The voter's and the receiver's own clocks each read at most the time, at their own steps. -/
theorem VoteAt.accepted_at_next_slot_direct (preGloas : fork < .glamsterdam)
    {x : Framework.RealStsMulticastMultisetLog.Exec
      (honestNode config checks sources anchorState anchorBlock assignment genesisTimeMs anchor)}
    (anchored : getForkchoiceStore config anchorState anchorBlock = .ok anchor) {last : ℕ}
    {v w : ValidatorIndex} {slot next : Slot} {committeeIndex : CommitteeIndex}
    {deadline n arrival : ℕ} {l lw : Framework.RealStsMulticastMultisetLog.Local _ _ _}
    {attestation : Attestation preset fork} {indexed : IndexedAttestation preset fork}
    (vote : VoteAt x v slot committeeIndex deadline n l attestation indexed)
    (committees : ∀ withTarget targetState,
      l.st.state.storeTargetCheckpointState config checks attestation.data.target =
        .ok withTarget →
      withTarget.checkpointState attestation.data.target = .ok targetState →
      checkAttestationCommittees targetState attestation = .ok ())
    (dataSlot : attestation.data.slot = slot)
    (nextOk : addChecked slot 1 = .ok next)
    (receiverKnown : (x.cfg arrival).nodes w = some lw)
    (currentOk : lw.st.state.getCurrentSlot config = .ok next) {tn ta : ℕ}
    (voterClock : (x.cfg n).clock v = some tn)
    (receiverClock : (x.cfg arrival).clock w = some ta)
    (arrivalBound : ta ≤ last) (nBound : tn ≤ last)
    {voted : BeaconBlock preset fork}
    (votedKnown : lw.st.state.blocks[attestation.data.beaconBlockRoot]? = some voted)
    (notFuture : voted.slot ≤ slot)
    (checkpoint : lw.st.state.getCheckpointBlock attestation.data.beaconBlockRoot
      attestation.data.target.epoch = .ok attestation.data.target.root) :
    ((∃ after, lw.st.state.onAttestation config checks attestation false = .ok after) ∧
      ReadsAttestation config checks lw.st.state attestation indexed) ∨
    ∃ a b i j la lb ta tb, (x.cfg i).nodes a = some la ∧ (x.cfg i).clock a = some ta ∧
      ta ≤ last ∧ (x.cfg j).nodes b = some lb ∧ (x.cfg j).clock b = some tb ∧ tb ≤ last ∧
      ∃ root collision, Store.findBlockCollision la.st.state lb.st.state [root] =
        some collision :=
  vote.accepted_at_next_slot_of_payloadVote_direct anchored committees dataSlot nextOk
    receiverKnown currentOk voterClock receiverClock arrivalBound nBound votedKnown notFuture
    (fun gloas => False.elim (Nat.not_le_of_lt preGloas gloas)) checkpoint

/-! ### Proposals -/

/-- A receiver that holds an honest proposal before the deadline boosts it as a leaf.

It holds the block at a step where its own clock reads before the deadline of the proposal's slot.

Later in the slot, parents lie below children, the block is boosted, and no held block is on it. -/
theorem boosted_leaf_of_proposal_direct
    {x : Framework.RealStsMulticastMultisetLog.Exec
      (honestNode config checks sources anchorState anchorBlock assignment genesisTimeMs anchor)}
    (anchored : getForkchoiceStore config anchorState anchorBlock = .ok anchor)
    (anchorSlot : anchorBlock.slot ≤ anchorState.slot)
    {v u : ValidatorIndex} {slot : Slot} {time n : ℕ}
    {l : Framework.RealStsMulticastMultisetLog.Local _ _ _}
    {signed : SignedBeaconBlock preset fork} (proposal : ProposalAt x v slot time n l signed)
    {root : Root} (rooted : SszType.hashTreeRoot signed.message = .ok root)
    -- The root is not 32 zero bytes, the value that means no boost.
    (nonzero : root ≠ Vector.replicate 32 0) {due : UInt64}
    (dueOk : getAttestationDueMs config fork = .ok due) (duePositive : 0 < due)
    (inSlot : due < config.SLOT_DURATION_MS)
    -- The receiver holds the block at a step where its clock reads before the attestations are due.
    {k₀ : ℕ} {l₀ : Framework.RealStsMulticastMultisetLog.Local _ _ _}
    (heldKnown : (x.cfg k₀).nodes u = some l₀) {t₀ : ℕ} (heldClock : (x.cfg k₀).clock u = some t₀)
    (early : t₀ < time + due.toNat)
    (held : l₀.st.state.blocks[root]? = some signed.message)
    -- Before it holds the block, in the slot, nothing is boosted.
    --
    -- Then its head and the parent of the block have one dependent root for the epoch.
    (headed : ∀ m ≤ k₀, ∀ lm, (x.cfg m).nodes u = some lm →
      lm.st.state.blocks[root]? = none →
      lm.st.state.getCurrentSlot config = .ok slot →
      (∃ head dependent, lm.st.state.getHead config = .ok head ∧
          lm.st.state.getShufflingDependentRoot head.root
            (computeEpochAtSlot preset slot) = .ok dependent ∧
          lm.st.state.getShufflingDependentRoot signed.message.parentRoot
            (computeEpochAtSlot preset slot) = .ok dependent) ∧
        lm.st.state.proposerBoostRoot = Vector.replicate 32 0)
    -- A later step of the slot.
    {k : ℕ} (later : k₀ ≤ k) {lk : Framework.RealStsMulticastMultisetLog.Local _ _ _}
    (isKnown : (x.cfg k).nodes u = some lk)
    (stays : lk.st.state.getCurrentSlot config = .ok slot)
    -- An assumption on roots: no block that the store holds has the parent root of the anchor.
    (unknown : lk.st.state.blocks[anchorBlock.parentRoot]? = none) :
    lk.st.state.ParentsBelow ∧ lk.st.state.proposerBoostRoot = root ∧
      ∀ (child : Root) (block : BeaconBlock preset fork),
        lk.st.state.blocks[child]? = some block → block.parentRoot ≠ root := by
  have sameSlot := proposal.inSlot
  subst sameSlot
  have positive : 0 < config.SLOT_DURATION_MS := UInt64.lt_of_le_of_lt UInt64.zero_le inSlot
  have forward := forwardReachable_direct x (fun _ => Store.ForwardReachable.anchor anchored)
  -- Blocks only grow, so the parent root of the anchor is unknown at every earlier known step.
  have unknownAt : ∀ m ≤ k, ∀ lm, (x.cfg m).nodes u = some lm →
      lm.st.state.blocks[anchorBlock.parentRoot]? = none := by
    intro m le lm hm
    cases found : lm.st.state.blocks[anchorBlock.parentRoot]? with
    | none => rfl
    | some block =>
      rw [blocks_of_le_direct x le hm isKnown found] at unknown
      cases unknown
  have lower : ∀ m ≤ k, ∀ lm, (x.cfg m).nodes u = some lm → lm.st.state.ParentsBelow :=
    fun m le lm hm => (forward m u lm hm).1.reachable.parentsBelow anchorSlot (unknownAt m le lm hm)
  -- The proposer lacks the block when it proposes, so the anchor lacks it too.
  have fresh : anchor.blocks[root]? = none := by
    cases found : anchor.blocks[root]? with
    | none => rfl
    | some block =>
      obtain ⟨m, hm, lᵥ, startKnown, started⟩ := exists_start_of_nodes x n v l proposal.known
      have atStart : lᵥ.st.state.blocks[root]? = some block := by
        rw [started]
        exact found
      have kept := blocks_of_le_direct x hm startKnown proposal.known atStart
      have notHeld := proposal.fresh root rooted
      simp [Std.TreeMap.contains_eq_isSome_getElem?, kept] at notHeld
  -- The receiver's store has the proposer's time of genesis.
  obtain ⟨tU, clockU, genesisU, -, upper⟩ := clock_bounds_direct x u k₀ heldKnown
  rw [heldClock] at clockU
  cases clockU
  obtain ⟨-, -, genesisV, startLe, -⟩ := clock_bounds_direct x v n proposal.known
  have genesis : l₀.st.state.genesisTimeMs = genesisTimeMs :=
    genesisU.trans (genesisV.symm.trans proposal.genesis)
  have anchorLe : anchor.timeMs.toNat ≤ time := by
    have := UInt64.le_iff_toNat_le.mp startLe
    have := proposal.upToDate.1
    omega
  obtain ⟨startTime, startOk, timeEq⟩ := proposal.atStart
  -- The clock is no earlier than the slot of a held block, so no earlier than the slot start.
  obtain ⟨now, nowOk, blocksLe, -⟩ := (forward k₀ u l₀ heldKnown).1.slots_le_current positive
    anchorSlot
  have low := blocksLe root signed.message held
  have read : computeSlotAtTimeMs config genesisTimeMs l₀.st.state.timeMs = .ok now := by
    unfold Store.getCurrentSlot at nowOk
    rw [genesis] at nowOk
    exact mapError_ok_iff.mp nowOk
  obtain ⟨startTime', startOk', began⟩ := slotStart_le_of_slotAtTime read low
  rw [startOk, Except.ok.injEq] at startOk'
  subst startOk'
  -- The store's time is before the deadline, since the anchor's time is at most the slot start.
  have dueNat := UInt64.lt_iff_toNat_lt.mp duePositive
  have insideNat := UInt64.lt_iff_toNat_lt.mp inSlot
  have below : l₀.st.state.timeMs.toNat < time + due.toNat := by
    have := Nat.max_le.mpr ⟨Nat.le_of_lt (Nat.lt_of_le_of_lt anchorLe
      (Nat.lt_add_of_pos_right dueNat)), Nat.le_of_lt early⟩
    omega
  have elapsedNat : (l₀.st.state.timeMs - startTime).toNat =
      l₀.st.state.timeMs.toNat - startTime.toNat :=
    UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr began)
  have current : l₀.st.state.getCurrentSlot config = .ok signed.message.slot := by
    unfold Store.getCurrentSlot
    rw [genesis]
    refine mapError_ok_iff.mpr (computeSlotAtTimeMs_inside startOk
      (due := l₀.st.state.timeMs - startTime) (by omega) ?_)
    exact UInt64.lt_iff_toNat_lt.mpr (by omega)
  have into : l₀.st.state.getTimeIntoSlotMs config = .ok (l₀.st.state.timeMs - startTime) := by
    simp [Store.getTimeIntoSlotMs, current, genesis, startOk, Except.mapError, bind,
      Except.bind, pure, Except.pure]
  -- The receiver boosts the block for the rest of the slot.
  have boosted := proposerBoostRoot_of_held_direct x later heldKnown isKnown
    (fun m le lm hm => lower m (le.trans later) lm hm) nonzero fresh held current into dueOk
    (UInt64.lt_iff_toNat_lt.mpr (by omega)) headed stays
  -- No held block builds on a block of the current slot, so the boosted block is a leaf.
  have leaf := (forward k u lk isKnown).1.not_parentRoot_of_current positive anchorSlot
    (lower k (Nat.le_refl k) lk isKnown) (blocks_of_le_direct x later heldKnown isKnown held)
    stays
  exact ⟨lower k (Nat.le_refl k) lk isKnown, boosted, leaf⟩

/-- Before Gloas, a receiver that holds an honest proposal before the deadline has it as its head.

It holds the block at a step where its own clock reads before the deadline of the proposal's slot.

It assumes that later in the slot the votes against the block weigh less than the boost. -/
theorem getHead_eq_of_proposal_direct (before : fork < .glamsterdam)
    {x : Framework.RealStsMulticastMultisetLog.Exec
      (honestNode config checks sources anchorState anchorBlock assignment genesisTimeMs anchor)}
    (anchored : getForkchoiceStore config anchorState anchorBlock = .ok anchor)
    (anchorSlot : anchorBlock.slot ≤ anchorState.slot)
    {v u : ValidatorIndex} {slot : Slot} {time n : ℕ}
    {l : Framework.RealStsMulticastMultisetLog.Local _ _ _}
    {signed : SignedBeaconBlock preset fork} (proposal : ProposalAt x v slot time n l signed)
    {root : Root} (rooted : SszType.hashTreeRoot signed.message = .ok root)
    -- The root is not 32 zero bytes, the value that means no boost.
    (nonzero : root ≠ Vector.replicate 32 0) {due : UInt64}
    (dueOk : getAttestationDueMs config fork = .ok due) (duePositive : 0 < due)
    (inSlot : due < config.SLOT_DURATION_MS)
    -- The receiver holds the block at a step where its clock reads before the attestations are due.
    {k₀ : ℕ} {l₀ : Framework.RealStsMulticastMultisetLog.Local _ _ _}
    (heldKnown : (x.cfg k₀).nodes u = some l₀) {t₀ : ℕ} (heldClock : (x.cfg k₀).clock u = some t₀)
    (early : t₀ < time + due.toNat)
    (held : l₀.st.state.blocks[root]? = some signed.message)
    -- Before it holds the block, in the slot, nothing is boosted.
    --
    -- Then its head and the parent of the block have one dependent root for the epoch.
    (headed : ∀ m ≤ k₀, ∀ lm, (x.cfg m).nodes u = some lm →
      lm.st.state.blocks[root]? = none →
      lm.st.state.getCurrentSlot config = .ok slot →
      (∃ head dependent, lm.st.state.getHead config = .ok head ∧
          lm.st.state.getShufflingDependentRoot head.root
            (computeEpochAtSlot preset slot) = .ok dependent ∧
          lm.st.state.getShufflingDependentRoot signed.message.parentRoot
            (computeEpochAtSlot preset slot) = .ok dependent) ∧
        lm.st.state.proposerBoostRoot = Vector.replicate 32 0)
    -- A later step of the slot.
    {k : ℕ} (later : k₀ ≤ k) {lk : Framework.RealStsMulticastMultisetLog.Local _ _ _}
    (isKnown : (x.cfg k).nodes u = some lk)
    (stays : lk.st.state.getCurrentSlot config = .ok slot)
    -- An assumption on roots: no block that the store holds has the parent root of the anchor.
    (unknown : lk.st.state.blocks[anchorBlock.parentRoot]? = none)
    {state : BeaconState preset fork} {nodes : List ForkChoiceNode} {score : Gwei}
    (justifiedState : lk.st.state.checkpointState lk.st.state.justifiedCheckpoint = .ok state)
    (tree : lk.st.state.getFilteredNodeTree config = .ok nodes)
    (viable : ⟨root, .pending⟩ ∈ nodes)
    (proposerScore : lk.st.state.getProposerScore config = .ok score)
    -- The votes against the block weigh less than the boost.
    (light : ∀ lower, lk.st.state.stakeAgainst lower state root < score.toNat)
    {head : ForkChoiceNode} (found : lk.st.state.getHead config = .ok head) :
    head = ⟨root, .pending⟩ := by
  obtain ⟨lower, boosted, leaf⟩ := boosted_leaf_of_proposal_direct anchored anchorSlot proposal
    rooted nonzero dueOk duePositive inSlot heldKnown heldClock early held headed later isKnown
    stays unknown
  exact Store.getHead_eq_of_boost (lower := lower) before justifiedState tree viable boosted
    nonzero proposerScore (light _) leaf found

/-- From Gloas, a receiver that holds an honest proposal before the deadline heads at its root.

It holds the block at a step where its own clock reads before the deadline of the proposal's slot.

The boost applies, and the store extends the payload of the parent as the block builds on it. -/
theorem getHead_root_eq_of_proposal_of_gloas_direct (gloas : .glamsterdam ≤ fork)
    {x : Framework.RealStsMulticastMultisetLog.Exec
      (honestNode config checks sources anchorState anchorBlock assignment genesisTimeMs anchor)}
    (anchored : getForkchoiceStore config anchorState anchorBlock = .ok anchor)
    (anchorSlot : anchorBlock.slot ≤ anchorState.slot)
    {v u : ValidatorIndex} {slot : Slot} {time n : ℕ}
    {l : Framework.RealStsMulticastMultisetLog.Local _ _ _}
    {signed : SignedBeaconBlock preset fork} (proposal : ProposalAt x v slot time n l signed)
    {root : Root} (rooted : SszType.hashTreeRoot signed.message = .ok root)
    -- The root is not 32 zero bytes, the value that means no boost.
    (nonzero : root ≠ Vector.replicate 32 0) {due : UInt64}
    (dueOk : getAttestationDueMs config fork = .ok due) (duePositive : 0 < due)
    (inSlot : due < config.SLOT_DURATION_MS)
    -- The receiver holds the block at a step where its clock reads before the attestations are due.
    {k₀ : ℕ} {l₀ : Framework.RealStsMulticastMultisetLog.Local _ _ _}
    (heldKnown : (x.cfg k₀).nodes u = some l₀) {t₀ : ℕ} (heldClock : (x.cfg k₀).clock u = some t₀)
    (early : t₀ < time + due.toNat)
    (held : l₀.st.state.blocks[root]? = some signed.message)
    -- Before it holds the block, in the slot, nothing is boosted.
    --
    -- Then its head and the parent of the block have one dependent root for the epoch.
    (headed : ∀ m ≤ k₀, ∀ lm, (x.cfg m).nodes u = some lm →
      lm.st.state.blocks[root]? = none →
      lm.st.state.getCurrentSlot config = .ok slot →
      (∃ head dependent, lm.st.state.getHead config = .ok head ∧
          lm.st.state.getShufflingDependentRoot head.root
            (computeEpochAtSlot preset slot) = .ok dependent ∧
          lm.st.state.getShufflingDependentRoot signed.message.parentRoot
            (computeEpochAtSlot preset slot) = .ok dependent) ∧
        lm.st.state.proposerBoostRoot = Vector.replicate 32 0)
    -- A later step of the slot.
    {k : ℕ} (later : k₀ ≤ k) {lk : Framework.RealStsMulticastMultisetLog.Local _ _ _}
    (isKnown : (x.cfg k).nodes u = some lk)
    (stays : lk.st.state.getCurrentSlot config = .ok slot)
    -- An assumption on roots: no block that the store holds has the parent root of the anchor.
    (unknown : lk.st.state.blocks[anchorBlock.parentRoot]? = none)
    {state : BeaconState preset fork} {nodes : List ForkChoiceNode} {score : Gwei}
    (justifiedState : lk.st.state.checkpointState lk.st.state.justifiedCheckpoint = .ok state)
    (tree : lk.st.state.getFilteredNodeTree config = .ok nodes)
    (viable : ⟨root, .pending⟩ ∈ nodes)
    -- The boost applies, which from Gloas also asks the parent of the block.
    (applies : lk.st.state.shouldApplyProposerBoost config gloas = .ok true)
    (proposerScore : lk.st.state.getProposerScore config = .ok score)
    -- An assumption on the proposer: it built on the node of the parent that the store extends.
    --
    -- That asks something only of a parent from the previous slot.
    (decided : ∀ parent extend,
      lk.st.state.blocks[signed.message.parentRoot]? = some parent →
      lk.st.state.shouldExtendPayload config gloas signed.message.parentRoot = .ok extend →
      extend = (Store.parentPayloadStatus signed.message parent == .full))
    -- The votes against the pending node of the block weigh less than the boost.
    (light : ∀ lower, lk.st.state.stakeAgainstNode lower state root < score.toNat)
    {head : ForkChoiceNode} (found : lk.st.state.getHead config = .ok head) :
    head.root = root := by
  obtain ⟨lower, boosted, leaf⟩ := boosted_leaf_of_proposal_direct anchored anchorSlot proposal
    rooted nonzero dueOk duePositive inSlot heldKnown heldClock early held headed later isKnown
    stays unknown
  -- The block is of the slot of the clock, which is the slot of the proposal.
  have current : lk.st.state.getCurrentSlot config = .ok signed.message.slot :=
    proposal.inSlot ▸ stays
  exact Store.getHead_root_eq_of_boost_of_gloas lower gloas justifiedState tree viable boosted
    applies proposerScore (blocks_of_le_direct x later heldKnown isKnown held) current decided
    (light _) leaf found

end Honest

end EthLib.Consensus.Models.Network.Direct
