module

public import EthLib.Consensus.Proofs.ForkChoice.RstsDuties
public import EthLib.Consensus.Proofs.Models.Network.RstsMap
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.FinEnum
import EthLib.Consensus.Proofs.HonestAggregation
import EthLib.Consensus.Proofs.Signing

/-!
# Proofs: a run of the rsts framework with an honest vote, under the map's conditions

Some run of honest validators that vote meets the map's conditions and view synchrony.

In it, one honest validator votes, and every other validator is corrupted from the start.

The run is infinite: after the vote, the voter's clock moves on by one at each step.
-/

@[expose] public section

namespace EthLib.Consensus.Models.Network

open Base Serialization.Ssz

section Generic

variable {ν μ σ κ : Type} [DecidableEq ν] [DecidableEq μ]

/-- The configurations of a run with one move and one send of the validator `v`.

The clock of `v` starts at `d`, then `v` comes online, moves to `s₁`, sends `m`, and waits.

Every validator of `A` is corrupted from the start. -/
noncomputable def voteCfg (P : Protocol ν μ σ κ) (start : ν → σ) (A : Finset ν) (v : ν) (d : ℕ)
    (s₁ : σ) (m : μ) : ℕ → Framework.RealStsMulticastMultisetLog.Config ν μ (RstsState σ μ)
  | 0 => ⟨fun _ => none, fun _ => none, fun _ => ∅, 0, A, ∅⟩
  | 1 => Framework.RealStsMulticastMultisetLog.setClock v d (voteCfg P start A v d s₁ m 0)
  | 2 =>
    let c := voteCfg P start A v d s₁ m 1
    { c.setNode v (some (match c[v] with
        | some l => { l with st := (P.toRsts start).restart d false l.disk }
        | none => (P.toRsts start).initialLocal v d))
      with crashed := c.crashed.erase v }
  | 3 => Framework.RealStsMulticastMultisetLog.applyNodeStepResult (P.toRsts start) v
      ⟨⟨s₁, ∅⟩, []⟩ (voteCfg P start A v d s₁ m 2)
  | 4 => Framework.RealStsMulticastMultisetLog.applyNodeStepResult (P.toRsts start) v
      ⟨⟨s₁, insert m ∅⟩, [.send ⟨m, .all⟩]⟩ (voteCfg P start A v d s₁ m 3)
  | k + 5 => Framework.RealStsMulticastMultisetLog.setClock v (d + k + 1)
      (voteCfg P start A v d s₁ m (k + 4))

/-- The steps of that run: the clock, the restart, the move, the send, then the clock again. -/
def voteLbl (v : ν) (d : ℕ) : ℕ → Framework.RealStsMulticastMultisetLog.Action ν μ Empty
  | 0 => .setClock v d
  | 1 => .restart v false
  | 2 => .tick v
  | 3 => .tick v
  | k + 4 => .setClock v (d + k + 1)

variable {P : Protocol ν μ σ κ} {start : ν → σ} {A : Finset ν} {v : ν} {d : ℕ} {s₁ : σ} {m : μ}

/-- The envelope of the send. -/
abbrev voteEnvelope (v : ν) (m : μ) : Framework.RealStsMulticastMultisetLog.Envelope ν μ :=
  (⟨m, .all⟩ : Framework.RealStsMulticastMultisetLog.Addressed ν μ).sign v

omit [DecidableEq μ] in
/-- Every configuration of the run, field by field. -/
theorem voteCfg_fields (n : ℕ) :
    (voteCfg P start A v d s₁ m n).adv = A ∧ (voteCfg P start A v d s₁ m n).crashed = ∅ ∧
      (voteCfg P start A v d s₁ m n).view = (fun _ => ∅) ∧
      (∀ q, v ≠ q → (voteCfg P start A v d s₁ m n).nodes q = none ∧
        (voteCfg P start A v d s₁ m n).clock q = none) ∧
      (voteCfg P start A v d s₁ m n).sent = (if n ≤ 3 then 0 else voteEnvelope v m ::ₘ 0) ∧
      (voteCfg P start A v d s₁ m n).clock v = (if n = 0 then none else some (d + (n - 4))) ∧
      (voteCfg P start A v d s₁ m n).nodes v =
        (if n ≤ 1 then none else if n = 2 then some ⟨⟨start v, ∅⟩, ⟨start v, ∅⟩⟩
          else if n = 3 then some ⟨⟨s₁, ∅⟩, ⟨s₁, ∅⟩⟩ else some ⟨⟨s₁, {m}⟩, ⟨s₁, {m}⟩⟩) := by
  induction n with
  | zero => simp [voteCfg]
  | succ n ih =>
    obtain ⟨hadv, hcr, hview, hother, hsent, hclock, hnodes⟩ := ih
    match n, hadv, hcr, hview, hother, hsent, hclock, hnodes with
    | 0, hadv, hcr, hview, hother, hsent, hclock, hnodes =>
      refine ⟨hadv, hcr, hview, fun q hq => ⟨(hother q hq).1, ?_⟩, hsent, ?_, hnodes⟩
      · simp [voteCfg, Framework.RealStsMulticastMultisetLog.setClock, hq]
      · simp [voteCfg, Framework.RealStsMulticastMultisetLog.setClock]
    | 1, hadv, hcr, hview, hother, hsent, hclock, hnodes =>
      rw [voteCfg]
      simp only [Framework.RealStsMulticastMultisetLog.Config.setNode, getElem_config_eq_nodes,
        Protocol.toRsts, Framework.RealStsMulticastMultisetLog.Protocol.initialLocal]
      refine ⟨?_, ?_, ?_, fun q hq => ?_, ?_, ?_, ?_⟩ <;> simp_all
    | 2, hadv, hcr, hview, hother, hsent, hclock, hnodes =>
      rw [voteCfg]
      simp only [Framework.RealStsMulticastMultisetLog.applyNodeStepResult,
        Framework.RealStsMulticastMultisetLog.applyEffects,
        Framework.RealStsMulticastMultisetLog.applyEffect,
        Framework.RealStsMulticastMultisetLog.Config.setNode, getElem_config_eq_nodes]
      refine ⟨?_, ?_, ?_, fun q hq => ?_, ?_, ?_, ?_⟩ <;> simp_all [Protocol.toRsts]
    | 3, hadv, hcr, hview, hother, hsent, hclock, hnodes =>
      rw [voteCfg]
      simp only [Framework.RealStsMulticastMultisetLog.applyNodeStepResult,
        Framework.RealStsMulticastMultisetLog.applyEffects,
        Framework.RealStsMulticastMultisetLog.applyEffect,
        Framework.RealStsMulticastMultisetLog.Config.setNode, getElem_config_eq_nodes]
      refine ⟨?_, ?_, ?_, fun q hq => ?_, ?_, ?_, ?_⟩ <;> simp_all [Protocol.toRsts]
    | k + 4, hadv, hcr, hview, hother, hsent, hclock, hnodes =>
      rw [voteCfg]
      simp only [Framework.RealStsMulticastMultisetLog.setClock]
      simp_all
      omega

omit [DecidableEq ν] [DecidableEq μ] in
/-- The time of the world after each step of the run.

It is `d` once the clock is set, then one more at each later step of the clock. -/
theorem timeOf_voteLbl : ∀ n, timeOf (voteLbl (μ := μ) v d) (n + 1) = d + (n - 3)
  | 0 => by simp [timeOf, nextTime, voteLbl]
  | 1 => by simp [timeOf, nextTime, voteLbl]
  | 2 => by simp [timeOf, nextTime, voteLbl]
  | 3 => by simp [timeOf, nextTime, voteLbl]
  | k + 4 => by
    rw [timeOf, timeOf_voteLbl (k + 3)]
    simp only [voteLbl, nextTime]
    omega

/-- Each step of the run is a step of the framework. -/
theorem voteCfg_step (hv : v ∉ A) (moves : P.Moves v d ∅ (start v) s₁)
    (sends : P.Sends v d ∅ s₁ m) :
    ∀ i, Framework.RealStsMulticastMultisetLog.Step (P.toRsts start) (voteLbl v d i)
      (voteCfg P start A v d s₁ m i) (voteCfg P start A v d s₁ m (i + 1))
  | 0 => ⟨⟨hv, trivial⟩, rfl⟩
  | 1 => by
    obtain ⟨hadv, -, -, -, -, hclock, hnodes⟩ := voteCfg_fields (P := P) (start := start) (A := A)
      (v := v) (d := d) (s₁ := s₁) (m := m) 1
    refine ⟨⟨hadv ▸ hv, .inr hnodes, by simp [hclock]⟩, d, by simpa using hclock, rfl⟩
  | 2 => by
    obtain ⟨hadv, hcr, -, -, -, hclock, hnodes⟩ := voteCfg_fields (P := P) (start := start) (A := A)
      (v := v) (d := d) (s₁ := s₁) (m := m) 2
    simp only [Nat.reduceLeDiff, ↓reduceIte] at hclock hnodes
    refine ⟨⟨hadv ▸ hv, by simp [hcr], _, d, hnodes, by simpa using hclock, trivial⟩,
      _, d, _, hnodes, by simpa using hclock, .inr (.inl ⟨s₁, moves, rfl⟩), rfl⟩
  | 3 => by
    obtain ⟨hadv, hcr, -, -, -, hclock, hnodes⟩ := voteCfg_fields (P := P) (start := start) (A := A)
      (v := v) (d := d) (s₁ := s₁) (m := m) 3
    simp only [Nat.reduceLeDiff, ↓reduceIte] at hclock hnodes
    refine ⟨⟨hadv ▸ hv, by simp [hcr], _, d, hnodes, by simpa using hclock, trivial⟩,
      _, d, _, hnodes, by simpa using hclock, .inr (.inr ⟨m, sends, rfl⟩), rfl⟩
  | k + 4 => by
    obtain ⟨hadv, -, -, -, -, hclock, -⟩ := voteCfg_fields (P := P) (start := start) (A := A)
      (v := v) (d := d) (s₁ := s₁) (m := m) (k + 4)
    refine ⟨⟨by rw [hadv]; exact hv, ?_⟩, rfl⟩
    rw [hclock]
    simp only [Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero, and_false, ↓reduceIte]
    omega

variable (P start A v d s₁ m) in
/-- The run: the configurations and steps above, the step `i` taken at the real time `i`. -/
noncomputable def voteRun (hv : v ∉ A) (moves : P.Moves v d ∅ (start v) s₁)
    (sends : P.Sends v d ∅ s₁ m) : Framework.RealStsMulticastMultisetLog.Exec (P.toRsts start) where
  cfg := voteCfg P start A v d s₁ m
  lbl := voteLbl v d
  stamp i := i
  mono i := by push_cast; linarith
  progress r := exists_nat_ge r
  init_stamp := Nat.cast_zero
  init := ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, rfl⟩
  step := voteCfg_step hv moves sends

variable {hv : v ∉ A} {moves : P.Moves v d ∅ (start v) s₁} {sends : P.Sends v d ∅ s₁ m}

/-- The honest validators of the run are those outside `A`. -/
theorem honestOf_voteRun : honestOf (voteRun P start A v d s₁ m hv moves sends) = {u | u ∉ A} :=
  rfl

/-- The run meets the map's conditions when `v` is its only honest validator. -/
theorem voteRun_simulable (honest : ∀ u, u ∉ A → u = v) :
    Simulable (voteRun P start A v d s₁ m hv moves sends) where
  noCorrupt i p := by
    match i with
    | 0 | 1 | 2 | 3 => simp [voteRun, voteLbl]
    | k + 4 => simp [voteRun, voteLbl]
  noCrashDuring k p a j := by
    match k with
    | 0 | 1 | 2 | 3 => simp [voteRun, voteLbl]
    | k + 4 => simp [voteRun, voteLbl]
  tickAtLatest i p r htick hr := by
    have hclock := (voteCfg_fields (P := P) (start := start) (A := A) (v := v) (d := d)
      (s₁ := s₁) (m := m) i).2.2.2.2.2.1
    change voteLbl v d i = .tick p at htick
    change (voteCfg P start A v d s₁ m i).clock p = some r at hr
    change r = timeOf (voteLbl v d) i
    match i, htick, hclock, hr with
    | 0, htick, _, _ | 1, htick, _, _ => simp [voteLbl] at htick
    | k + 4, htick, _, _ => simp [voteLbl] at htick
    | 2, htick, hclock, hr | 3, htick, hclock, hr =>
      simp only [voteLbl, Framework.RealStsMulticastMultisetLog.Action.tick.injEq] at htick
      subst htick
      rw [timeOf_voteLbl]
      simp_all
  unforgeable i e he s hsig hs hne := by
    have hsent := fun n => (voteCfg_fields (P := P) (start := start) (A := A) (v := v) (d := d)
      (s₁ := s₁) (m := m) n).2.2.2.2.1
    change e ∈ (voteCfg P start A v d s₁ m (i + 1)).sent - (voteCfg P start A v d s₁ m i).sent
      at he
    rw [hsent, hsent] at he
    have signer : s.1 = v := honest _ hs
    by_cases three : i = 3
    · subst three
      simp only [Nat.reduceLeDiff, ↓reduceIte, le_refl, Multiset.sub_zero] at he
      simp only [Multiset.mem_cons, Multiset.notMem_zero, or_false] at he
      subst he
      exact absurd signer hne
    · exfalso
      by_cases low : i + 1 ≤ 3
      · simp [low, show i ≤ 3 by omega] at he
      · simp [low, show ¬ i ≤ 3 by omega] at he

/-- The run meets view synchrony from time zero, for any positive delay.

This holds when `v` is its only honest validator. -/
theorem voteRun_viewSynchrony (honest : ∀ u, u ∉ A → u = v) {Δ : ℕ} (positive : 0 < Δ) :
    ViewSynchrony (voteRun P start A v d s₁ m hv moves sends) 0 Δ := by
  have fields := fun n => voteCfg_fields (P := P) (start := start) (A := A) (v := v) (d := d)
    (s₁ := s₁) (m := m) n
  refine ⟨positive, fun T => ⟨T + 4, ?_⟩, ?_⟩
  · change T ≤ timeOf (voteLbl v d) (T + 3 + 1)
    rw [timeOf_voteLbl]
    omega
  · intro n k le w hw u hu msg seen _
    obtain rfl : u = w := (honest u hu).trans (honest w hw).symm
    change msg ∈ viewOf (voteCfg P start A v d s₁ m n) u at seen
    change msg ∈ viewOf (voteCfg P start A v d s₁ m k) u
    simp only [viewOf, (fields n).2.2.1, (fields k).2.2.1, (fields n).2.2.2.2.1,
      (fields k).2.2.2.2.1] at seen ⊢
    by_cases low : n ≤ 3
    · simp [low] at seen
    · simpa [low, show ¬ k ≤ 3 by omega] using seen

/-- At step 3, the validator `v` ticks and puts `m` on the wire, at the time `d`.

It ticks from the state `s₁` and an empty view. -/
theorem voteRun_send :
    (voteRun P start A v d s₁ m hv moves sends).lbl 3 = .tick v ∧
      ((voteRun P start A v d s₁ m hv moves sends).cfg (3 + 1)).sent = voteEnvelope v m ::ₘ
        ((voteRun P start A v d s₁ m hv moves sends).cfg 3).sent ∧
      timeOf (voteRun P start A v d s₁ m hv moves sends).lbl 3 = d ∧
      stateOf start ((voteRun P start A v d s₁ m hv moves sends).cfg 3) v = s₁ ∧
      viewOf ((voteRun P start A v d s₁ m hv moves sends).cfg 3) v = ∅ := by
  have fields := fun n => voteCfg_fields (P := P) (start := start) (A := A) (v := v) (d := d)
    (s₁ := s₁) (m := m) n
  refine ⟨rfl, ?_, ?_, ?_, ?_⟩
  · change (voteCfg P start A v d s₁ m 4).sent = _ ::ₘ (voteCfg P start A v d s₁ m 3).sent
    simp [(fields 4).2.2.2.2.1, (fields 3).2.2.2.2.1]
  · change timeOf (voteLbl v d) (2 + 1) = d
    rw [timeOf_voteLbl]
    rfl
  · change stateOf start (voteCfg P start A v d s₁ m 3) v = s₁
    simp [stateOf, (fields 3).2.2.2.2.2.2]
  · change viewOf (voteCfg P start A v d s₁ m 3) v = ∅
    simp [viewOf, (fields 3).2.2.1, (fields 3).2.2.2.2.1]

end Generic

variable {preset : Preset} {fork : Fork} {config : Config} {sources : BlockSources preset fork}

/-- The slot at a time inside the first slot after genesis is zero. -/
private theorem computeSlotAtTimeMs_inside {config : Config} {genesisTimeMs due : UInt64}
    (inSlot : due < config.SLOT_DURATION_MS)
    (fits : genesisTimeMs.toNat + due.toNat < 2 ^ 64) :
    computeSlotAtTimeMs config genesisTimeMs (genesisTimeMs.toNat + due.toNat).toUInt64 =
      .ok 0 := by
  have round : (genesisTimeMs.toNat + due.toNat).toUInt64.toNat =
      genesisTimeMs.toNat + due.toNat := by
    simp only [Nat.toUInt64_eq, UInt64.toNat_ofNat']
    exact Nat.mod_eq_of_lt fits
  exact EthLib.Consensus.computeSlotAtTimeMs_inside
    (by simp [computeTimeAtSlotMs, Uint64.mulChecked, Uint64.addChecked,
      bind, Except.bind, genesisTimeMs.toNat_lt]) round inSlot

/-- Before Electra, a store reads a vote with the first seat of a committee as that seat alone.

The store holds the state of the target, and the committee is that of the data there. -/
private theorem readsAttestation_firstSeat {config : Config} {store : Store preset fork}
    {state : BeaconState preset fork} (before : fork < .pectra)
    {attestation : Attestation preset fork}
    (stored : store.checkpointStates[attestation.data.target]? = some state)
    {committee : Array ValidatorIndex}
    (committeeOk : getBeaconCommittee state 0 0 = .ok committee)
    (slotZero : attestation.data.slot = 0) (indexZero : attestation.data.index = 0)
    {v : ValidatorIndex} (first : committee[0]? = some v)
    (bits : attestation.aggregationBits.bits =
      Array.ofFn fun seat : Fin committee.size => decide (seat.val = 0)) :
    ∃ indexed, ReadsAttestation config .acceptAll store attestation indexed ∧
      indexed.attestingIndices.data.toList = [v] := by
  have notElectra : ¬ .pectra ≤ fork := Nat.not_le_of_lt before
  have notGloas : fork < .glamsterdam := Nat.lt_trans before (by decide)
  -- The store holds the state of the target, so it keeps itself.
  have contains : store.checkpointStates.contains attestation.data.target := by
    rw [Std.TreeMap.contains_eq_isSome_getElem?, stored]
    rfl
  have targetOk :
      store.storeTargetCheckpointState config .acceptAll attestation.data.target = .ok store := by
    simp [Store.storeTargetCheckpointState, contains, pure, Except.pure]
  have stateOk : store.checkpointState attestation.data.target = .ok state := by
    simp [Store.checkpointState, stored, pure, Except.pure]
  -- The bits set the first seat alone, which the validator holds.
  obtain ⟨seated, member⟩ := Array.getElem?_eq_some_iff.mp first
  obtain ⟨attesters, attestersOk⟩ :=
    committeeAttesters_ok (bits := attestation.aggregationBits.bits) (committee := committee)
      (by simp [bits])
  have attestersEq : sortedSet attesters = [v] := by
    refine eq_singleton_of_pairwise_lt (sortedSet_sorted _) fun index => ?_
    rw [mem_sortedSet, mem_committeeAttesters_iff attestersOk, bits]
    constructor
    · rintro ⟨seat, inside, rfl, set⟩
      simp only [Array.getD_eq_getD_getElem?, Array.getElem?_ofFn, inside, ↓reduceDIte,
        Option.getD_some, decide_eq_true_eq, Nat.zero_add] at set
      subst set
      exact member
    · rintro rfl
      exact ⟨0, seated, member, by simp [seated]⟩
  have indicesOk : getAttestingIndices state attestation = .ok [v] := by
    rw [getAttestingIndices_of_lt_electra before]
    simp only [slotZero, indexZero, committeeOk, attestersOk, bind, Except.bind, pure,
      Except.pure, attestersEq]
  obtain ⟨indexed, indexedOk, indices, -, -⟩ :=
    getIndexedAttestation_of_getAttestingIndices indicesOk
  have single : indexed.attestingIndices.data.toList = [v] := by
    rw [indices]
  refine ⟨indexed, ⟨store, state, targetOk, stateOk, indexedOk, ?_⟩, single⟩
  -- The validator sits in a committee, so it is in the registry, and every signature passes.
  obtain ⟨validator, found, -⟩ :=
    (mem_getActiveValidatorIndices (BeaconState.registryWithinLimit_of_lt notGloas state)).mp
      (mem_getActiveValidatorIndices_of_getBeaconCommittee committeeOk
        (member ▸ Array.getElem_mem seated))
  obtain ⟨domain, domainOk⟩ := computeDomain_total config DOMAIN_BEACON_ATTESTER
    (state.forkVersions.versionAt indexed.data.target.epoch)
    state.genesisValidatorsRoot
  obtain ⟨root, rootOk⟩ := computeSigningRoot_total indexed.data domain
  have sortedOne : sortedSet [v] = [v] := by
    simp [sortedSet, keepNew]
  have notGloas' : ¬ .glamsterdam ≤ fork := Nat.not_le_of_lt notGloas
  simp [isValidIndexedAttestation, single, sortedOne, notGloas', getValidator, found, getDomain,
    domainOk, rootOk, liftAccessor, liftSsz, SignatureChecks.acceptAll, bind, Except.bind, pure,
    Except.pure, Except.mapError]


/-- Honest validators that vote have a run of the rsts framework under the map's conditions.

In it one honest validator votes, and the run meets view synchrony from time zero.

The other premises of the end results over runs are not witnessed here. -/
theorem exists_votes_run {anchorState : BeaconState preset fork}
    {anchorBlock : BeaconBlock preset fork} {store : Store preset fork}
    -- The store starts from an anchor.
    (anchored : getForkchoiceStore config anchorState anchorBlock = .ok store)
    -- The block and the state of the anchor sit at slot zero.
    (stateZero : anchorState.slot = 0) (blockZero : anchorBlock.slot = 0)
    -- The fork is before Electra.
    (before : fork < .pectra)
    -- The anchor block does not name its own root as its parent.
    (parent : ∀ root, SszType.hashTreeRoot anchorBlock = .ok root → anchorBlock.parentRoot ≠ root)
    {committee : Array ValidatorIndex}
    -- The committee is the first committee of slot zero, in the anchor state.
    (committeeOk : getBeaconCommittee anchorState 0 0 = .ok committee) {v : ValidatorIndex}
    -- The validator `v` holds the first seat of that committee.
    --
    -- That committee fits in the bits of an attestation.
    (first : committee[0]? = some v) (small : committee.size ≤ maxAttesters preset fork)
    (slots : 0 < config.SLOT_DURATION_MS) {due : UInt64}
    -- The attestation deadline of slot zero falls inside the slot.
    (dueOk : getAttestationDueMs config fork = .ok due) (inSlot : due < config.SLOT_DURATION_MS)
    -- That deadline fits in 64 bits.
    (fits : store.genesisTimeMs.toNat + due.toNat < 2 ^ 64) {Δ : ℕ} (positive : 0 < Δ) :
    ∃ x : Framework.RealStsMulticastMultisetLog.Exec (honestNode config .acceptAll sources
        anchorState anchorBlock (Assignment.single v 0 0) store.genesisTimeMs store),
      ∃ h : Simulable x,
        -- Every validator but `v` is corrupted from the start.
        honestOf x = {v} ∧
        -- The validator votes at the deadline, by a tick that puts its attestation on the wire.
        (∃ n attestation indexed, VoteAtOnRun x v 0 0
          (store.genesisTimeMs.toNat + due.toNat) n attestation indexed) ∧
        -- The validator does its duty to vote, and the run meets view synchrony from time zero.
        Votes 0 (toExecution h) ∧ ViewSynchrony x 0 Δ := by
  obtain ⟨anchorRoot, blockRooted, checkpoints⟩ := getForkchoiceStore_checkpointStates anchored
  have stored : store.checkpointStates[(⟨getCurrentEpoch anchorState, anchorRoot⟩ : Checkpoint)]? =
      some anchorState := by
    simp [checkpoints]
  -- The anchor sits at slot zero, so the clock of the store starts at genesis.
  have clock : store.timeMs = store.genesisTimeMs := by
    have timeOk := (getForkchoiceStore_timeMs anchored).2
    have bounded := UInt64.toNat_lt store.genesisTimeMs
    simp [stateZero, computeTimeAtSlotMs, Uint64.mulChecked, Uint64.addChecked, bind,
      Except.bind, bounded] at timeOk
    exact timeOk.symm
  obtain ⟨anchorRoot', blockRooted', blocks, states⟩ := getForkchoiceStore_maps anchored
  obtain ⟨anchorRoot'', blockRooted'', -, -, justified, finalized, -, -⟩ :=
    getForkchoiceStore_anchor anchored
  rw [blockRooted, Except.ok.injEq] at blockRooted' blockRooted''
  subst blockRooted' blockRooted''
  have notGloas : fork < .glamsterdam := Nat.lt_trans before (by decide)
  have epochZero : getCurrentEpoch anchorState = 0 := by
    simp [getCurrentEpoch, computeEpochAtSlot, stateZero]
  -- The validator ticks its store to the deadline, which stays in slot zero.
  set deadline := store.genesisTimeMs.toNat + due.toNat with deadlineDef
  set ticked : Store preset fork := { store with timeMs := deadline.toUInt64 } with tickedDef
  have startSlot : store.getCurrentSlot config = .ok 0 :=
    stateZero ▸ getCurrentSlot_getForkchoiceStore slots anchored
  have slotted : computeSlotAtTimeMs config store.genesisTimeMs deadline.toUInt64 = .ok 0 :=
    computeSlotAtTimeMs_inside inSlot fits
  have tickedSlot : ticked.getCurrentSlot config = .ok 0 := by
    rw [Store.getCurrentSlot, show ticked.timeMs = deadline.toUInt64 from rfl,
      show ticked.genesisTimeMs = store.genesisTimeMs from rfl, slotted]
    rfl
  have onTicked : store.onTick config deadline.toUInt64 = .ok ticked :=
    onTick_sameSlot startSlot slotted
  have tickedTime : ticked.timeMs.toNat = deadline := by
    simp only [ticked, Nat.toUInt64_eq, UInt64.toNat_ofNat']
    exact Nat.mod_eq_of_lt fits
  have upToDate : UpToDate config .acceptAll sources deadline ∅ ticked := by
    refine ⟨tickedTime, fun after handles => ?_⟩
    cases handles with
    | tick _ _ ticks =>
      rw [show deadline.toUInt64 = ticked.timeMs from rfl, onTick_timeMs tickedSlot] at ticks
      exact (Except.ok.inj ticks).symm
    | _ => simp_all
  -- The head of the ticked store is the anchor, and the vote follows from it.
  have head : ticked.getHead config = .ok ⟨anchorRoot, .pending⟩ :=
    getHead_anchor notGloas blocks states justified finalized tickedSlot stateZero blockZero
      (parent _ blockRooted)
  let data : AttestationData :=
    { slot := 0, index := 0, beaconBlockRoot := anchorRoot
      source := anchorState.currentJustifiedCheckpoint
      target := ⟨getCurrentEpoch anchorState, anchorRoot⟩ }
  have honestData : HonestVoteData config .acceptAll ticked 0 0 data := by
    refine ⟨_, anchorBlock, anchorState, anchorState, head, by simp [ticked, blocks], ?_,
      by simp [lookaheadState, stateZero, pure, Except.pure], ?_⟩
    · simp [Store.blockState, ticked, states, pure, Except.pure]
    · have notElectra : ¬ .pectra ≤ fork := Nat.not_le_of_lt before
      have notGloas' : ¬ .glamsterdam ≤ fork := Nat.not_le_of_lt notGloas
      simp [getAttestationData, attestationDataIndex, notElectra, notGloas',
        getEpochBoundaryBlockRoot, computeStartSlotAtEpoch, epochZero, stateZero, data,
        Uint64.mulChecked, bind, Except.bind, pure, Except.pure, Except.mapError]
  -- The attestation sets the bit of the first seat of the committee.
  let attestation : Attestation preset fork :=
    { aggregationBits :=
        ⟨Array.ofFn fun seat : Fin committee.size => decide (seat.val = 0),
          fun _ => by simpa using small⟩
      data, signature := default
      committeeBits := fun electra => absurd electra (Nat.not_le_of_lt before) }
  obtain ⟨indexed, reads, single⟩ : ∃ indexed,
      ReadsAttestation config .acceptAll ticked attestation indexed ∧
        indexed.attestingIndices.data.toList = [v] :=
    readsAttestation_firstSeat (config := config) (store := ticked) (attestation := attestation)
      before stored committeeOk rfl rfl first rfl
  have statementData : ∀ x ∈ statements config .acceptAll anchorState anchorBlock
      (.attestation attestation), x.2 = data := by
    intro x mem
    obtain ⟨_, read, -, ⟨_, targetState, -, -, readIndexed, -⟩, member⟩ := mem
    rw [member.2]
    -- The read succeeds, so the signers have a value, and the indexed form keeps the data.
    cases computed : getAttestingIndices targetState attestation with
    | error failure =>
      rw [← getIndexedAttestation_eq_error_iff, readIndexed] at computed
      cases computed
    | ok attesters =>
      obtain ⟨indexed', indexedOk, -, sameData, -⟩ :=
        getIndexedAttestation_of_getAttestingIndices computed
      rw [readIndexed, Except.ok.injEq] at indexedOk
      rw [indexedOk, sameData]
  have deadlineOk : IsAttestationDeadline fork config store.genesisTimeMs 0 deadline := by
    refine ⟨store.genesisTimeMs, due, ?_, dueOk, rfl⟩
    have bounded := UInt64.toNat_lt store.genesisTimeMs
    simp [computeTimeAtSlotMs, Uint64.mulChecked, Uint64.addChecked, bind, Except.bind, bounded]
  have maySign : MaySign config .acceptAll sources anchorState anchorBlock
      (Assignment.single v 0 0) store.genesisTimeMs v deadline ∅
      ticked data :=
    ⟨0, by simp [data, Assignment.single], deadlineOk, rfl, upToDate, honestData, by simp⟩
  -- The run sets the voter's clock to the deadline, starts the voter, ticks its store, votes.
  have notMem : v ∉ (Finset.univ.erase v : Finset ValidatorIndex) := Finset.notMem_erase v _
  have honest : ∀ u, u ∉ (Finset.univ.erase v : Finset ValidatorIndex) → u = v := by
    intro u outside
    by_contra other
    exact outside (Finset.mem_erase.mpr ⟨other, Finset.mem_univ u⟩)
  have moves : Handles config .acceptAll sources deadline ∅ store ticked :=
    .tick (by rw [clock]; omega) fits onTicked
  have sends : HonestSends config .acceptAll sources anchorState anchorBlock
      (Assignment.single v 0 0) store.genesisTimeMs v deadline ∅ ticked
      (.attestation attestation) := by
    intro x mem _
    refine .inr ?_
    rw [statementData x mem]
    simpa using maySign
  let x := voteRun (honestForkChoice config .acceptAll sources anchorState anchorBlock
    (Assignment.single v 0 0) store.genesisTimeMs) (fun _ => store) (Finset.univ.erase v) v
    deadline ticked (.attestation attestation) notMem moves sends
  have simulable : Simulable x := voteRun_simulable honest
  have honestSet : honestOf x = {v} := by
    change {u | u ∉ (Finset.univ.erase v : Finset ValidatorIndex)} = {v}
    ext u
    refine ⟨honest u, fun same => ?_⟩
    rw [Set.mem_singleton_iff] at same
    subst same
    exact notMem
  obtain ⟨atTick, atSend, atTime, atState, atView⟩ := voteRun_send (hv := notMem)
    (P := honestForkChoice config .acceptAll sources anchorState anchorBlock
      (Assignment.single v 0 0) store.genesisTimeMs)
    (moves := moves) (sends := sends) (start := fun _ => store) (A := Finset.univ.erase v)
  have vote : VoteAtOnRun x v 0 0 deadline 3 attestation indexed := by
    refine ⟨.inl ⟨atTick, atSend⟩, atTime, ?_, ?_, ?_, ?_, single⟩
    · rw [atState]
    · rw [atState, atView]
      exact upToDate
    · rw [atState]
      exact honestData
    · rw [atState]
      exact reads
  refine ⟨x, simulable, honestSet, ⟨3, attestation, indexed, vote⟩, ?_,
    voteRun_viewSynchrony honest positive⟩
  -- The only duty is in slot zero, at the deadline, and the vote of step 3 does it.
  intro u member slot committeeIndex time assigned atDeadline _ _
  rw [honestSet, Set.mem_singleton_iff] at member
  subst member
  obtain ⟨rfl, rfl⟩ : slot = 0 ∧ committeeIndex = 0 := by
    simp only [Assignment.single] at assigned
    split_ifs at assigned with zero
    · exact ⟨zero.2, (Option.some.inj assigned).symm⟩
  obtain ⟨start, due', started, dued, rfl⟩ := atDeadline
  obtain ⟨start', due'', started', dued', atTime'⟩ := deadlineOk
  rw [started, Except.ok.injEq] at started'
  rw [dued, Except.ok.injEq] at dued'
  subst started' dued'
  rw [← atTime']
  exact ⟨3, attestation, indexed, (voteAt_toExecution simulable _ _ _ _ _ _ _).mpr vote⟩

end EthLib.Consensus.Models.Network
