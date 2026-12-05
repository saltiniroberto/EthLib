module

public import EthLib.Consensus.Proofs.ForkChoice.RstsDirectStore
public import EthLib.Consensus.Proofs.ForkChoice.BlockAgreement
import EthLib.Consensus.Proofs.ForkChoice.StoreEntries

/-!
# Proofs: the views and messages of honest validators, directly on the runs of the rsts framework

Each theorem here speaks of a validator's store and of its own record of its view.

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

/-- A held block is in the start state, or has a signed transition witness in the node's record.

The record is the validator's own record of its view. -/
theorem exists_signed_of_blocks_direct
    (x : Framework.RealStsMulticastMultisetLog.Exec
      ((forkChoice config checks sources signed sends).toRsts initial))
    {u : ν} {n : ℕ} {l : Framework.RealStsMulticastMultisetLog.Local _ _ _}
    (isKnown : (x.cfg n).nodes u = some l) {root : Root} {block : BeaconBlock preset fork}
    (found : l.st.state.blocks[root]? = some block) :
    ((initial u).blocks[root]? = some block ∧
        l.st.state.blockStates[root]? = (initial u).blockStates[root]?) ∨
      ∃ signedBlock : SignedBeaconBlock preset fork, ∃ pre state,
        .block signedBlock ∈ l.st.view ∧ signedBlock.message = block ∧
        SszType.hashTreeRoot signedBlock.message = .ok root ∧
        l.st.state.blockStates[block.parentRoot]? = some pre ∧
        stateTransition config checks sources.engine pre signedBlock true = .ok state ∧
        l.st.state.blockStates[root]? = some state := by
  let P (v : ν) (s : Store preset fork) (view : Set (Message preset fork)) : Prop :=
    ∀ r b, s.blocks[r]? = some b →
      ((initial v).blocks[r]? = some b ∧ s.blockStates[r]? = (initial v).blockStates[r]?) ∨
      ∃ sb pre post parent, .block sb ∈ view ∧ sb.message = b ∧
        SszType.hashTreeRoot sb.message = .ok r ∧
        s.blocks[b.parentRoot]? = some parent ∧ s.blockStates[b.parentRoot]? = some pre ∧
        stateTransition config checks sources.engine pre sb true = .ok post ∧
        s.blockStates[r]? = some post
  have maps {v : ν} {view view' : Set (Message preset fork)} {s t : Store preset fork}
      (h : P v s view) (incl : view ⊆ view') (blocks : t.blocks = s.blocks)
      (states : t.blockStates = s.blockStates) : P v t view' := by
    intro r b found
    rw [blocks] at found
    rcases h r b found with old | ⟨sb, pre, post, parent, mem, rest⟩
    · exact .inl ⟨old.1, states ▸ old.2⟩
    · exact .inr ⟨sb, pre, post, parent, incl mem, rest.1, rest.2.1,
        blocks ▸ rest.2.2.1, states ▸ rest.2.2.2.1, rest.2.2.2.2.1,
        states ▸ rest.2.2.2.2.2⟩
  have step {v : ν} {view : Set (Message preset fork)} {s t : Store preset fork}
      {sb : SignedBeaconBlock preset fork} (h : P v s view) (mem : .block sb ∈ view)
      (added : s.onBlock config checks sources sb = .ok t) : P v t view := by
    rcases Store.onBlock_same_or_insert added with
      same | ⟨r, hashed, fresh, blocks, pre, post, preFound, transition, states⟩
    · exact same ▸ h
    have parentKnown : ∃ parent, s.blocks[sb.message.parentRoot]? = some parent := by
      have checked := (Store.onBlock_checks hashed (by
        simp [Std.TreeMap.contains_eq_isSome_getElem?, fresh]) added).2.2
      unfold Store.getCheckpointBlock at checked
      simp only [bind_ok_iff] at checked
      obtain ⟨slot, _, ancestor, walked, _⟩ := checked
      obtain ⟨parent, parentFound, -⟩ := Store.getAncestor_ok_cases walked
      exact ⟨parent, parentFound⟩
    obtain ⟨parent, parentFound⟩ := parentKnown
    have different : r ≠ sb.message.parentRoot := by
      intro same
      rw [← same, fresh] at parentFound
      cases parentFound
    intro q b found
    rw [blocks, getElem?_insert_root] at found
    by_cases same : r = q
    · subst q
      simp only [↓reduceIte, Option.some.injEq] at found
      subst b
      refine .inr ⟨sb, pre, post, parent, mem, rfl, hashed, ?_, ?_, transition, ?_⟩
      · simpa [blocks, getElem?_insert_root, different] using parentFound
      · simpa [states, getElem?_insert_root, different] using preFound
      · simp [states]
    · simp only [same, ↓reduceIte] at found
      rcases h q b found with old | ⟨sb', pre', post', parent', mem', msg, hash,
        parentFound', preFound', transition', postFound'⟩
      · exact .inl ⟨old.1, by simpa [states, getElem?_insert_root, same] using old.2⟩
      · have different' : r ≠ b.parentRoot := by
          intro eq
          rw [← eq, fresh] at parentFound'
          cases parentFound'
        refine .inr ⟨sb', pre', post', parent', mem', msg, hash, ?_, ?_, transition', ?_⟩
        · simpa [blocks, getElem?_insert_root, different'] using parentFound'
        · simpa [states, getElem?_insert_root, different'] using preFound'
        · simpa [states, getElem?_insert_root, same] using postFound'
  have holds := state_view_invariant (P := forkChoice config checks sources signed sends)
    (I := P) (fun _ _ _ known => .inl ⟨known, rfl⟩)
    (fun v _ view s after h moved => by
      have moved : Handles config checks sources _ view s after := moved
      have same : view ⊆ view := fun _ h => h
      cases moved with
      | tick _ _ ticked =>
        exact maps h same (Store.onTick_frame ticked).2.2.1 (Store.onTick_frame ticked).2.2.2
      | block mem added => exact step h mem added
      | blockAttestation _ _ _ _ a =>
        exact maps h same (Store.onAttestation_frame a).2.1 (Store.onAttestation_frame a).2.2.1
      | blockAttesterSlashing _ _ _ _ a =>
        exact maps h same (Store.onAttesterSlashing_frame a).2.1
          (Store.onAttesterSlashing_frame a).2.2.1
      | attestation _ a =>
        exact maps h same (Store.onAttestation_frame a).2.1 (Store.onAttestation_frame a).2.2.1
      | attesterSlashing _ a =>
        exact maps h same (Store.onAttesterSlashing_frame a).2.1
          (Store.onAttesterSlashing_frame a).2.2.1
      | payloadAttestation _ a =>
        exact maps h same (Store.onPayloadAttestationMessage_onlyPtcVotes a).frame.2.1
          (Store.onPayloadAttestationMessage_onlyPtcVotes a).frame.2.2
      | envelope _ a =>
        exact maps h same (Store.onExecutionPayloadEnvelope_frame a).2.1
          (Store.onExecutionPayloadEnvelope_frame a).2.2
      | inclusionList _ a =>
        exact maps h same (Store.onInclusionList_frame a).2.1 (Store.onInclusionList_frame a).2.2)
    (fun _ _ _ _ h => maps h (Set.subset_insert _ _) rfl rfl) x n u l isKnown
  rcases holds.1 root block found with old | ⟨sb, pre, post, _, mem, msg, hash, _, rest⟩
  · exact .inl old
  · exact .inr ⟨sb, pre, post, mem, msg, hash, rest⟩

/-- A held block is in the start state, or has a signed transition witness in the validator's view.

The view is that of the network model: what was delivered to the validator and what it sent. -/
theorem exists_signed_of_blocks_direct_viewOf
    (x : Framework.RealStsMulticastMultisetLog.Exec
      ((forkChoice config checks sources signed sends).toRsts initial))
    {u : ν} {n : ℕ} {l : Framework.RealStsMulticastMultisetLog.Local _ _ _}
    (isKnown : (x.cfg n).nodes u = some l) {root : Root} {block : BeaconBlock preset fork}
    (found : l.st.state.blocks[root]? = some block) :
    ((initial u).blocks[root]? = some block ∧
        l.st.state.blockStates[root]? = (initial u).blockStates[root]?) ∨
      ∃ signedBlock : SignedBeaconBlock preset fork, ∃ pre state,
        .block signedBlock ∈ viewOf (x.cfg n) u ∧ signedBlock.message = block ∧
        SszType.hashTreeRoot signedBlock.message = .ok root ∧
        l.st.state.blockStates[block.parentRoot]? = some pre ∧
        stateTransition config checks sources.engine pre signedBlock true = .ok state ∧
        l.st.state.blockStates[root]? = some state :=
  (exists_signed_of_blocks_direct x isKnown found).imp_right
    fun ⟨sb, pre, post, mem, rest⟩ =>
      ⟨sb, pre, post, (view_subset_viewOf x n u l isKnown).1 mem, rest⟩

/-- Stores from one anchor agree on states wherever their blocks agree.

Both validators start from the anchor store, and their states are known at the two steps. -/
theorem blockStates_eq_direct
    (x : Framework.RealStsMulticastMultisetLog.Exec
      ((forkChoice config checks sources signed sends).toRsts initial))
    {anchorState : BeaconState preset fork} {anchorBlock : BeaconBlock preset fork}
    {anchor : Store preset fork}
    (anchored : getForkchoiceStore config anchorState anchorBlock = .ok anchor)
    {u w : ν} (startFirst : initial u = anchor) (startSecond : initial w = anchor) {n k : ℕ}
    {l l' : Framework.RealStsMulticastMultisetLog.Local _ _ _}
    (firstKnown : (x.cfg n).nodes u = some l) (secondKnown : (x.cfg k).nodes w = some l')
    (sameBlocks : ∀ (root : Root) left right, l.st.state.blocks[root]? = some left →
      l'.st.state.blocks[root]? = some right → left = right)
    {root : Root} {left right : BeaconState preset fork}
    (leftFound : l.st.state.blockStates[root]? = some left)
    (rightFound : l'.st.state.blockStates[root]? = some right) :
    left = right := by
  have keep {v : ν} {r : Root} {b : BeaconBlock preset fork}
      (known : (initial v).blocks[r]? = some b) {i : ℕ}
      {lv : Framework.RealStsMulticastMultisetLog.Local _ _ _}
      (isKnown : (x.cfg i).nodes v = some lv) :
      lv.st.state.blockStates[r]? = (initial v).blockStates[r]? := by
    have blockStep {s t : Store preset fork} {sb : SignedBeaconBlock preset fork}
        (h : s.blocks[r]? = some b ∧ s.blockStates[r]? = (initial v).blockStates[r]?)
        (added : s.onBlock config checks sources sb = .ok t) :
        t.blocks[r]? = some b ∧ t.blockStates[r]? = (initial v).blockStates[r]? := by
      refine ⟨Store.onBlock_blocks_of_found added h.1, ?_⟩
      rcases Store.onBlock_same_or_insert added with
        same | ⟨q, _, fresh, _, _, _, _, _, states⟩
      · exact same ▸ h.2
      have different : q ≠ r := by
        intro eq
        rw [eq, h.1] at fresh
        cases fresh
      simpa [states, getElem?_insert_root, different] using h.2
    have maps {s t : Store preset fork}
        (h : s.blocks[r]? = some b ∧ s.blockStates[r]? = (initial v).blockStates[r]?)
        (blocks : t.blocks = s.blocks) (states : t.blockStates = s.blockStates) :
        t.blocks[r]? = some b ∧ t.blockStates[r]? = (initial v).blockStates[r]? :=
      ⟨blocks ▸ h.1, states ▸ h.2⟩
    obtain ⟨m, le, l₀, isKnownFirst, first⟩ := exists_start_of_nodes x i v lv isKnown
    refine (of_le_of_handles x le isKnownFirst isKnown
      (R := fun s => s.blocks[r]? = some b ∧ s.blockStates[r]? = (initial v).blockStates[r]?)
      (by rw [first]; exact ⟨known, rfl⟩) fun _ _ _ _ ih moved => ?_).2
    cases moved with
    | tick _ _ a => exact maps ih (Store.onTick_frame a).2.2.1 (Store.onTick_frame a).2.2.2
    | block _ a => exact blockStep ih a
    | blockAttestation _ _ _ _ a =>
      exact maps ih (Store.onAttestation_frame a).2.1 (Store.onAttestation_frame a).2.2.1
    | blockAttesterSlashing _ _ _ _ a =>
      exact maps ih (Store.onAttesterSlashing_frame a).2.1
        (Store.onAttesterSlashing_frame a).2.2.1
    | attestation _ a =>
      exact maps ih (Store.onAttestation_frame a).2.1 (Store.onAttestation_frame a).2.2.1
    | attesterSlashing _ a =>
      exact maps ih (Store.onAttesterSlashing_frame a).2.1
        (Store.onAttesterSlashing_frame a).2.2.1
    | payloadAttestation _ a =>
      exact maps ih (Store.onPayloadAttestationMessage_onlyPtcVotes a).frame.2.1
        (Store.onPayloadAttestationMessage_onlyPtcVotes a).frame.2.2
    | envelope _ a =>
      exact maps ih (Store.onExecutionPayloadEnvelope_frame a).2.1
        (Store.onExecutionPayloadEnvelope_frame a).2.2
    | inclusionList _ a =>
      exact maps ih (Store.onInclusionList_frame a).2.1 (Store.onInclusionList_frame a).2.2
  generalize bound : left.slot.toNat = height
  induction height using Nat.strong_induction_on generalizing root left right with
  | ind height ih =>
    obtain ⟨lb, lbFound⟩ :=
      (reachable_of_start_direct x (startFirst ▸ Store.Reachable.anchor anchored) n
        firstKnown).1.known_of_blockState leftFound
    obtain ⟨rb, rbFound⟩ :=
      (reachable_of_start_direct x (startSecond ▸ Store.Reachable.anchor anchored) k
        secondKnown).1.known_of_blockState rightFound
    have message := sameBlocks root lb rb lbFound rbFound
    subst rb
    cases initialFound : anchor.blocks[root]? with
    | some b =>
      have leftKept := keep (v := u) (startFirst.symm ▸ initialFound) firstKnown
      have rightKept := keep (v := w) (startSecond.symm ▸ initialFound) secondKnown
      rw [startFirst] at leftKept
      rw [startSecond] at rightKept
      exact Option.some.inj (leftFound.symm.trans (leftKept.trans
        (rightKept.symm.trans rightFound)))
    | none =>
      rcases exists_signed_of_blocks_direct x firstKnown lbFound with old | lnew
      · rw [startFirst, initialFound] at old
        cases old.1
      rcases exists_signed_of_blocks_direct x secondKnown rbFound with old | rnew
      · rw [startSecond, initialFound] at old
        cases old.1
      obtain ⟨lsb, lp, ls, _, lmsg, _, lpFound, lt, lsFound⟩ := lnew
      obtain ⟨rsb, rp, rs, _, rmsg, _, rpFound, rt, rsFound⟩ := rnew
      have leq := Option.some.inj (lsFound.symm.trans leftFound)
      have req := Option.some.inj (rsFound.symm.trans rightFound)
      subst ls
      subst rs
      obtain ⟨earlier, atSlot⟩ := stateTransition_slot lt
      have lower : lp.slot.toNat < height := by
        rw [← bound, atSlot]
        exact UInt64.lt_iff_toNat_lt.mp earlier
      have parents := ih lp.slot.toNat lower lpFound rpFound rfl
      obtain ⟨la, lslots, _, _, lprocess, _⟩ := stateTransition_ok lt
      obtain ⟨ra, rslots, _, _, rprocess, _⟩ := stateTransition_ok rt
      rw [parents, lmsg] at lslots
      rw [rmsg] at rslots
      have advanced := Except.ok.inj (lslots.symm.trans rslots)
      rw [advanced, lmsg] at lprocess
      rw [rmsg] at rprocess
      exact Except.ok.inj (lprocess.symm.trans rprocess)

/-- From Gloas, a verified payload was verified at the start, or came from an accepted envelope.

The envelope was in the node's record, and the handler accepted it at an earlier step.

The validator's state was known there, and the payload was not yet verified. -/
theorem exists_envelope_of_verified_direct
    (x : Framework.RealStsMulticastMultisetLog.Exec
      ((forkChoice config checks sources signed sends).toRsts initial))
    (gloas : .glamsterdam ≤ fork) {v : ν} {n : ℕ}
    {l : Framework.RealStsMulticastMultisetLog.Local _ _ _}
    (isKnown : (x.cfg n).nodes v = some l) {root : Root}
    (verified : l.st.state.isPayloadVerified gloas root = true) :
    (initial v).isPayloadVerified gloas root = true ∨
      ∃ i, i < n ∧ ∃ lᵢ : Framework.RealStsMulticastMultisetLog.Local _ _ _,
        (x.cfg i).nodes v = some lᵢ ∧
        ∃ envelope : SignedExecutionPayloadEnvelope preset fork, ∃ after,
        .envelope gloas envelope ∈ lᵢ.st.view ∧
        envelope.message.beaconBlockRoot = root ∧
        lᵢ.st.state.isPayloadVerified gloas root = false ∧
        lᵢ.st.state.onExecutionPayloadEnvelope config checks sources gloas envelope =
          .ok after := by
  rcases start_or_exists_moves x isKnown (R := fun s => s.isPayloadVerified gloas root = true)
      verified with old | ⟨i, lt, lᵢ, lᵢ', before, -, held, verified, time, moved⟩
  · exact .inl old
  have moved : Handles config checks sources time lᵢ.st.view lᵢ.st.state lᵢ'.st.state := moved
  -- A move that keeps the payloads cannot verify a new one.
  have kept {t : Store preset fork} (same : t.payloads gloas = lᵢ.st.state.payloads gloas)
      (new : t = lᵢ'.st.state) : False := by
    subst t
    apply held
    unfold Store.isPayloadVerified at verified ⊢
    rw [← same]
    exact verified
  cases moved with
  | tick _ _ h => exact (kept (Store.onTick_payloads h gloas) rfl).elim
  | block _ h => exact (kept (Store.onBlock_payloads h gloas) rfl).elim
  | blockAttestation _ _ _ _ h => exact (kept (Store.onAttestation_payloads h gloas) rfl).elim
  | blockAttesterSlashing _ _ _ _ h =>
    exact (kept (Store.onAttesterSlashing_payloads h gloas) rfl).elim
  | attestation _ h => exact (kept (Store.onAttestation_payloads h gloas) rfl).elim
  | attesterSlashing _ h => exact (kept (Store.onAttesterSlashing_payloads h gloas) rfl).elim
  | payloadAttestation _ h =>
    obtain ⟨_, _, same⟩ := Store.onPayloadAttestationMessage_onlyPtcVotes h
    exact (kept (by rw [same]) rfl).elim
  | @inclusionList heze _ _ h =>
    obtain ⟨_, _, same⟩ := Store.onInclusionList_ok heze h
    exact (kept (by rw [same]) rfl).elim
  | @envelope _ envelope mem h =>
    by_cases same : envelope.message.beaconBlockRoot = root
    · exact .inr ⟨i, lt, lᵢ, before, envelope, _, mem, same, by simpa using held, h⟩
    -- An envelope for another block leaves this payload as it was.
    rcases (Store.onExecutionPayloadEnvelope_isPayloadVerified_iff h root).mp verified with
      old | other
    · exact absurd old held
    · exact absurd other.symm same

/-- From Gloas, a verified payload was verified at the start, or came from an accepted envelope.

The envelope was in the validator's view at an earlier step, and the handler accepted it there.

The view is that of the network model: what was delivered to the validator and what it sent. -/
theorem exists_envelope_of_verified_direct_viewOf
    (x : Framework.RealStsMulticastMultisetLog.Exec
      ((forkChoice config checks sources signed sends).toRsts initial))
    (gloas : .glamsterdam ≤ fork) {v : ν} {n : ℕ}
    {l : Framework.RealStsMulticastMultisetLog.Local _ _ _}
    (isKnown : (x.cfg n).nodes v = some l) {root : Root}
    (verified : l.st.state.isPayloadVerified gloas root = true) :
    (initial v).isPayloadVerified gloas root = true ∨
      ∃ i, i < n ∧ ∃ lᵢ : Framework.RealStsMulticastMultisetLog.Local _ _ _,
        (x.cfg i).nodes v = some lᵢ ∧
        ∃ envelope : SignedExecutionPayloadEnvelope preset fork, ∃ after,
        .envelope gloas envelope ∈ viewOf (x.cfg i) v ∧
        envelope.message.beaconBlockRoot = root ∧
        lᵢ.st.state.isPayloadVerified gloas root = false ∧
        lᵢ.st.state.onExecutionPayloadEnvelope config checks sources gloas envelope =
          .ok after :=
  (exists_envelope_of_verified_direct x gloas isKnown verified).imp_right
    fun ⟨i, lt, lᵢ, before, envelope, after, mem, rest⟩ =>
      ⟨i, lt, lᵢ, before, envelope, after, (view_subset_viewOf x i v lᵢ before).1 mem, rest⟩

/-- A newly held block passed validation at an earlier step of the run.

The block was in the node's record there, and the validator's state was known. -/
theorem exists_validated_of_blocks_direct
    (x : Framework.RealStsMulticastMultisetLog.Exec
      ((forkChoice config checks sources signed sends).toRsts initial))
    {v : ν} {n : ℕ} {l : Framework.RealStsMulticastMultisetLog.Local _ _ _}
    (isKnown : (x.cfg n).nodes v = some l) {r : Root} {b : BeaconBlock preset fork}
    (found : l.st.state.blocks[r]? = some b) :
    (initial v).blocks[r]? = some b ∨
      ∃ i, i < n ∧ ∃ lᵢ : Framework.RealStsMulticastMultisetLog.Local _ _ _,
        (x.cfg i).nodes v = some lᵢ ∧ ∃ sb post,
        .block sb ∈ lᵢ.st.view ∧ sb.message = b ∧
        SszType.hashTreeRoot sb.message = .ok r ∧
        lᵢ.st.state.validateOnBlock config checks sources sb r = .ok post := by
  rcases start_or_exists_moves x isKnown (R := fun s => s.blocks[r]? = some b) found with
    old | ⟨i, lt, lᵢ, lᵢ', before, -, held, found, time, moved⟩
  · exact .inl old
  have moved : Handles config checks sources time lᵢ.st.view lᵢ.st.state lᵢ'.st.state := moved
  have frames {t : Store preset fork} (h : t.blocks = lᵢ.st.state.blocks)
      (new : t = lᵢ'.st.state) : False := by
    subst t
    exact held (h ▸ found)
  cases moved with
  | tick _ _ h => exact False.elim (frames (Store.onTick_frame h).2.2.1 rfl)
  | blockAttestation _ _ _ _ h =>
    exact False.elim (frames (Store.onAttestation_frame h).2.1 rfl)
  | blockAttesterSlashing _ _ _ _ h =>
    exact False.elim (frames (Store.onAttesterSlashing_frame h).2.1 rfl)
  | attestation _ h => exact False.elim (frames (Store.onAttestation_frame h).2.1 rfl)
  | attesterSlashing _ h =>
    exact False.elim (frames (Store.onAttesterSlashing_frame h).2.1 rfl)
  | payloadAttestation _ h =>
    exact False.elim (frames (Store.onPayloadAttestationMessage_onlyPtcVotes h).frame.2.1 rfl)
  | envelope _ h =>
    exact False.elim (frames (Store.onExecutionPayloadEnvelope_frame h).2.1 rfl)
  | inclusionList _ h =>
    exact False.elim (frames (Store.onInclusionList_frame h).2.1 rfl)
  | @block sb mem blockOk =>
    have bf := found
    rcases Store.onBlock_same_or_insert blockOk with same | ⟨q, hash, fresh, maps, rest⟩
    · exact False.elim (held (same ▸ bf))
    rw [maps, getElem?_insert_root] at bf
    by_cases eq : q = r
    · subst q
      simp only [↓reduceIte, Option.some.injEq] at bf
      right
      refine ⟨i, lt, lᵢ, before, sb, ?_⟩
      unfold Store.onBlock at blockOk
      simp only [hash, Except.mapError, bind, Except.bind,
        Std.TreeMap.contains_eq_isSome_getElem?, fresh, Option.isSome_none,
        Bool.false_eq_true, ↓reduceIte] at blockOk
      unfold Store.addBlock at blockOk
      simp only [bind_ok_iff] at blockOk
      obtain ⟨post, valid, _⟩ := blockOk
      exact ⟨post, mem, bf, hash, valid⟩
    · simp only [eq, ↓reduceIte] at bf
      exact False.elim (held bf)

/-- A newly held block passed validation at an earlier step of the run.

The block was in the validator's view there, and the validator's state was known.

The view is that of the network model: what was delivered to the validator and what it sent. -/
theorem exists_validated_of_blocks_direct_viewOf
    (x : Framework.RealStsMulticastMultisetLog.Exec
      ((forkChoice config checks sources signed sends).toRsts initial))
    {v : ν} {n : ℕ} {l : Framework.RealStsMulticastMultisetLog.Local _ _ _}
    (isKnown : (x.cfg n).nodes v = some l) {r : Root} {b : BeaconBlock preset fork}
    (found : l.st.state.blocks[r]? = some b) :
    (initial v).blocks[r]? = some b ∨
      ∃ i, i < n ∧ ∃ lᵢ : Framework.RealStsMulticastMultisetLog.Local _ _ _,
        (x.cfg i).nodes v = some lᵢ ∧ ∃ sb post,
        .block sb ∈ viewOf (x.cfg i) v ∧ sb.message = b ∧
        SszType.hashTreeRoot sb.message = .ok r ∧
        lᵢ.st.state.validateOnBlock config checks sources sb r = .ok post :=
  (exists_validated_of_blocks_direct x isKnown found).imp_right
    fun ⟨i, lt, lᵢ, before, sb, post, mem, rest⟩ =>
      ⟨i, lt, lᵢ, before, sb, post, (view_subset_viewOf x i v lᵢ before).1 mem, rest⟩

end ForkChoice

end EthLib.Consensus.Models.Network.Direct
