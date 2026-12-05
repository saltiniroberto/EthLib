module

public import EthLib.Consensus.Proofs.ForkChoice.RstsDirectStore
public import EthLib.Consensus.Proofs.ForkChoice.BlockAgreement
public import EthLib.Consensus.Proofs.ForkChoice.JustifiedVotes
public import EthLib.Consensus.Proofs.ForkChoice.HonestVotes
public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.ReceiverExits
import EthLib.Consensus.Proofs.ForkChoice.StoreEntries
import all EthLib.Consensus.Proofs.ForkChoice.JustifiedVotes
import all EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.SourceWindowMargin

/-!
# Proofs: the views and messages of honest validators, directly on the runs of the rsts framework

Each theorem here speaks of a validator's store and of its own record of its view.

Some also speak of the messages on the wire.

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

/-! ## Honest validators that run the fork choice and vote, from the anchor store -/

section Honest

variable {config : Config} {checks : SignatureChecks} {sources : BlockSources preset fork}
  {anchorState : BeaconState preset fork} {anchorBlock : BeaconBlock preset fork}
  {assignment : Assignment preset} {genesisTimeMs : UInt64} {anchor : Store preset fork}

/-- A vote of a held block, for a target the store reaches, is a statement of a message on the wire.

The slot of the vote is before the store's current slot. -/
theorem exists_sent_of_votesBelow_direct
    (x : Framework.RealStsMulticastMultisetLog.Exec
      (honestNode config checks sources anchorState anchorBlock assignment genesisTimeMs anchor))
    (anchored : getForkchoiceStore config anchorState anchorBlock = .ok anchor)
    (anchorSlot : anchorBlock.slot = anchorState.slot)
    (slots : 0 < config.SLOT_DURATION_MS) (positive : 0 < preset.SLOTS_PER_EPOCH.toNat)
    (apart : preset.MIN_SEED_LOOKAHEAD.toNat + 2 < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    (delay : preset.InclusionDelayPositive) {w : ValidatorIndex} {k : ℕ}
    {l : Framework.RealStsMulticastMultisetLog.Local _ _ _}
    (isKnown : (x.cfg k).nodes w = some l)
    (absent : l.st.state.blocks[anchorBlock.parentRoot]? = none)
    {root : Root} {vote : ValidatorIndex × AttestationData} {slot : Slot}
    (cast : vote ∈ l.st.state.votesBelow config checks root)
    (target : l.st.state.getCheckpointBlock root vote.2.target.epoch = .ok vote.2.target.root)
    (slotOk : l.st.state.getCurrentSlot config = .ok slot) :
    ∃ m ∈ sentOf (x.cfg k), vote ∈ statements config checks anchorState anchorBlock m ∧
      -- The slot of the vote is before the store's current slot, by the inclusion delay.
      vote.2.slot < slot := by
  have reached := (forwardReachableWith_direct x
    (fun _ => Store.ForwardReachableWith.anchor anchored) k w l isKnown).1
  have reachable := reached.reachable
  obtain ⟨blockRoot, block, parent, advanced, found, below, parentHeld, slotsOk, attestation,
    included, dataEq, indices, indicesOk, member⟩ := cast
  -- The block is not the anchor, whose parent the store does not hold.
  have notAnchor : block ≠ anchorBlock := by
    rintro rfl
    obtain ⟨_, held⟩ := reachable.known_of_blockState parentHeld
    rw [absent] at held
    cases held
  rcases exists_signed_of_blocks_direct x isKnown found with ⟨initial, -⟩ |
      ⟨signed, pre, post, seen, message, -, preHeld, transitioned, -⟩
  · -- The store at the start holds only the anchor block.
    obtain ⟨anchorRoot, -, blocks, -⟩ := getForkchoiceStore_maps anchored
    rw [blocks, Std.TreeMap.getElem?_insert] at initial
    split at initial
    · exact (notAnchor (Option.some.inj initial).symm).elim
    · simp at initial
  rw [parentHeld, Option.some.injEq] at preHeld
  subst preHeld
  obtain ⟨advanced', slotsOk', -, -, blockOk, -⟩ := stateTransition_ok transitioned
  rw [message] at slotsOk' blockOk
  rw [slotsOk, Except.ok.injEq] at slotsOk'
  subst slotsOk'
  -- The block checked the attestation, in a recent epoch and late enough.
  --
  -- It checked the signature on its own state.
  obtain ⟨input, checked, indexed, started, site, indexedOk, valid, recent, epochEq, late⟩ :=
    processBlock_attestation_checked apart blockOk included
  have blockSlot : advanced.slot = block.slot := (processSlots_slot slotsOk).2
  -- The target is the store's walk from the root, at the start of the target epoch.
  have targetCopy := target
  simp only [Store.getCheckpointBlock, bind_ok_iff, mapError_ok_iff, pure, Except.pure,
    Except.ok.injEq] at targetCopy
  obtain ⟨first, firstOk, node, walk, rooted⟩ := targetCopy
  rw [dataEq] at firstOk rooted
  have firstNat := (computeStartSlotAtEpoch_ok_iff.mp firstOk).2
  have firstLe : first.toNat ≤ attestation.data.slot.toNat := by
    rw [firstNat, epochEq]
    simp only [computeEpochAtSlot, UInt64.toNat_div]
    exact Nat.div_mul_le_self _ _
  have delayNat := delay.delay
  have before : first < block.slot := UInt64.lt_iff_toNat_lt.mpr (by
    rw [← blockSlot]
    omega)
  -- The walk from the root passes the block, so the target is the block's walk too.
  obtain ⟨reach, reachWalk, reachRoot⟩ := Store.getAncestor_of_isAncestor found below
  rw [Store.getAncestor_trans (UInt64.le_of_lt before) reachWalk] at walk
  have blockWalk : (·.root) <$> l.st.state.getAncestor
      ⟨blockRoot, reach.payloadStatus⟩ first = .ok attestation.data.target.root := by
    rw [← reachRoot, ← Store.getAncestor_root, walk]
    simp [Functor.map, Except.map, rooted]
  obtain ⟨targetBlock, targetFound, -⟩ := Store.getAncestor_le walk
  rw [rooted] at targetFound
  obtain ⟨base, baseFound, -, -⟩ := reachable.blockStatesFromParents targetFound
  obtain ⟨boundary, boundaryOk, run, keys⟩ := reached.target_run (UInt64.le_of_eq anchorSlot)
    found parentHeld slotsOk firstOk before blockWalk baseFound
  -- The target state reads the same attesters, as the run keeps the committees of the epoch.
  have boundaryLe : first ≤ boundary.slot := by
    unfold lookaheadState at boundaryOk
    split at boundaryOk
    · exact UInt64.le_of_eq (processSlots_slot (mapError_ok_iff.mp boundaryOk)).2.symm
    · simp only [pure, Except.pure, Except.ok.injEq] at boundaryOk
      subst boundaryOk
      exact UInt64.not_lt.mp ‹_›
  have epochNat : (computeEpochAtSlot preset attestation.data.slot).toNat ≤
      (getCurrentEpoch boundary).toNat := by
    rw [← epochEq, getCurrentEpoch_toNat]
    have := UInt64.le_iff_toNat_le.mp boundaryLe
    rw [firstNat] at this
    exact (Nat.le_div_iff_mul_le positive).mpr this
  have recentNat : (getCurrentEpoch advanced).toNat ≤
      (computeEpochAtSlot preset attestation.data.slot).toNat + 1 := by
    rw [← epochEq]
    rcases recent with previous | current
    · rw [previous, getPreviousEpoch_toNat]
      omega
    · rw [current]
      omega
  have epochFits := (computeEpochAtSlot preset attestation.data.slot).toNat_lt
  have attesters := run.getAttestingIndices_eq (attestation := attestation) (by omega)
    (UInt64.le_iff_toNat_le.mpr (by rw [activityFixedEpoch_toNat]; omega)) (by omega)
  have boundaryIndexed : getIndexedAttestation boundary attestation = .ok indexed := by
    rw [← indexedOk]
    simp only [getIndexedAttestation, ← attesters]
  -- The signature checked in the block holds in the target state.
  --
  -- The check reads only the signers' keys, the fork versions and the genesis validators root.
  --
  -- The run from the target state to the block keeps those.
  have frame : Frame advanced checked := (frame_operationsInput started).toFrame.trans site.frame
  obtain ⟨indexed', indexedOk', listed, indexedData, -⟩ :=
    getIndexedAttestation_of_getAttestingIndices (attesters.symm.trans indicesOk)
  have same : indexed' = indexed := Except.ok.inj (indexedOk'.symm.trans boundaryIndexed)
  subst same
  have boundaryValid : isValidIndexedAttestation config checks boundary indexed' = .ok true :=
    isValidIndexedAttestation_of_keys valid (List.prefix_refl _)
      (keys.1.trans frame.pubkeysPrefix) (keys.2.1.symm.trans frame.forkVersions.symm)
      (keys.2.2.symm.trans frame.genesisValidatorsRoot.symm) (fun index inside => by
        rw [listed] at inside
        exact lt_size_of_mem_getActiveValidatorIndices
          (mem_getActiveValidatorIndices_of_getAttestingIndices (attesters.symm.trans indicesOk)
            (by simpa using inside)))
  -- The store reads the attestation in that state, with a valid signature.
  have computed : l.st.state.computeCheckpointState config checks
      attestation.data.target = .ok boundary := by
    unfold Store.computeCheckpointState Store.blockStateAtEpoch
    rw [Store.blockState_ok_iff.mpr baseFound]
    simp only [firstOk, Except.mapError, bind, Except.bind]
    exact boundaryOk
  obtain ⟨withTarget, targetState, stored, read⟩ := Store.exists_storeTargetCheckpointState computed
  obtain ⟨base', first', baseFound', firstOk', targetOk⟩ :=
    targetState_fixedChecks_direct x anchored isKnown stored read
  rw [baseFound, Option.some.injEq] at baseFound'
  rw [firstOk, Except.ok.injEq] at firstOk'
  subst baseFound' firstOk'
  rw [boundaryOk, Except.ok.injEq] at targetOk
  subst targetOk
  -- So the vote is a statement of the block in the sense of the network model.
  have reads : ReadsAttestation config checks l.st.state attestation indexed' :=
    ⟨withTarget, _, stored, read, boundaryIndexed, boundaryValid⟩
  -- The block's message is in the store's view, so it was sent.
  --
  -- The block's message carries the vote, and the block came before the store's slot.
  refine ⟨.block signed, view_subset_sentOf x isKnown seen, .inl ⟨attestation, message ▸ included,
    _, indexed', reachable, reads, ?_, ?_⟩, ?_⟩
  · rw [listed]
    simpa using member
  · rw [dataEq, indexedData]
  · obtain ⟨current, currentOk, blocks, -⟩ :=
      reached.forwardReachable.slots_le_current slots (UInt64.le_of_eq anchorSlot)
    rw [slotOk, Except.ok.injEq] at currentOk
    subst currentOk
    have := UInt64.le_iff_toNat_le.mp (blocks blockRoot block found)
    rw [dataEq]
    exact UInt64.lt_iff_toNat_lt.mpr (by rw [← blockSlot] at this; omega)

/-- One attestation witnesses both the signature and the accepted origin of a latest vote.

The message that carries the signature is in the node's record. -/
theorem exists_signed_origin_of_latestMessages_direct
    (x : Framework.RealStsMulticastMultisetLog.Exec
      (honestNode config checks sources anchorState anchorBlock assignment genesisTimeMs anchor))
    (anchored : getForkchoiceStore config anchorState anchorBlock = .ok anchor)
    {u : ValidatorIndex} {n : ℕ} {l : Framework.RealStsMulticastMultisetLog.Local _ _ _}
    (isKnown : (x.cfg n).nodes u = some l) {v : ValidatorIndex} {message : LatestMessage fork}
    (found : l.st.state.latestMessages[v]? = some message) :
    ∃ attestation : Attestation preset fork, ∃ m ∈ l.st.view,
      message = LatestMessage.ofAttestation attestation ∧
      (v, attestation.data) ∈ statements config checks anchorState anchorBlock m ∧
      l.st.state.VoteOrigin config v attestation := by
  let Origin := fun (view : Set (Message preset fork)) (store : Store preset fork) =>
    ∀ (v : ValidatorIndex) (message : LatestMessage fork),
      store.latestMessages[v]? = some message →
      ∃ a : Attestation preset fork, ∃ m ∈ view,
        message = LatestMessage.ofAttestation a ∧
          (v, a.data) ∈ statements config checks anchorState anchorBlock m ∧
          store.VoteOrigin config v a
  have keep {s t : Store preset fork} {view} (old : Origin view s)
      (messages : t.latestMessages = s.latestMessages)
      (blocks : ∀ {r : Root} {b : BeaconBlock preset fork},
        s.blocks[r]? = some b → t.blocks[r]? = some b)
      (states : ∀ {c : Checkpoint} {st : BeaconState preset fork},
        s.checkpointStates[c]? = some st → t.checkpointStates[c]? = some st)
      (clock : ∀ {slot}, s.getCurrentSlot config = .ok slot →
        ∃ later, t.getCurrentSlot config = .ok later ∧ slot ≤ later) : Origin view t := by
    intro validator latest found
    obtain ⟨a, m, seen, same, signed, origin⟩ := old validator latest (messages ▸ found)
    exact ⟨a, m, seen, same, signed, origin.mono blocks states clock⟩
  have slash {s t : Store preset fork} {view sl} (old : Origin view s)
      (handled : s.onAttesterSlashing config checks sl = .ok t) : Origin view t :=
    keep old (Store.onAttesterSlashing_checkpointStates_latestMessages handled).2
      (fun known => (Store.onAttesterSlashing_frame handled).2.1 ▸ known)
      (fun known => (Store.onAttesterSlashing_checkpointStates_latestMessages handled).1 ▸ known)
      (fun slotOk => ⟨_, slotOk ▸ (Store.onAttesterSlashing_sameClock handled).getCurrentSlot,
        UInt64.le_refl _⟩)
  have attestationStep : ∀ {store after : Store preset fork} {view}
      {a : Attestation preset fork} {fromBlock : Bool},
      Store.Reachable config anchorState anchorBlock store → Origin view store →
      (∃ m ∈ view, attestationStatements (config := config) (checks := checks)
        anchorState anchorBlock a ⊆ statements config checks anchorState anchorBlock m) →
      store.onAttestation config checks a fromBlock = .ok after → Origin view after := by
    intro store after view a fromBlock reachable old ⟨m, seen, carried⟩ handled v message found
    have keepOld {message} (previous : store.latestMessages[v]? = some message) :
        ∃ b, ∃ m ∈ view, message = LatestMessage.ofAttestation b ∧
          (v, b.data) ∈ statements config checks anchorState anchorBlock m ∧
          after.VoteOrigin config v b := by
      obtain ⟨b, m, seen, same, signed, origin⟩ := old v message previous
      exact ⟨b, m, seen, same, signed, origin.mono
        (fun known => (Store.onAttestation_frame handled).2.1 ▸ known)
        (Store.onAttestation_checkpointStates_of_found handled)
        (fun slotOk => ⟨_, slotOk ▸ (Store.onAttestation_sameClock handled).getCurrentSlot,
          UInt64.le_refl _⟩)⟩
    rcases Store.onAttestation_latestMessages_read_cases handled found with previous |
      ⟨same, origin, stored, target, indexed, storing, targetOk, indexedOk, validOk, member⟩
    · exact keepOld previous
    have dataSame : indexed.data = a.data := by
      obtain ⟨indices, indicesOk, _⟩ := getAttestingIndices_of_getIndexedAttestation indexedOk
      obtain ⟨indexed', made, _, dataSame, _⟩ :=
        getIndexedAttestation_of_getAttestingIndices indicesOk
      have same := Except.ok.inj (indexedOk.symm.trans made)
      exact same ▸ dataSame
    refine ⟨a, m, seen, same, carried ?_, origin⟩
    exact ⟨store, indexed, reachable, ⟨stored, target, storing, targetOk, indexedOk, validOk⟩,
      by simpa [indexedStatements, dataSame] using member⟩
  have extend {view view' : Set (Message preset fork)} {s : Store preset fork}
      (origin : Origin view s) (incl : view ⊆ view') : Origin view' s := by
    intro v message found
    obtain ⟨a, m, seen, same, signed, accepted⟩ := origin v message found
    exact ⟨a, m, incl seen, same, signed, accepted⟩
  have holds := state_view_invariant
    (P := honestForkChoice config checks sources anchorState anchorBlock assignment genesisTimeMs)
    (I := fun _ s view => Store.Reachable config anchorState anchorBlock s ∧ Origin view s)
    (fun _ => ⟨Store.Reachable.anchor anchored, fun v message found => by
      obtain ⟨_, _, empty, _⟩ := getForkchoiceStore_fields anchored
      rw [empty] at found
      simp at found⟩)
    (fun _ time view s after ⟨reachable, ih⟩ handles => by
      have handles : Handles config checks sources time view s after := handles
      refine ⟨handles.reachable reachable, ?_⟩
      have states := fun {c : Checkpoint} {st : BeaconState preset fork}
        (known : s.checkpointStates[c]? = some st) => handles.checkpointStates_of_found known
      cases handles with
      | tick timeLe fits ticked =>
        have clockLe : s.timeMs ≤ time.toUInt64 := by
          rw [UInt64.le_iff_toNat_le, Nat.toUInt64, UInt64.toNat_ofNat_of_lt' fits]
          exact timeLe
        exact keep ih (Store.onTick_checkpointStates_latestMessages ticked).2
          (fun known => (Store.onTick_frame ticked).2.2.1 ▸ known) states
          (Store.exists_getCurrentSlot_onTick_ge clockLe ticked)
      | attestation seen handled =>
        exact attestationStep reachable ih ⟨_, seen, fun _ h => h⟩ handled
      | attesterSlashing _ handled => exact slash ih handled
      | block _ blockOk =>
        exact keep ih (Store.onBlock_checkpointStates_latestMessages blockOk).2
          (Store.onBlock_blocks_of_found blockOk) states
          (fun slotOk => ⟨_, slotOk ▸ (Store.onBlock_sameClock blockOk).getCurrentSlot,
            UInt64.le_refl _⟩)
      | blockAttestation seen _ _ carried handled =>
        exact attestationStep reachable ih
          ⟨_, seen, fun _ statement => Or.inl ⟨_, carried, statement⟩⟩ handled
      | blockAttesterSlashing _ _ _ _ handled => exact slash ih handled
      | payloadAttestation _ handled =>
        obtain ⟨_, _, same⟩ := Store.onPayloadAttestationMessage_onlyPtcVotes handled
        rw [same]
        exact keep ih rfl (fun h => h) (fun h => h)
          (fun slotOk => ⟨_, slotOk, UInt64.le_refl _⟩)
      | envelope _ handled =>
        obtain ⟨_, _, same⟩ := Store.onExecutionPayloadEnvelope_changes handled
        rw [same]
        exact keep ih rfl (fun h => h) (fun h => h)
          (fun slotOk => ⟨_, slotOk, UInt64.le_refl _⟩)
      | inclusionList _ handled =>
        obtain ⟨_, _, same⟩ := Store.onInclusionList_ok ‹_› handled
        rw [same]
        exact keep ih rfl (fun h => h) (fun h => h)
          (fun slotOk => ⟨_, slotOk, UInt64.le_refl _⟩))
    (fun _ _ _ _ ⟨reachable, origin⟩ => ⟨reachable, extend origin (Set.subset_insert _ _)⟩)
    x n u l isKnown
  exact holds.1.2 v message found

/-- One attestation witnesses both the signature and the accepted origin of a latest vote.

The message that carries the signature is in the validator's view.

The view is that of the network model: what was delivered to the validator and what it sent. -/
theorem exists_signed_origin_of_latestMessages_direct_viewOf
    (x : Framework.RealStsMulticastMultisetLog.Exec
      (honestNode config checks sources anchorState anchorBlock assignment genesisTimeMs anchor))
    (anchored : getForkchoiceStore config anchorState anchorBlock = .ok anchor)
    {u : ValidatorIndex} {n : ℕ} {l : Framework.RealStsMulticastMultisetLog.Local _ _ _}
    (isKnown : (x.cfg n).nodes u = some l) {v : ValidatorIndex} {message : LatestMessage fork}
    (found : l.st.state.latestMessages[v]? = some message) :
    ∃ attestation : Attestation preset fork, ∃ m ∈ viewOf (x.cfg n) u,
      message = LatestMessage.ofAttestation attestation ∧
      (v, attestation.data) ∈ statements config checks anchorState anchorBlock m ∧
      l.st.state.VoteOrigin config v attestation :=
  let ⟨attestation, m, seen, rest⟩ :=
    exists_signed_origin_of_latestMessages_direct x anchored isKnown found
  ⟨attestation, m, (view_subset_viewOf x n u l isKnown).1 seen, rest⟩

/-- A receiver's head above the parent has a state that the call's source runs on to.

The source is at the checkpoint's epoch.

The caller's and the receiver's stores must agree on their blocks. -/
theorem headRun_of_sourceOnParentChain_direct
    (x : Framework.RealStsMulticastMultisetLog.Exec
      (honestNode config checks sources anchorState anchorBlock assignment genesisTimeMs anchor))
    (anchored : getForkchoiceStore config anchorState anchorBlock = .ok anchor)
    (anchorSlot : anchorBlock.slot = anchorState.slot)
    (positive : 0 < preset.SLOTS_PER_EPOCH.toNat)
    {u w : ValidatorIndex} {n k : ℕ} {l l' : Framework.RealStsMulticastMultisetLog.Local _ _ _}
    (callerKnown : (x.cfg n).nodes u = some l) (receiverKnown : (x.cfg k).nodes w = some l')
    (same : ∀ (r : Root) left right, l.st.state.blocks[r]? = some left →
      l'.st.state.blocks[r]? = some right → left = right)
    {checkpoint : Checkpoint} {source : BeaconState preset fork} {parentRoot : Root}
    {parent : BeaconBlock preset fork}
    (sourceOk : l.st.state.checkpointState checkpoint = .ok source)
    (parentOk : l.st.state.block parentRoot = .ok parent)
    (onChain : SourceOnParentChain l.st.state checkpoint parentRoot parent)
    {head : ForkChoiceNode}
    (descends : l'.st.state.isAncestor head ⟨parentRoot, .pending⟩ = .ok true) :
    ∃ headState, l'.st.state.blockStates[head.root]? = some headState ∧
      RunKept source headState ∧ getCurrentEpoch source = checkpoint.epoch := by
  have callerReached :=
    (reachable_direct x (fun _ => Store.Reachable.anchor anchored) n u l callerKnown).1
  have receiverReached :=
    (reachable_direct x (fun _ => Store.Reachable.anchor anchored) k w l' receiverKnown).1
  have forward := (forwardReachableWith_direct x
    (fun _ => Store.ForwardReachableWith.anchor anchored) k w l' receiverKnown).1
  obtain ⟨parentLow, -, callerRead⟩ := onChain
  have callerParent := Store.block_ok_iff.mp parentOk
  -- The caller's checkpoint block, at or before the first slot of the checkpoint's epoch.
  obtain ⟨boundary, checkpointBlock, boundaryOk, checkpointFound, checkpointLe, -⟩ :=
    Store.isAncestor_of_getCheckpointBlock callerRead
  have boundaryLe : boundary ≤ parent.slot :=
    computeStartSlotAtEpoch_le_of_epoch_le boundaryOk parentLow
  -- The receiver holds the parent as the caller does.
  have receiverParent : l'.st.state.blocks[parentRoot]? = some parent := by
    have read := descends
    simp only [Store.isAncestor, bind_ok_iff] at read
    obtain ⟨held, heldOk, -⟩ := read
    have heldFound := Store.block_ok_iff.mp heldOk
    rw [same _ parent held callerParent heldFound]
    exact heldFound
  obtain ⟨headBlock, headFound, parentLeHead⟩ := Store.slot_le_of_isAncestor receiverParent descends
  -- The receiver's head reads the same checkpoint block.
  have aboveAnchor : anchorBlock.slot ≤ boundary :=
    UInt64.le_trans (callerReached.anchorSlot_le (UInt64.le_of_eq anchorSlot)
      checkpointFound) checkpointLe
  have receiverRead := Store.getCheckpointBlock_of_same_blocks receiverReached same
    boundaryOk aboveAnchor ⟨parent, receiverParent⟩ callerRead
  have headRead := Store.getCheckpointBlock_of_isAncestor receiverParent descends
    boundaryOk boundaryLe receiverRead
  -- The block states of the checkpoint block and of the head.
  obtain ⟨-, receiverCheckpoint, -, receiverCheckpointFound, -, -⟩ :=
    Store.isAncestor_of_getCheckpointBlock headRead
  obtain ⟨base, baseFound, -, -⟩ :=
    receiverReached.blockStatesFromParents receiverCheckpointFound
  obtain ⟨headState, headStateFound, -, -⟩ :=
    receiverReached.blockStatesFromParents headFound
  -- In the receiver's store, the checkpoint block's state runs on to the head's state.
  obtain ⟨boundaryState, boundaryStateOk, run⟩ := forward.relation_of_checkpointPrefix RunKept
    RunKept.refl (fun one two => one.trans two) (fun ok => runKept_stateTransition ok)
    (fun slots bound ok => runKept_of_processSlots_of_stateTransition slots bound ok)
    (UInt64.le_of_eq anchorSlot) headRead headFound boundaryOk
    (UInt64.le_trans boundaryLe parentLeHead) baseFound headStateFound
  -- In the caller's store, the source is the same state processed with the same checks.
  obtain ⟨callerBase, slot, callerBaseFound, slotOk, sourceComputed⟩ :=
    checkpointStates_fixedChecks_direct x anchored callerKnown
      (Store.checkpointState_ok_iff.mp sourceOk)
  rw [boundaryOk, Except.ok.injEq] at slotOk
  subst slot
  have sameBase : callerBase = base :=
    blockStates_eq_direct x anchored rfl rfl callerKnown receiverKnown same callerBaseFound
      baseFound
  subst sameBase
  have sameSource : boundaryState = source :=
    Except.ok.inj (boundaryStateOk.symm.trans sourceComputed)
  subst sameSource
  -- The source is at the first slot of the checkpoint's epoch.
  have baseSlot := callerReached.blockState_slot_eq anchorSlot checkpointFound
    callerBaseFound
  have sourceSlot := lookaheadState_slot (baseSlot ▸ checkpointLe) sourceComputed
  refine ⟨headState, headStateFound, run, ?_⟩
  rw [getCurrentEpoch, sourceSlot]
  exact computeEpochAtSlot_computeStartSlotAtEpoch (UInt64.lt_iff_toNat_lt.mpr positive)
    boundaryOk

/-- Two honest stores agree on an epoch's active validators below a common origin of the epoch.

The first reads the pulled-up state of a head, the second the stored state of a head.

Both heads descend from the origin. -/
theorem active_eq_of_common_origin_direct
    (x : Framework.RealStsMulticastMultisetLog.Exec
      (honestNode config checks sources anchorState anchorBlock assignment genesisTimeMs anchor))
    (anchored : getForkchoiceStore config anchorState anchorBlock = .ok anchor)
    (anchorSlot : anchorBlock.slot = anchorState.slot)
    {u w : ValidatorIndex} {n k : ℕ} {l l' : Framework.RealStsMulticastMultisetLog.Local _ _ _}
    (callerKnown : (x.cfg n).nodes u = some l) (receiverKnown : (x.cfg k).nodes w = some l')
    (same : ∀ (r : Root) left right, l.st.state.blocks[r]? = some left →
      l'.st.state.blocks[r]? = some right → left = right)
    {origin : Root} {originBlock otherOrigin : BeaconBlock preset fork}
    (originKnown : l.st.state.blocks[origin]? = some originBlock)
    (otherKnown : l'.st.state.blocks[origin]? = some otherOrigin)
    {countHead otherHead : Root} {countState otherState : BeaconState preset fork}
    (countRead : l.st.state.getPulledUpHeadState config countHead = .ok countState)
    (otherRead : l'.st.state.blockState otherHead = .ok otherState)
    (countDescends : l.st.state.isAncestor ⟨countHead, .pending⟩ ⟨origin, .pending⟩ = .ok true)
    (otherDescends : l'.st.state.isAncestor ⟨otherHead, .pending⟩ ⟨origin, .pending⟩ = .ok true) :
    getActiveValidatorIndices countState (computeEpochAtSlot preset originBlock.slot) =
      getActiveValidatorIndices otherState (computeEpochAtSlot preset originBlock.slot) := by
  have reached :=
    (reachable_direct x (fun _ => Store.Reachable.anchor anchored) n u l callerKnown).1
  have reachedOther :=
    (reachable_direct x (fun _ => Store.Reachable.anchor anchored) k w l' receiverKnown).1
  have sameOrigin := same origin originBlock otherOrigin originKnown otherKnown
  subst otherOrigin
  obtain ⟨common, commonHeld, anchorCommon, _⟩ := reached.blockStatesFromParents originKnown
  obtain ⟨commonOther, commonOtherHeld, _, _⟩ := reachedOther.blockStatesFromParents otherKnown
  have sameState := blockStates_eq_direct x anchored rfl rfl callerKnown receiverKnown same
    commonHeld commonOtherHeld
  subst commonOther
  have originSlot : common.slot = originBlock.slot := by
    by_cases isAnchor : originBlock = anchorBlock
    · rw [anchorCommon isAnchor, isAnchor, anchorSlot]
    · exact (reached.blockState_header originKnown commonHeld isAnchor).1
  have fixed : computeEpochAtSlot preset originBlock.slot ≤ activityFixedEpoch common := by
    rw [← originSlot]
    exact getCurrentEpoch_le_activityFixedEpoch common
  have count := countRead
  simp only [Store.getPulledUpHeadState, bind_ok_iff] at count
  obtain ⟨raw, rawOk, epoch, epochOk, rest⟩ := count
  obtain ⟨countReached, countWalk, countRoot⟩ :=
    Store.getAncestor_of_isAncestor originKnown countDescends
  have run := reached.runKept_of_getAncestor (UInt64.le_of_eq anchorSlot) countWalk
    (Store.blockState_ok_iff.mp rawOk) (countRoot ▸ commonHeld)
  have pulled : RunKept raw countState := by
    split at rest
    · obtain ⟨first, _, processed⟩ := bind_ok_iff.mp rest
      exact runKept_processSlots (mapError_ok_iff.mp processed)
    · cases Except.ok.inj rest
      exact RunKept.refl _
  obtain ⟨otherReached, otherWalk, otherRoot⟩ :=
    Store.getAncestor_of_isAncestor otherKnown otherDescends
  have otherRun := reachedOther.runKept_of_getAncestor (UInt64.le_of_eq anchorSlot) otherWalk
    (Store.blockState_ok_iff.mp otherRead) (otherRoot ▸ commonOtherHeld)
  exact ((run.trans pulled).active.getActiveValidatorIndices_eq fixed).trans
    (otherRun.active.getActiveValidatorIndices_eq fixed).symm

/-- The caller's head and the receiver's head read the same committees near the parent.

Both heads descend from the parent, whose state both stores hold alike.

Each slot of the range is at most one epoch after the parent.

So the parent state fixes its committees. -/
theorem committee_reads_agree_direct
    (x : Framework.RealStsMulticastMultisetLog.Exec
      (honestNode config checks sources anchorState anchorBlock assignment genesisTimeMs anchor))
    (minLookahead : 1 ≤ preset.MIN_SEED_LOOKAHEAD.toNat)
    (maxLookahead : 1 ≤ preset.MAX_SEED_LOOKAHEAD.toNat)
    (ring : preset.MIN_SEED_LOOKAHEAD.toNat + 3 < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    (anchored : getForkchoiceStore config anchorState anchorBlock = .ok anchor)
    (anchorSlot : anchorBlock.slot = anchorState.slot)
    {u w : ValidatorIndex} {n k : ℕ} {l l' : Framework.RealStsMulticastMultisetLog.Local _ _ _}
    (callerKnown : (x.cfg n).nodes u = some l) (receiverKnown : (x.cfg k).nodes w = some l')
    (agree : ∀ (r : Root) b c, l.st.state.blocks[r]? = some b →
      l'.st.state.blocks[r]? = some c → b = c)
    {callerHead receiverHead parentRoot : Root} {parent : BeaconBlock preset fork}
    (callerParent : l.st.state.blocks[parentRoot]? = some parent)
    (receiverParent : l'.st.state.blocks[parentRoot]? = some parent)
    (callerDescends : l.st.state.isAncestor ⟨callerHead, .pending⟩
      ⟨parentRoot, .pending⟩ = .ok true)
    (receiverDescends : l'.st.state.isAncestor ⟨receiverHead, .pending⟩
      ⟨parentRoot, .pending⟩ = .ok true)
    {callerCurrent receiverCurrent : Slot}
    (callerCurrentOk : l.st.state.getCurrentSlot config = .ok callerCurrent)
    (receiverCurrentOk : l'.st.state.getCurrentSlot config = .ok receiverCurrent)
    (callerNear : (computeEpochAtSlot preset callerCurrent).toNat ≤
      (computeEpochAtSlot preset parent.slot).toNat + 2)
    (receiverNear : (computeEpochAtSlot preset receiverCurrent).toNat ≤
      (computeEpochAtSlot preset parent.slot).toNat + 2)
    {first last : Slot} (above : parent.slot ≤ first)
    (lastNear : (computeEpochAtSlot preset last).toNat ≤
      (computeEpochAtSlot preset parent.slot).toNat + 1) :
    l'.st.state.getCommitteesBetweenSlots receiverHead first last =
      l.st.state.getCommitteesBetweenSlots callerHead first last := by
  have callerReached :=
    (reachable_direct x (fun _ => Store.Reachable.anchor anchored) n u l callerKnown).1
  have receiverReached :=
    (reachable_direct x (fun _ => Store.Reachable.anchor anchored) k w l' receiverKnown).1
  have callerForward :=
    (forwardReachable_direct x (fun _ => Store.ForwardReachable.anchor anchored) n u l
      callerKnown).1
  have receiverForward :=
    (forwardReachable_direct x (fun _ => Store.ForwardReachable.anchor anchored) k w l'
      receiverKnown).1
  -- Both stores hold one parent state, and a state for each head.
  obtain ⟨callerParentState, callerParentFound, -⟩ :=
    callerReached.blockStatesFromParents callerParent
  obtain ⟨receiverParentState, receiverParentFound, -⟩ :=
    receiverReached.blockStatesFromParents receiverParent
  have sameParent := blockStates_eq_direct x anchored rfl rfl callerKnown receiverKnown agree
    callerParentFound receiverParentFound
  subst sameParent
  obtain ⟨callerBlock, callerFound, -⟩ := Store.slot_le_of_isAncestor callerParent callerDescends
  obtain ⟨receiverBlock, receiverFound, -⟩ :=
    Store.slot_le_of_isAncestor receiverParent receiverDescends
  obtain ⟨callerState, callerStateFound, -⟩ :=
    callerReached.blockStatesFromParents callerFound
  obtain ⟨receiverState, receiverStateFound, -⟩ :=
    receiverReached.blockStatesFromParents receiverFound
  -- Each head state is at or before its store's current slot.
  have epochOf : ∀ (s : BeaconState preset fork) (current : Slot), s.slot ≤ current →
      (getCurrentEpoch s).toNat ≤ (computeEpochAtSlot preset current).toNat := by
    intro s current le
    exact epoch_le_of_slot_le _ _ (UInt64.le_iff_toNat_le.mp le)
  have callerEpoch := epochOf _ _ (callerForward.slot_le_of_blockState_of_getCurrentSlot
    callerStateFound callerCurrentOk)
  have receiverEpoch := epochOf _ _
    (receiverForward.slot_le_of_blockState_of_getCurrentSlot receiverStateFound
      receiverCurrentOk)
  refine Store.getCommitteesBetweenSlots_congr (Store.blockState_ok_iff.mpr callerStateFound)
    (Store.blockState_ok_iff.mpr receiverStateFound) fun slot low high => ?_
  have parentSlot := epoch_le_of_slot_le (preset := preset) parent.slot slot
    (UInt64.le_iff_toNat_le.mp (UInt64.le_trans above low))
  have slotLast := epoch_le_of_slot_le (preset := preset) slot last (UInt64.le_iff_toNat_le.mp high)
  exact committeesKept_of_parentState callerReached receiverReached
    (UInt64.le_of_eq anchorSlot) maxLookahead callerParent receiverParent
    callerParentFound receiverParentFound callerDescends receiverDescends callerStateFound
    receiverStateFound (by omega) minLookahead (by omega) (by omega)

/-- A latest vote of a store has a signed origin in the node's record, before the store's slot. -/
theorem signed_origin_before_slot_direct
    (x : Framework.RealStsMulticastMultisetLog.Exec
      (honestNode config checks sources anchorState anchorBlock assignment genesisTimeMs anchor))
    (anchored : getForkchoiceStore config anchorState anchorBlock = .ok anchor)
    {u : ValidatorIndex} {n : ℕ} {l : Framework.RealStsMulticastMultisetLog.Local _ _ _}
    (callerKnown : (x.cfg n).nodes u = some l) {v : ValidatorIndex}
    {message : LatestMessage fork} {slot : Slot}
    (latest : l.st.state.latestMessages[v]? = some message)
    (slotOk : l.st.state.getCurrentSlot config = .ok slot) :
    ∃ attestation : Attestation preset fork, ∃ m ∈ l.st.view,
      message = LatestMessage.ofAttestation attestation ∧
      (v, attestation.data) ∈ statements config checks anchorState anchorBlock m ∧
      l.st.state.VoteOrigin config v attestation ∧ attestation.data.slot < slot := by
  obtain ⟨attestation, m, seen, same, signed, origin⟩ :=
    exists_signed_origin_of_latestMessages_direct x anchored callerKnown latest
  obtain ⟨current, currentOk, past⟩ := origin.past
  rw [slotOk, Except.ok.injEq] at currentOk
  subst currentOk
  exact ⟨attestation, m, seen, same, signed, origin, past⟩

/-- A latest vote of a store has a signed origin in the validator's view, before the store's slot.

The view is that of the network model: what was delivered to the validator and what it sent. -/
theorem signed_origin_before_slot_direct_viewOf
    (x : Framework.RealStsMulticastMultisetLog.Exec
      (honestNode config checks sources anchorState anchorBlock assignment genesisTimeMs anchor))
    (anchored : getForkchoiceStore config anchorState anchorBlock = .ok anchor)
    {u : ValidatorIndex} {n : ℕ} {l : Framework.RealStsMulticastMultisetLog.Local _ _ _}
    (callerKnown : (x.cfg n).nodes u = some l) {v : ValidatorIndex}
    {message : LatestMessage fork} {slot : Slot}
    (latest : l.st.state.latestMessages[v]? = some message)
    (slotOk : l.st.state.getCurrentSlot config = .ok slot) :
    ∃ attestation : Attestation preset fork, ∃ m ∈ viewOf (x.cfg n) u,
      message = LatestMessage.ofAttestation attestation ∧
      (v, attestation.data) ∈ statements config checks anchorState anchorBlock m ∧
      l.st.state.VoteOrigin config v attestation ∧ attestation.data.slot < slot :=
  let ⟨attestation, m, seen, rest⟩ :=
    signed_origin_before_slot_direct x anchored callerKnown latest slotOk
  ⟨attestation, m, (view_subset_viewOf x n u l callerKnown).1 seen, rest⟩

end Honest

end EthLib.Consensus.Models.Network.Direct
