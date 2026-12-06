module

public import EthLib.Consensus.Proofs.ForkChoice.RstsDirectTime
public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.HonestHeads

/-!
# Proofs: the gossiped messages, the admission of blocks and a cap, on runs of the rsts framework

A block or a payload envelope that an honest validator holds is relayed to the others.

The holder's step and the receiver's step are read at their real times, not on their clocks.

A validator whose state is read at a step is honest there when its state is known there.

A tick of a validator puts on the wire only a message of its own, sent to all.
-/

@[expose] public section

namespace EthLib.Consensus.Models.Network.Direct

open Base Uint64 Models Serialization.Ssz

variable {preset : Preset} {fork : Fork}

variable {config : Config} {checks : SignatureChecks} {sources : BlockSources preset fork}
  {anchorState : BeaconState preset fork} {anchorBlock : BeaconBlock preset fork}
  {assignment : Assignment preset} {genesisTimeMs : UInt64} {anchor : Store preset fork}

/-! ## The messages that honest validators relay -/

/-- A message of the fork choice that is a block or, from Gloas, a payload envelope. -/
def IsBlockOrEnvelope : Message preset fork → Prop
  | .block _ => True
  | .envelope _ _ => True
  | _ => False

/-! ## The admission of delivered blocks -/

/-- Validated delivered blocks pass the receiver's remaining block-handler checks.

The holder's step and the receiver's step are read at their real times, a delay apart.

Success of the remaining block handler is assumed.

The votes and slashings that the block carries are separate moves and need not succeed. -/
def BlocksAdmitted
    (x : Framework.RealStsMulticastMultisetLog.Exec
      (honestNode config checks sources anchorState anchorBlock assignment genesisTimeMs anchor))
    (GST Δ last : ℕ) : Prop :=
  ∀ v u n k lv lu tu, (x.cfg n).nodes v = some lv → (x.cfg k).nodes u = some lu →
    -- The receiver's own clock reads at most the time at its step.
    (x.cfg k).clock u = some tu → tu ≤ last → ∀ signedBlock blockRoot state,
    .block signedBlock ∈ lv.st.view →
    lv.st.state.blocks[blockRoot]? = some signedBlock.message →
    max (x.stamp (n + 1)) (GST : ℝ) + (Δ : ℝ) ≤ x.stamp (k + 1) →
    UpToDate config checks sources tu lu.st.view lu.st.state →
    SszType.hashTreeRoot signedBlock.message = .ok blockRoot →
    lu.st.state.validateOnBlock config checks sources signedBlock blockRoot = .ok state →
    ∃ after, lu.st.state.onBlock config checks sources signedBlock = .ok after

/-! ## A cap on the weights of the weak-head test -/

/-- Honest justified states up to a time bound each weight of the weak-head test by `cap`.

The states are read by stores at steps where their own clocks read at most the time.

It is an assumption on the run, and a cap at least the supply of ether satisfies it. -/
def CheckpointHeadWeightCeiling
    (x : Framework.RealStsMulticastMultisetLog.Exec
      (honestNode config checks sources anchorState anchorBlock assignment genesisTimeMs anchor))
    (cap last : ℕ) : Prop :=
  ∀ w k l t (state : BeaconState preset fork), (x.cfg k).nodes w = some l →
    (x.cfg k).clock w = some t → t ≤ last →
    l.st.state.checkpointState l.st.state.justifiedCheckpoint = .ok state →
    l.st.state.HeadWeightAtMost cap state

/-! ## The message of a tick on the wire -/

section Generic

variable {ν μ σ κ : Type} [DecidableEq ν] [DecidableEq μ] {P : Protocol ν μ σ κ} {start : ν → σ}

open Framework.RealStsMulticastMultisetLog in
/-- An envelope that a tick of a validator puts on the wire is its message, signed by it, to all. -/
theorem sign_mem_of_tick (x : Exec (P.toRsts start)) {n : ℕ} {v : ν}
    (tick : x.lbl n = .tick v) {e : Envelope ν μ}
    (fresh : e ∈ (x.cfg (n + 1)).sent - (x.cfg n).sent) :
    (⟨e.msg, .all⟩ : Addressed ν μ).sign v ∈ (x.cfg (n + 1)).sent - (x.cfg n).sent := by
  rcases sent_of_tick (x.step n) tick with same | ⟨m, added⟩
  · rw [same, tsub_self] at fresh
    exact absurd fresh (Multiset.notMem_zero e)
  · have single : (x.cfg (n + 1)).sent - (x.cfg n).sent =
        {(⟨m, .all⟩ : Addressed ν μ).sign v} := by
      rw [added]
      exact (Multiset.eq_sub_of_add_eq (s := {(⟨m, .all⟩ : Addressed ν μ).sign v}) rfl).symm
    rw [single, Multiset.mem_singleton] at fresh ⊢
    subst fresh
    rfl

end Generic

end EthLib.Consensus.Models.Network.Direct
