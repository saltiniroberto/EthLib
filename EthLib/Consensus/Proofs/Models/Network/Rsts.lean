module

public import EthLib.Consensus.Proofs.Models.Network.Model
public import RealStsMulticastMultisetLog.Spec.Protocol

/-!
# A protocol of the network model as a protocol of the rsts framework

Each validator runs the protocol as a node of the framework, and keeps its own record of its view.

The framework is the library `RealStsMulticastMultisetLog` of lean-sts.
-/

@[expose] public section

namespace EthLib.Consensus.Models.Network

/-- The state of a node of the framework that runs a protocol of the network model. -/
structure RstsState (σ μ : Type) where
  /-- The state of the protocol. -/
  state : σ
  /-- The node's own record of its view: the messages that it has received or sent. -/
  view : Set μ

namespace Protocol

variable {ν μ σ κ : Type}

/-- The protocol `P` as a protocol of the framework, with the start states `start`.

A tick does nothing, makes one move that `P` allows, or sends one message that `P` allows.

The node sends the message to every validator.

A delivery adds the message to the node's record of its view. -/
def toRsts (P : Protocol ν μ σ κ) (start : ν → σ) :
    Framework.RealStsMulticastMultisetLog.Protocol ν μ (RstsState σ μ) Empty where
  -- The node starts from its state in `start` at any reading of its clock, and has seen nothing.
  init _ p := ⟨start p, ∅⟩
  step p r s e res :=
    match e with
    | .tick => res = ⟨s, []⟩ ∨ (∃ s', P.Moves p r s.view s.state s' ∧ res = ⟨⟨s', s.view⟩, []⟩) ∨
        -- A message that the node sends enters its own view, as in the network model.
        (∃ m, P.Sends p r s.view s.state m ∧
          res = ⟨⟨s.state, insert m s.view⟩, [.send ⟨m, .all⟩]⟩)
    | .recv m => res = ⟨⟨s.state, insert m.msg s.view⟩, []⟩
    | .custom ev => ev.elim
  total := by
    intro p r s e
    cases e with
    | tick => exact ⟨_, .inl rfl⟩
    | recv m => exact ⟨_, rfl⟩
    | custom ev => exact ev.elim
  -- The protocol has no events of its own.
  enabled _ _ ev := ev.elim
  -- The whole state is on disk, so a restart keeps it.
  persist s := s
  restart _ _ s := s

end Protocol

end EthLib.Consensus.Models.Network
