module

public import EthLib.Consensus.Proofs.ForkChoice.HonestConfirmations
public import EthLib.Consensus.Proofs.Models.Network.Rsts

/-!
# Proofs: honest validators of the fork choice as nodes of the rsts framework

Two protocols of honest validators become protocols of the framework, by the same construction.

One runs the fork choice and votes, and the other also runs the fast confirmation rule.
-/

@[expose] public section

namespace EthLib.Consensus.Models.Network

open Base

/-- The classical decision procedure for the equality of messages of the fork choice.

The messages have no other one, and the runs of the framework ask for one.

It is declared once, so that every statement over those runs uses the same procedure. -/
noncomputable instance (preset : Preset) (fork : Fork) : DecidableEq (Message preset fork) :=
  Classical.decEq _

variable {preset : Preset} {fork : Fork}

/-- Honest validators that run the fork choice and vote, as a protocol of the framework.

Every validator starts from the store `anchor`. -/
abbrev honestNode (config : Config) (checks : SignatureChecks)
    (sources : BlockSources preset fork) (anchorState : BeaconState preset fork)
    (anchorBlock : BeaconBlock preset fork) (assignment : Assignment preset)
    (genesisTimeMs : UInt64) (anchor : Store preset fork) :
    Framework.RealStsMulticastMultisetLog.Protocol ValidatorIndex (Message preset fork)
      (RstsState (Store preset fork) (Message preset fork)) Empty :=
  (honestForkChoice config checks sources anchorState anchorBlock assignment
    genesisTimeMs).toRsts fun _ => anchor

/-- Honest validators that also run the fast confirmation rule, as a protocol of the framework.

Each validator starts from its state in `start`. -/
abbrev confirmingNode (config : Config) (checks : SignatureChecks)
    (sources : BlockSources preset fork) (genesisTimeMs : UInt64)
    (anchorState : BeaconState preset fork) (anchorBlock : BeaconBlock preset fork)
    (assignment : Assignment preset) (start : ValidatorIndex → ConfirmingState preset fork) :
    Framework.RealStsMulticastMultisetLog.Protocol ValidatorIndex (Message preset fork)
      (RstsState (ConfirmingState preset fork) (Message preset fork)) Empty :=
  (honestConfirming config checks sources genesisTimeMs anchorState anchorBlock
    assignment).toRsts start

end EthLib.Consensus.Models.Network
