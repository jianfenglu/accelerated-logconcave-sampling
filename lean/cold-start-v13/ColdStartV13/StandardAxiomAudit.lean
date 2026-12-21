import Lean.Elab.Command
import Lean.Util.CollectAxioms

namespace ColdStartV13.StandardAxiomAudit

open Lean Elab Command

/-- Fail the build if a declaration depends on any nonstandard axiom.
In particular this rejects `sorryAx` reached through an imported proof. -/
elab "#assert_standard_axioms " decl:ident : command => do
  let name ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo decl
  let axioms ← collectAxioms name
  let forbidden := axioms.filter fun ax =>
    ax != ``propext && ax != ``Classical.choice && ax != ``Quot.sound
  unless forbidden.isEmpty do
    throwErrorAt decl m!"{name} depends on unapproved axioms: {forbidden.toList}"

end ColdStartV13.StandardAxiomAudit
