import Lean.Elab.Command
import Lean.PrettyPrinter
import Lean.Util.CollectAxioms

/-!
# The `#audit` command
-/

namespace NLQCTests

open Lean Elab Command

/-- The axioms an audited declaration may depend on: those of Lean's foundations. -/
def standardAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

/-- `#audit c₁ c₂ …` fails unless every axiom behind each `cᵢ` is one of
`standardAxioms`; on success it prints the signature and the axioms of each `cᵢ`. -/
syntax (name := audit) "#audit" (ppSpace colGt ident)+ : command

/-- The axiom report of `#print axioms` for a sorted list of axioms. -/
def axiomsReport (c : Name) (axs : Array Name) : MessageData :=
  if axs.isEmpty then
    m!"'{c}' does not depend on any axioms"
  else
    m!"'{c}' depends on axioms: {(axs.map MessageData.ofConstName).toList}"

/-- Audit one resolved constant, reporting at `ref`. -/
def auditConst (ref : Syntax) (c : Name) : CommandElabM Unit := do
  let axs := (← collectAxioms c).qsort Name.lt
  let extra := axs.filter (· ∉ standardAxioms)
  if extra.isEmpty then
    logInfoAt ref m!"{MessageData.signature c}\n{axiomsReport c axs}"
  else
    logErrorAt ref m!"'{c}' depends on non-standard axioms \
      {(extra.map MessageData.ofConstName).toList}\n{axiomsReport c axs}"

@[command_elab audit, inherit_doc audit]
def elabAudit : CommandElab
  | `(#audit $ids*) => do
    for id in ids do
      for c in ← liftCoreM <| realizeGlobalConstWithInfos id do
        auditConst id c
  | _ => throwUnsupportedSyntax

end NLQCTests
