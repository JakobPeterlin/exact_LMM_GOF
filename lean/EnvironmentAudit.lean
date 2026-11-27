import Lean
import ResidualProcesses

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let names ← env.constants.foldM (init := #[]) fun acc n _ => do
    let some m ← findModuleOf? n | return acc
    if (`ResidualProcesses).isPrefixOf m then
      return acc.push n
    return acc
  if names.isEmpty then throwError "Empty project declaration inventory"
  for n in names do
    let axioms ← Lean.collectAxioms n
    let bad := axioms.filter fun a =>
      a != ``propext && a != ``Classical.choice && a != ``Quot.sound
    unless bad.isEmpty do
      throwError "Unapproved axioms in {n}: {bad}"
  logInfo m!"Environment axiom audit passed for {names.size} project declarations."
