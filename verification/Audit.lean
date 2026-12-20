import Capybara
import Lean.Util.CollectAxioms

open Lean in
run_cmd do
  let env ← getEnv
  let mut count : Nat := 0
  for (name, info) in env.constants do
    unless Name.isPrefixOf `LeanEconometrics name || Name.isPrefixOf `Capybara name do continue
    if info.isAxiom then throwError "Unexpected axiom {name}"
    unless info.isTheorem do continue
    for axiomName in ← collectAxioms name do
      unless #[`propext, `Classical.choice, `Quot.sound].contains axiomName do
        throwError "{name} uses unexpected axiom {axiomName}"
    count := count + 1
  if count == 0 then throwError "No project theorems found"
  logInfo m!"Checked axiom dependencies of {count} theorem declarations."

private def fixture : Capybara.Result :=
  ⟨"x", "x", "ok", [10, 8], ["assumed"], [0], [0], some (1, 2), some (0, 1),
    some (-1, 2), some (1, 3)⟩

example : fixture.valid = true ∧
    { fixture with flow := [8, 10] }.valid = false ∧
    { fixture with references := [1] }.valid = false ∧
    { fixture with pValue := some (3, 2) }.valid = false ∧
    { fixture with se := some (-1, 2) }.valid = false ∧
    { fixture with low := some (1, 2) }.valid = false := by decide +kernel
