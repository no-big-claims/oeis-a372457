import Proofs.A372457R2H2
import Lean

open Lean Meta in
run_cmd do
  let env ← getEnv
  let some solInfo := env.find? ``OMA.solution_oeis_a372457_R2_H2
    | throwError "Missing OMA.solution_oeis_a372457_R2_H2"
  let ok ← Elab.Command.liftTermElabM <| Meta.isDefEq solInfo.type (mkConst ``OMA.R_oeis_a372457_R2.H2)
  unless ok do
    throwError "Type mismatch against OMA.R_oeis_a372457_R2.H2"
  let axs ← collectAxioms ``OMA.solution_oeis_a372457_R2_H2
  for ax in axs do
    unless [`propext, `Classical.choice, `Quot.sound].contains ax do
      throwError "Forbidden axiom {ax}"
  logInfo m!"Statement guard: OK (definitionally equal to OMA.R_oeis_a372457_R2.H2)"

#print axioms OMA.solution_oeis_a372457_R2_H2
