import Lean
import MIPC

open Lean MIPC MIPC.Paper

example : tr (.ex u) = Form.dia (.box (.atom .u)) := rfl
example : tr (.all u) = Form.box (.all (.box (.atom .u))) := rfl
example : withW E = Form.box (.imp (.conj (tr H) (withW G)) (tr S)) := rfl
example : ¬ Model.Valid F := Model.Witness.not_valid_F
example : Model.Valid E := Model.valid_E
example : modalPlus (tr E) (tr F) := modal_separation
example : Monadic Model.Valid := Model.valid_monadic
example : Monadic L := plus_monadic E
example : L E ∧ ¬ base E := proper.2
example : ¬ L F := non_derivability
example : Separation E F := MIPC.Paper.main
example : ¬ ∃ Y : Theory .modal, Normal Y ∧ ∀ p, L p ↔ Y (tr p) := no_companion

-- Check the transitive dependencies of every theorem and axiom in the project namespace.
run_cmd do
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  let env ← getEnv
  let mut count := 0
  for (name, info) in env.constants.toList do
    if (`MIPC).isPrefixOf name && (info.isTheorem || info.isAxiom) then
      count := count + 1
      for ax in ← collectAxioms name do
        unless allowed.contains ax do
          throwError "Unexpected axiom {ax} in {name}"
  if count == 0 then throwError "Missing MIPC theorems and axioms"
  logInfo m!"Audited {count} MIPC theorems and axioms"

#print axioms MIPC.Paper.reduce
#print axioms MIPC.Model.Witness.not_valid_F

#print axioms MIPC.Paper.modal_solution
#print axioms MIPC.Paper.modal_separation

#print axioms MIPC.Model.admissible
#print axioms MIPC.Model.valid_monadic

#print axioms MIPC.Model.Ctx.limit_gap
#print axioms MIPC.Model.Ctx.finite_D
#print axioms MIPC.Model.Ctx.limit_D

#print axioms MIPC.Model.valid_E
#print axioms MIPC.Paper.non_derivability
#print axioms MIPC.Paper.main
#print axioms MIPC.Paper.no_companion
#print axioms MIPC.Paper.counterexample
#print axioms MIPC.Paper.strict_closure
#print axioms MIPC.Paper.rho_not_surjective

#print axioms MIPC.plus_monadic
#print axioms MIPC.Model.Witness.alternation
#print axioms MIPC.Model.Witness.not_stable_TW
#print axioms MIPC.Paper.proper
#print axioms MIPC.Paper.result
