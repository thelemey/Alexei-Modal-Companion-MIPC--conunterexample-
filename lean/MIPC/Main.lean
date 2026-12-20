import MIPC.Proper
import MIPC.Extension
import MIPC.Modal
import MIPC.Refutation
import MIPC.Soundness
import MIPC.Validity

/-! N5 and C1. The hypotheses of Paper.reduce are now discharged. -/
namespace MIPC.Paper

theorem non_derivability : ¬ L F :=
  Model.underivable Model.valid_E Model.Witness.not_valid_F

theorem main : Separation E F := reduce non_derivability modal_separation

theorem no_companion : NoCompanion L := main.none

theorem counterexample : ∃ X : Theory .plain, Monadic X ∧
    (∀ p, base p → X p) ∧ NoCompanion X :=
  ⟨L, plus_monadic E, plus_contains E, no_companion⟩

theorem consistent : ¬ L .bot :=
  fun hb => non_derivability ((plus_monadic E).close (.absurd (.glob hb)))

theorem strict_closure : (∀ p, L p → rho (tau L) p) ∧ rho (tau L) F ∧ ¬ L F :=
  ⟨fun p hp _ _ includes => includes p hp,
   fun Y h includes => modal_separation Y h (includes E (plus_axiom E)),
   non_derivability⟩

theorem rho_not_surjective :
    ¬ (∀ X : Theory .plain, Monadic X → ∃ Y, Normal Y ∧ rho Y = X) := by
  intro onto
  obtain ⟨Y, hy, eq⟩ := onto L (plus_monadic E)
  exact no_companion ⟨Y, hy, fun p => by rw [eq]⟩

/-- The extension is proper, consistent and has no modal companion.
The last conjunct unfolds the definition for direct inspection. -/
theorem result : Monadic L ∧ (∀ p, base p → L p) ∧ (L E ∧ ¬ base E) ∧
    ¬ L .bot ∧ ¬ L F ∧ modalPlus (tr E) (tr F) ∧
    ¬ ∃ Y : Theory .modal, Normal Y ∧ ∀ p, L p ↔ Y (tr p) :=
  ⟨plus_monadic E, proper.1, proper.2, consistent, non_derivability,
    modal_separation, no_companion⟩

end MIPC.Paper
