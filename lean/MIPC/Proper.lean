import MIPC.Refutation
import MIPC.Soundness
import MIPC.Shape
import MIPC.Extension

/-! §7. A second interpretation on the same frame keeps persistence but drops (1).
The modal witness becomes available, separating the axiom E from the base logic. -/
namespace MIPC.Model
open World Paper

def Full (V : Val) := ∀ p, Persistent (V p)

theorem full_eval {V} (h : Full V) (p : I) : Persistent (eval V p) := by
  induction p with
  | atom x => exact h x
  | bot => exact fun _ _ _ a => a
  | conj p q hp hq => exact fun _ _ r a => And.intro (hp r a.1) (hq r a.2)
  | disj p q hp hq =>
    exact fun _ _ r a => Or.elim a (fun x => .inl (hp r x)) (fun x => .inr (hq r x))
  | imp p q _ _ => exact fun _ _ r a z e => a z (r.trans e)
  | all p _ => exact fun _ _ r a z e => a z (r.toQ.trans e)
  | extra p hp => exact fun _ _ r a => some_up hp r.toQ a

theorem full_monadic : Monadic (TheoryOf Full) :=
  sound Full (fun _ h => full_eval h) (fun _ h σ x => full_eval h (σ x))

namespace Witness

/-- W on open inputs, with the S5 box interpreted on one layer. -/
def TW (x : World) := ∀ y, R x y → blue y ∨ entire (lit .minus) (layer y)
def freeV : Val
  | .t => TW
  | p => V p

theorem free_full : Full freeV := by
  intro p
  cases p with
  | t => exact fun _ _ r h z e => h z (r.trans e)
  | u => exact (allowed .u).mono
  | v => exact (allowed .v).mono
  | b => exact (allowed .b).mono
  | s => exact (allowed .s).mono
  | other k => exact (allowed (.other k)).mono

theorem lower_full (x) : eval freeV lower x := by
  intro y _ h z yz
  by_cases dz : eval freeV D z
  · exact Or.inl (h.2 z yz dz)
  · apply Or.inr
    intro w ew
    have q : Q y w := yz.toQ.trans (sameQ ew.symm)
    exact Or.elim (h.1 w q) id (fun dw => (dz (every.up dw (sameQ ew))).elim)

theorem upper_full (x) : eval freeV upper x := by
  intro y _ h z yz
  obtain ⟨p, yp, ep⟩ := reach yz
  rcases h.1 p yp with bp | allv
  · exact Or.inr (every.up (h.2 p yp bp) (sameQ ep))
  · exact Or.inl (allv z ep.symm)

theorem satisfies_G (x) : eval freeV G x :=
  fun y _ => And.intro (lower_full y) (upper_full y)

theorem fails_E : ¬ eval freeV E xc := by
  intro he
  have hh : eval freeV H xc := holds_H xc
  have hs : every high xc := he xc (.self _) (And.intro hh (satisfies_G xc))
  exact hs.here rfl

theorem not_base_E : ¬ base E := fun he => fails_E (he _ full_monadic freeV free_full xc)

/-- The witness has two different subsequential values in the a-column. -/
theorem alternation (n) : TW (a n) ↔ parity n = .plus := by
  constructor
  · intro h
    rcases h (a n) (.self _) with impossible | allv
    · exact False.elim impossible
    have hn : some (parity n) ≠ some Side.minus := allv (r n) rfl
    cases e : parity n <;> simp [e] at *
  · intro h y rxy
    cases rxy with
    | self =>
      right
      intro w hw
      cases w <;> simp [layer] at hw
      · subst n; simp [lit, mark, h]
      · simp [lit, mark]
      · simp [lit, mark]
    | early => exact Or.inl trivial

theorem not_stable_TW : ¬ Stable TW := by
  rintro ⟨N,h⟩
  obtain ⟨m,hm,em⟩ := parity_large .plus N
  obtain ⟨n,hn,en⟩ := parity_large .minus N
  have alTrue := (h m hm).1.mp ((alternation m).mpr em)
  have both := (alternation n).mp ((h n hn).1.mpr alTrue)
  rw [en] at both
  contradiction

end Witness
end MIPC.Model

namespace MIPC.Paper

theorem proper : (∀ p, base p → L p) ∧ L E ∧ ¬ base E :=
  ⟨plus_contains E, plus_axiom E, Model.Witness.not_base_E⟩

end MIPC.Paper
