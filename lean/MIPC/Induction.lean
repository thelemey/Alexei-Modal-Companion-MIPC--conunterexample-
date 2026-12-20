import MIPC.Shape

/-! N3. The descending induction in §5 and its transfer to the limit. -/
namespace MIPC.Model
open World Paper

variable {V : Val} {w : World} {n : Nat}
def Earlier (P : Region) (n : Nat) := ∀ j < n, entire P (.num j)

/-- Inspect the current layer. All other Q-successors lie in earlier layers. -/
theorem split_num {P : Region} (hw : layer w = .num n)
    (past : Earlier P n) (here : entire P (.num n)) : every P w := by
  intro z e
  unfold Q at e
  rw [hw] at e
  cases ez : layer z with
  | num j =>
    rw [ez] at e
    have le : j ≤ n := e
    rcases Nat.eq_or_lt_of_le le with eq|lt
    · exact here z (by rw [ez, eq])
    · exact past j lt z ez
  | lim | bottom => simp [ez, Up] at e

theorem three {P : Region} (hr : P (r n)) (ha : P (a n)) (hc : P (c n)) :
    entire P (.num n) := by
  intro z e
  cases z <;> simp [layer] at e <;> subst n <;> assumption

theorem descend (P : Region)
    (step : ∀ k, Ctx V (r k) → Earlier P k → entire P (.num k)) :
    ∀ k, Ctx V (r k) → entire P (.num k) := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro h
    apply step k h
    intro j lt
    exact ih j lt (h.up (show Q (r k) (r j) from Nat.le_of_lt lt))

theorem matrix_of_A (ha : eval V A w) : eval V matrix w :=
  And.intro (Or.inl ha.1) (Or.inl ha.2)

namespace Ctx
theorem lower_here (h : Ctx V w) (j : eval V J w)
    (db : arrow (eval V D) (eval V b) w) : eval V T w :=
  (h.bounds w (.refl w)).1 w (.self w) (And.intro j db)

theorem upper_here (h : Ctx V w) (t : eval V T w)
    (bd : arrow (eval V b) (eval V D) w) : eval V J w :=
  (h.bounds w (.refl w)).2 w (.self w) (And.intro t bd)

theorem prior_T (h : Ctx V w) (d : eval V D w) (bw : eval V b w) : eval V T w := by
  apply h.lower_here
  · intro y q
    exact Or.inr (every.up d q)
  · exact fun _ e _ => (admissible h.allowed b).mono e bw

theorem missing_u (h : Ctx V (r n)) (past : Earlier (eval V D) n)
    (nd : ¬ eval V D (r n)) (nu : ¬ eval V u (r n)) : eval V matrix (r n) := by
  have vr := h.colours.resolve_left nu
  have ha : Ctx V (a n) := h.up (sameQ rfl)
  have hc : Ctx V (c n) := h.up (sameQ rfl)
  have j : eval V J (a n) := by
    refine split_num (P := fun y => eval V v y ∨ eval V D y) (n := n) rfl ?_ ?_
    · exact fun k lt y ey => Or.inr (past k lt y ey)
    · exact three (Or.inl vr) (Or.inl ha.at_a.2) (Or.inl hc.at_c.2)
  have ta : eval V T (a n) := by
    apply ha.lower_here j
    intro y e dy
    cases e with
    | self => exact (nd (every.up dy (sameQ rfl))).elim
    | early g => exact ha.early_b g
  refine And.intro (Or.inr ?_) (Or.inl vr)
  intro z e az
  cases e with
  | self => exact (nu az.1).elim
  | branch => exact ta
  | early g =>
    exact (h.up (R.early g).toQ).prior_T (past _ g _ rfl) (h.early_b g)

theorem missing_v (h : Ctx V (r n)) (past : Earlier (eval V D) n)
    (nd : ¬ eval V D (r n)) (nv : ¬ eval V v (r n)) : eval V matrix (r n) := by
  have ur := h.colours.resolve_right nv
  have ha : Ctx V (a n) := h.up (sameQ rfl)
  have nb := h.gap (fun aa => nv aa.2)
  have nt : ¬ eval V T (a n) := by
    intro ta
    have j : eval V J (a n) := by
      apply ha.upper_here ta
      intro y e by'
      cases e with
      | self => exact (nb by').elim
      | early g => exact past _ g _ rfl
    exact Or.elim (j (r n) (sameQ rfl)) nv nd
  refine And.intro (Or.inl ur) (Or.inr ?_)
  intro z e p
  cases e with
  | self => exact (nv p.1.2).elim
  | branch => exact (nt p.2).elim
  | early g => exact h.early_b g

theorem D_step (k) (h : Ctx V (r k)) (past : Earlier (eval V D) k) :
    entire (eval V D) (.num k) := by
  have mr : eval V matrix (r k) := by
    by_cases d : eval V D (r k)
    · exact d _ (.refl _)
    by_cases hu : eval V u (r k)
    · by_cases hv : eval V v (r k)
      · exact matrix_of_A (And.intro hu hv)
      · exact h.missing_v past d hv
    · exact h.missing_u past d hu
  have ha : Ctx V (a k) := h.up (sameQ rfl)
  have hc : Ctx V (c k) := h.up (sameQ rfl)
  intro z ez
  apply split_num (P := eval V matrix) ez
  · exact fun j lt y ey => past j lt y ey y (.refl y)
  · exact three mr (matrix_of_A ha.at_a) (matrix_of_A hc.at_c)

theorem finite_D (k) (h : Ctx V (r k)) : entire (eval V D) (.num k) :=
  descend _ D_step k h

theorem limit_D (h : Ctx V w) (low : Up (layer w) .lim) : entire (eval V D) .lim := by
  apply (admissible h.allowed D).tail.limit
  intro j
  exact finite_D j (h.up (Up.trans low (show Up .lim (.num j) from trivial)))

end Ctx
end MIPC.Model
