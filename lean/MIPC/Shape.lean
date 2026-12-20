import MIPC.Stability

/-! N2. Only r-points can lack a colour above the bottom.
The other points in their cones force a unique location for A without b. -/
namespace MIPC.Model
open World Paper
variable {V : Val} {w y : World} {n : Nat} {i : Side}

theorem every.up {P : Region} (p : every P w) (e : Q w y) : every P y :=
  fun _ q => p _ (e.trans q)

theorem sameQ (e : layer w = layer y) : Q w y := by
  unfold Q; rw [e]; exact Up.refl _

theorem guard_up {q : I} (h : eval V (K q) w) (e : Q w y) : eval V (K q) y :=
  And.intro (every.up h.1 e) (every.up h.2 e)

structure Ctx (V : Val) (w : World) : Prop where
  allowed : Allowed V
  holds : eval V H w
  bounds : eval V G w

namespace Ctx

theorem up (h : Ctx V w) (e : Q w y) : Ctx V y := by
  have hb : someHere (eval V b) w := h.holds.1
  exact ⟨h.allowed, And.intro (some_up (admissible h.allowed b).mono e hb)
    (And.intro (every.up h.holds.2.1 e)
      (And.intro (guard_up h.holds.2.2.1 e) (guard_up h.holds.2.2.2 e))),
    every.up h.bounds e⟩

theorem inv (h : Ctx V w) : eval V invariant w := h.holds.2.1 w (.refl w)
theorem colours (h : Ctx V w) : eval V u w ∨ eval V v w := h.inv.1

theorem forceA (h : Ctx V w) (p : arrow (eval V A) (eval V b) w) : eval V A w :=
  h.inv.2 w (.self w) p

theorem early_b (h : Ctx V w) {j} (e : Early w j) : eval V b (c j) := by
  obtain ⟨z, ez, bz⟩ := h.holds.1
  have h' : Early z j := by unfold Early; rw [ez]; exact e
  exact (admissible h.allowed b).mono (.early h') bz

theorem at_a (h : Ctx V (a n)) : eval V A (a n) := by
  apply Classical.byContradiction
  intro no
  apply no
  apply h.forceA
  intro z e az
  cases e with
  | self => exact (no az).elim
  | early g => exact h.early_b g

theorem at_c (h : Ctx V (c n)) : eval V A (c n) := by
  apply Classical.byContradiction
  intro no
  apply no
  apply h.forceA
  intro z e az
  cases e with
  | self => exact (no az).elim
  | early g => exact h.early_b g

theorem at_al (h : Ctx V al) : eval V A al := by
  apply Classical.byContradiction
  intro no
  apply no
  apply h.forceA
  intro z e az
  cases e with
  | self => exact (no az).elim
  | early g => exact h.early_b g

theorem at_cl (h : Ctx V cl) : eval V A cl := by
  apply Classical.byContradiction
  intro no
  apply no
  apply h.forceA
  intro z e az
  cases e with
  | self => exact (no az).elim
  | early g => exact h.early_b g

theorem gap (h : Ctx V (r n)) (no : ¬ eval V A (r n)) : ¬ eval V b (a n) := by
  intro ba
  apply no
  apply h.forceA
  intro z e az
  cases e with
  | self => exact (no az).elim
  | branch => exact ba
  | early g => exact h.early_b g

theorem limit_gap (h : Ctx V (rl i)) (no : ¬ eval V A (rl i)) : ¬ eval V b al := by
  intro ba
  apply no
  apply h.forceA
  intro z e az
  cases e with
  | self => exact (no az).elim
  | join => exact ba
  | early g => exact h.early_b g

end Ctx
end MIPC.Model
