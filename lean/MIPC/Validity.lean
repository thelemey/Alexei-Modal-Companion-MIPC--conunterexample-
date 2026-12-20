import MIPC.Induction

/-! N4. §6. We prove S on the numbered layers by induction instead of
selecting a highest counterexample. At the bottom both colours would have
to fail above it, at two r-points with the same successor al. -/
namespace MIPC.Model
open World Paper
variable {V : Val} {w : World} {n : Nat} {q : I}

theorem close_guard (guard : eval V (K q) w)
    (test : every (fun y => eval V q y ∨ eval V S y) w) : eval V S w :=
  guard.2 w (.refl w) w (.self w) test

namespace Ctx

theorem finite_guard (h : Ctx V (r n)) (past : Earlier (eval V S) n)
    (guard : eval V (K q) (r n)) (qr : eval V q (r n))
    (pick : ∀ y, eval V A y → eval V q y) : eval V S (r n) := by
  have ha : Ctx V (a n) := h.up (sameQ rfl)
  have hc : Ctx V (c n) := h.up (sameQ rfl)
  apply close_guard guard
  exact split_num (n := n) rfl (fun j lt y ey => Or.inr (past j lt y ey))
    (three (Or.inl qr) (Or.inl (pick _ ha.at_a)) (Or.inl (pick _ hc.at_c)))

theorem finite_S (k) (ctx : Ctx V (r k)) : entire (eval V S) (.num k) := by
  revert k ctx
  apply descend (V := V)
  intro k h past
  have sr : eval V S (r k) := by
    rcases h.colours with hu | hv
    · exact h.finite_guard past h.holds.2.2.1 hu (fun _ a => a.1)
    · exact h.finite_guard past h.holds.2.2.2 hv (fun _ a => a.2)
  exact fun _ e => every.up sr (sameQ e.symm)

theorem limit_S (h : Ctx V w) (low : Up (layer w) .lim) : entire (eval V S) .lim := by
  apply (admissible h.allowed S).tail.limit
  intro j
  exact finite_S j (h.up (Up.trans low (show Up .lim (.num j) from trivial)))

/-- If q holds at both r-points of the limit, K(q) forces S at the bottom. -/
theorem root_guard (h : Ctx V w) (base : layer w = .bottom)
    (guard : eval V (K q) w) (pick : ∀ y, eval V A y → eval V q y)
    (good : ∀ i, eval V q (rl i)) : eval V S w := by
  apply Classical.byContradiction
  intro ns
  have anyQ (z) : Q w z := by simp [Q, base, Up]
  have qa := pick _ (h.up (anyQ al)).at_al
  have qc := pick _ (h.up (anyQ cl)).at_cl
  have qj (j) := pick _ (h.up (anyQ (c j))).at_c
  apply ns
  apply close_guard guard
  intro y wy
  cases ey : layer y with
  | num j => exact Or.inr (finite_S j (h.up (anyQ _)) y ey)
  | lim => exact Or.inr (h.limit_S (by rw [base]; trivial) y ey)
  | bottom =>
    apply Or.inl
    apply guard.1 y wy y (.self y)
    intro z yz sz
    cases yz with
    | self =>
      have sw : eval V S w := every.up sz (sameQ (ey.trans base.symm))
      exact (ns sw).elim
    | liftR => exact good _
    | liftA => exact qa
    | liftC => exact qc
    | early => exact qj _
    | branch | join => simp [layer] at ey

theorem missing_limit (h : Ctx V w) (base : layer w = .bottom)
    (ns : ¬ eval V S w) (guard : eval V (K q) w)
    (pick : ∀ y, eval V A y → eval V q y) :
    ∃ i, ¬ eval V q (rl i) :=
  Classical.not_forall.mp (fun allq => ns (h.root_guard base guard pick allq))

theorem bottom_S (h : Ctx V w) (base : layer w = .bottom) : eval V S w := by
  apply Classical.byContradiction
  intro ns
  obtain ⟨i,nu⟩ := h.missing_limit base ns h.holds.2.2.1 (fun _ a => a.1)
  obtain ⟨j,nv⟩ := h.missing_limit base ns h.holds.2.2.2 (fun _ a => a.2)
  have hi : Ctx V (rl i) := h.up (by simp [Q, base, Up])
  have ha : eval V A al := (hi.up (R.join i).toQ).at_al
  have nb : ¬ eval V b al := hi.limit_gap (fun a => nu a.1)
  have d := h.limit_D (by rw [base]; trivial)
  have mi : eval V matrix (rl i) := d (rl i) rfl _ (.refl _)
  have mj : eval V matrix (rl j) := d (rl j) rfl _ (.refl _)
  have ta : eval V T al := mi.1.resolve_left nu al (.join i) ha
  exact nb (mj.2.resolve_left nv al (.join j) (And.intro ha ta))

theorem conclude (h : Ctx V w) : eval V S w := by
  cases ew : layer w with
  | num n => exact finite_S n (h.up (sameQ ew)) w ew
  | lim => exact h.limit_S (by rw [ew]; exact Up.refl _) w ew
  | bottom => exact h.bottom_S ew

end Ctx

theorem valid_E : Valid E := by
  intro V ok _ w _ hg
  exact Ctx.conclude ⟨ok, hg.1, hg.2⟩

end MIPC.Model
