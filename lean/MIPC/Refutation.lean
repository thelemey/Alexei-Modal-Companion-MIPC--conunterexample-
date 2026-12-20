import MIPC.Semantics

/-! §4. An explicit admissible refutation of F. No assumption about E. -/
namespace MIPC.Model.Witness
open World Paper

def mark : World → Option Side
  | r n => some (parity n)
  | rl i | x i => some i
  | _ => none

def lit (i : Side) (w : World) := mark w ≠ some i
def blue : Region
  | c _ | cl | xc => True
  | _ => False
def high (w : World) := layer w ≠ .bottom

def V : Val
  | .u => lit .plus
  | .v => lit .minus
  | .b => blue
  | .s => high
  | _ => fun _ => False

theorem lit_adm (i) : Admissible (lit i) := by
  constructor
  · intro w y h p
    cases h <;> simp [lit, mark] at * <;> assumption
  · exact ⟨0, fun _ _ => ⟨Iff.rfl, Iff.rfl, Iff.rfl⟩⟩

theorem allowed : Allowed V := by
  intro p
  cases p with
  | u => exact lit_adm _
  | v => exact lit_adm _
  | b =>
    refine ⟨?_, 0, fun _ _ => ⟨Iff.rfl, Iff.rfl, Iff.rfl⟩⟩
    intro w y h hw
    cases h <;> simp [V, blue] at * <;> assumption
  | s =>
    refine ⟨?_, 0, fun _ _ => ?_⟩
    · intro w y h hw
      cases h <;> simp [V, high, layer] at * <;> assumption
    · simp [V, high, layer]
  | _ => exact ⟨fun _ _ _ h => h, 0, fun _ _ => ⟨Iff.rfl, Iff.rfl, Iff.rfl⟩⟩

theorem high_S {w} (h : high w) : eval V S w := by
  change every high w
  intro y q
  unfold high at *
  unfold Q at q
  generalize layer w = k at *
  generalize layer y = j at *
  cases k <;> cases j <;> simp [Up] at *

theorem has_b (w) : eval V (.ex b) w := by
  change someHere blue w
  cases w with
  | r n | a n | c n => exact ⟨c n, rfl, trivial⟩
  | rl _ | al | cl => exact ⟨cl, rfl, trivial⟩
  | x _ | xc => exact ⟨xc, rfl, trivial⟩

theorem marked {i w} (h : mark w = some i) :
    ∃ y, R w y ∧ mark y = none ∧ ¬ blue y := by
  cases w <;> simp [mark] at h
  · exact ⟨_, .branch _, rfl, id⟩
  · exact ⟨_, .join _, rfl, id⟩
  · exact ⟨_, .liftA _, rfl, id⟩

theorem inv (w) : eval V invariant w := by
  change (lit .plus w ∨ lit .minus w) ∧ arrow (arrow (eval V A) blue) (eval V A) w
  constructor
  · unfold lit
    by_cases h : mark w = some .plus
    · exact .inr (by simp [h])
    · exact .inl h
  · intro y _ h
    have clean : ∀ i, lit i y := by
      intro i e
      obtain ⟨z, rzy, clear, bad⟩ := marked e
      exact bad (h z rzy (by change lit .plus z ∧ lit .minus z; simp [lit, clear]))
    exact And.intro (clean .plus) (clean .minus)

theorem guard_lit (q : I) (i : Side) (hq : eval V q = lit i) (w) : eval V (K q) w := by
  change every (arrow (arrow (eval V S) (eval V q)) (eval V q)) w ∧
    every (arrow (every (fun y => eval V q y ∨ eval V S y)) (eval V S)) w
  rw [hq]
  constructor
  · intro y _ z _ h
    cases z with
    | x j => exact h (rl j) (.liftR j) (high_S (by simp [high, layer]))
    | xc => simp [lit, mark]
    | _ => exact h _ (.self _) (high_S (by simp [high, layer]))
  · intro y _ z _ h
    by_cases hz : high z
    · exact high_S hz
    · have eq : layer z = .bottom := Classical.byContradiction hz
      have qz : Q z (x i) := by simp [Q, eq, Up]
      rcases h (x i) qz with no | hs
      · exact False.elim (no rfl)
      · exact False.elim ((show every high (x i) from hs).here rfl)

theorem holds_H (w) : eval V H w :=
  And.intro (has_b w) (And.intro (fun y _ => inv y)
    (And.intro (guard_lit u .plus rfl w) (guard_lit v .minus rfl w)))

theorem fails_F : ¬ eval V F xc := by
  intro f
  have hs : every high xc := f xc (.self _) (holds_H xc)
  exact hs.here rfl

theorem not_valid_F : ¬ Valid F := fun h => fails_F (h V allowed xc)

end MIPC.Model.Witness
