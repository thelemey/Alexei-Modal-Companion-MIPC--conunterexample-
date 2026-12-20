import MIPC.Paper

/-! §3. X₀ is the top layer. All inter-layer R arrows to numbered
layers arrive at the points cⱼ. -/
namespace MIPC.Model
inductive Side where
  | plus | minus
  deriving DecidableEq

def parity (n : Nat) : Side := if n % 2 = 0 then .plus else .minus

inductive Layer where
  | num (n : Nat) | lim | bottom
  deriving DecidableEq

inductive World where
  | r (n : Nat) | a (n : Nat) | c (n : Nat)
  | rl (i : Side) | al | cl
  | x (i : Side) | xc
  deriving DecidableEq
open World

def layer : World → Layer
  | r n | a n | c n => .num n
  | rl _ | al | cl => .lim
  | x _ | xc => .bottom

def Up : Layer → Layer → Prop
  | .bottom, _ => True
  | .lim, .bottom => False
  | .lim, _ => True
  | .num n, .num m => m ≤ n
  | .num _, _ => False

def Q (w y : World) := Up (layer w) (layer y)
def Early (w : World) (j : Nat) := Up (layer w) (.num (j+1))

inductive R : World → World → Prop where
  | self (w) : R w w
  | branch (n) : R (r n) (a n)
  | join (i) : R (rl i) al
  | liftR (i) : R (x i) (rl i)
  | liftA (i) : R (x i) al
  | liftC : R xc cl
  | early {w j} : Early w j → R w (c j)

theorem Up.refl (l) : Up l l := by cases l <;> simp [Up]
theorem Up.trans {i j k} (h : Up i j) (g : Up j k) : Up i k := by
  cases i <;> cases j <;> cases k <;> simp [Up] at * <;> omega

theorem Q.refl (w) : Q w w := Up.refl _
theorem Q.trans {w y z} (h : Q w y) (g : Q y z) : Q w z := Up.trans h g

theorem R.toQ {w y} (h : R w y) : Q w y := by
  cases h with
  | self => exact Q.refl _
  | early e => exact Up.trans e (show Up (.num (_+1)) (.num _) from Nat.le_succ _)
  | _ => simp [Q, layer, Up]

theorem R.trans {w y z} (h : R w y) (g : R y z) : R w z := by
  cases g with
  | self => exact h
  | early e => exact .early (Up.trans h.toQ e)
  | branch n => cases h; exact .branch n
  | join i => cases h with
    | self => exact .join i
    | liftR => exact .liftA i
  | liftR i => cases h; exact .liftR i
  | liftA i => cases h; exact .liftA i
  | liftC => cases h; exact .liftC

theorem reach {w : World} {l : Layer} (h : Up (layer w) l) :
    ∃ y, R w y ∧ layer y = l := by
  by_cases e : layer w = l
  · exact ⟨w, .self w, e⟩
  cases l with
  | num j =>
    refine ⟨c j, .early ?_, rfl⟩
    unfold Early
    generalize layer w = k at *
    cases k <;> simp [Up] at * <;> omega
  | lim =>
    cases w <;> simp [layer, Up] at h e
    · exact ⟨_, .liftR _, rfl⟩
    · exact ⟨_, .liftC, rfl⟩
  | bottom => cases w <;> simp [layer, Up] at h e

end MIPC.Model
