import MIPC.Frame

namespace MIPC.Model
open World
abbrev Region := World → Prop
abbrev Val := Letter → Region
def Persistent (P : Region) := ∀ ⦃w y⦄, R w y → P w → P y

/-- Equation (1). Bounds may depend on the region. -/
def Stable (P : Region) := ∃ N : Nat, ∀ n ≥ N,
    (P (a n) ↔ P al) ∧ (P (c n) ↔ P cl) ∧ (P (r n) ↔ P (rl (parity n)))
structure Admissible (P : Region) : Prop where
  mono : Persistent P
  tail : Stable P

def Allowed (V : Val) := ∀ p, Admissible (V p)
def arrow (P B : Region) (w : World) := ∀ y, R w y → P y → B y
def every (P : Region) (w : World) := ∀ y, Q w y → P y
def someHere (P : Region) (w : World) := ∃ y, layer y = layer w ∧ P y

def eval (V : Val) : I → Region
  | .atom p => V p
  | .bot => fun _ => False
  | .conj p q => fun w => eval V p w ∧ eval V q w
  | .disj p q => fun w => eval V p w ∨ eval V q w
  | .imp p q => arrow (eval V p) (eval V q)
  | .all p => every (eval V p)
  | .extra p => someHere (eval V p)

def Valid (p : I) := ∀ V, Allowed V → ∀ w, eval V p w
theorem every.here {P : Region} {w} (h : every P w) : P w := h w (.refl w)

end MIPC.Model
