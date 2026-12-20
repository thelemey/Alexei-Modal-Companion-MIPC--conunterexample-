import MIPC.Syntax

/-! Syntactic consequence. Substitution and necessitation are global rules.
No completeness theorem or interpretation of provability as validity is used. -/
namespace MIPC
open Form
abbrev Theory (l : Lang) := Form l → Prop

inductive ND {l} (L : Theory l) : List (Form l) → Form l → Prop where
  | hyp {Γ a} : a ∈ Γ → ND L Γ a
  | glob {Γ a} : L a → ND L Γ a
  | absurd {Γ a} : ND L Γ bot → ND L Γ a
  | pair {Γ a b} : ND L Γ a → ND L Γ b → ND L Γ (conj a b)
  | left {Γ a b} : ND L Γ (conj a b) → ND L Γ a
  | right {Γ a b} : ND L Γ (conj a b) → ND L Γ b
  | inl {Γ a b} : ND L Γ a → ND L Γ (disj a b)
  | inr {Γ a b} : ND L Γ b → ND L Γ (disj a b)
  | casesOr {Γ a b c} : ND L Γ (disj a b) →
      ND L (a :: Γ) c → ND L (b :: Γ) c → ND L Γ c
  | intro {Γ a b} : ND L (a :: Γ) b → ND L Γ (imp a b)
  | mp {Γ a b} : ND L Γ (imp a b) → ND L Γ a → ND L Γ b

structure Rules {l} (L : Theory l) : Prop where
  close : ∀ {a}, ND L [] a → L a
  subst : ∀ (σ : Letter → Form l) {a}, L a → L (a.subst σ)
  gen : ∀ {a}, L a → L (all a)

def EquivF {l} (a b : Form l) : Form l := conj (imp a b) (imp b a)

/-- Bezhanishvili and Carai, APAL, Definition 2.1. -/
structure Monadic (L : Theory .plain) : Prop extends Rules L where
  infAll : ∀ a b, L (EquivF (all (conj a b)) (conj (all a) (all b)))
  allT : ∀ a, L (imp (all a) a)
  allFour : ∀ a, L (imp (all a) (all (all a)))
  supEx : ∀ a b, L (EquivF (ex (disj a b)) (disj (ex a) (ex b)))
  exT : ∀ a, L (imp a (ex a))
  exFour : ∀ a, L (imp (ex (ex a)) (ex a))
  frob : ∀ a b, L (imp (conj (ex a) (ex b)) (ex (conj (ex a) b)))
  exAll : ∀ a, L (EquivF (ex (all a)) (all a))
  allEx : ∀ a, L (EquivF (all (ex a)) (ex a))

/-- Normal MS4 extensions. The two boxes are S4 and S5, respectively. -/
structure Normal (Y : Theory .modal) : Prop extends Rules Y where
  em : ∀ a, Y (disj a (neg a))
  nec : ∀ {a}, Y a → Y (box a)
  boxK : ∀ a b, Y (imp (box (imp a b)) (imp (box a) (box b)))
  boxT : ∀ a, Y (imp (box a) a)
  boxFour : ∀ a, Y (imp (box a) (box (box a)))
  allK : ∀ a b, Y (imp (all (imp a b)) (imp (all a) (all b)))
  allT : ∀ a, Y (imp (all a) a)
  allFour : ∀ a, Y (imp (all a) (all (all a)))
  allFive : ∀ a, Y (imp (neg (all a)) (all (neg (all a))))
  comm : ∀ a, Y (imp (box (all a)) (all (box a)))

def base (a : I) := ∀ X, Monadic X → X a
def ms4 (a : M) := ∀ Y, Normal Y → Y a
def plus (e a : I) := ∀ X, Monadic X → X e → X a
def modalPlus (e a : M) := ∀ Y, Normal Y → Y e → Y a
def rho (Y : Theory .modal) (a : I) := Y (tr a)
def tau (X : Theory .plain) (a : M) :=
  ∀ Y, Normal Y → (∀ p, X p → rho Y p) → Y a
def Companion (X : Theory .plain) (Y : Theory .modal) :=
  Normal Y ∧ ∀ p, X p ↔ rho Y p
def NoCompanion (X : Theory .plain) := ¬ ∃ Y, Companion X Y

structure Separation (e f : I) : Prop where
  refutes : ¬ plus e f
  derives : modalPlus (tr e) (tr f)
  none : NoCompanion (plus e)

end MIPC
