import Std

/-! Two object languages. The S5 diamond is a classical abbreviation.
The propositional alphabet is countably infinite. -/
namespace MIPC

inductive Letter where
  | u | v | b | s | t | other (n : Nat)
  deriving DecidableEq, Repr

inductive Lang where
  | plain | modal

/-- The extra unary constructor means ∃ in the source and □ in the target.
Use the typed names Form.ex and Form.box below. -/
inductive Form (l : Lang) where
  | atom : Letter → Form l
  | bot : Form l
  | conj : Form l → Form l → Form l
  | disj : Form l → Form l → Form l
  | imp : Form l → Form l → Form l
  | all : Form l → Form l
  | extra : Form l → Form l

abbrev I := Form .plain
abbrev M := Form .modal

namespace Form

abbrev ex (p : I) : I := extra p
abbrev box (p : M) : M := extra p

def neg {l} (a : Form l) := imp a bot
def dia (a : M) : M := neg (all (neg a))

def subst {l} (σ : Letter → Form l) : Form l → Form l
  | atom x => σ x
  | bot => bot
  | conj a b => conj (subst σ a) (subst σ b)
  | disj a b => disj (subst σ a) (subst σ b)
  | imp a b => imp (subst σ a) (subst σ b)
  | all a => all (subst σ a)
  | extra a => extra (subst σ a)
end Form
open Form

/-- Fischer Servi's monadic Gödel translation. -/
def tr : I → M
  | atom x => box (atom x)
  | bot => bot
  | conj a b => conj (tr a) (tr b)
  | disj a b => disj (tr a) (tr b)
  | imp a b => box (imp (tr a) (tr b))
  | all a => box (all (tr a))
  | extra a => dia (tr a)

end MIPC
