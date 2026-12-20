import MIPC.Logic

/-! §§1–2. The abbreviations expand to finite syntax trees. -/
namespace MIPC.Paper
open Form

def u : I := atom .u
def v : I := atom .v
def b : I := atom .b
def s : I := atom .s
def T : I := atom .t

def A := conj u v
def S := all s
def invariant := conj (disj u v) (imp (imp A b) A)
def K (q : I) := conj (all (imp (imp S q) q)) (all (imp (all (disj q S)) S))
def H := conj (ex b) (conj (all invariant) (conj (K u) (K v)))
def matrix := conj (disj u (imp A T)) (disj v (imp (conj A T) b))
def D := all matrix
def J := all (disj v D)
def lower := imp (conj J (imp D b)) T
def upper := imp (conj T (imp b D)) J
def G := all (conj lower upper)
def E := imp (conj H G) S
def F := imp H S

def W : M := box (disj (box (atom .b)) (all (box (atom .v))))
def replaceT : Letter → M
  | .t => W
  | x => atom x
def withW (p : I) := (tr p).subst replaceT

def L := plus E
def Claim := Separation E F

/-- The reduction is purely syntactic. Its hypotheses must be discharged separately. -/
theorem reduce (negative : ¬ L F) (positive : modalPlus (tr E) (tr F)) : Claim := by
  refine ⟨negative, positive, ?_⟩
  rintro ⟨Y, norm, matchY⟩
  have he : L E := fun _ _ h => h
  exact negative ((matchY F).mpr (positive Y norm ((matchY E).mp he)))

end MIPC.Paper
