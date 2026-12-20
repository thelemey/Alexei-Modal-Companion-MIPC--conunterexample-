import MIPC.Paper

/-! M1. Derived rules. Necessitation is applied to global theorems only. -/
namespace MIPC
open Form

namespace ND
variable {Y : Theory .modal} {Γ : List M} {p q r : M}

theorem first : ND Y (p :: Γ) p := .hyp (.head _)
theorem second : ND Y (p :: q :: Γ) q := .hyp (.tail _ (.head _))
theorem third : ND Y (p :: q :: r :: Γ) r := .hyp (.tail _ (.tail _ (.head _)))

theorem unbox (h : Normal Y) (hp : ND Y Γ (box p)) : ND Y Γ p :=
  .mp (.glob (h.boxT p)) hp
theorem boxMP (h : Normal Y) (hf : ND Y Γ (box (imp p q)))
    (hp : ND Y Γ (box p)) : ND Y Γ (box q) :=
  .mp (.mp (.glob (h.boxK p q)) hf) hp
theorem allMP (h : Normal Y) (hf : ND Y Γ (all (imp p q)))
    (hp : ND Y Γ (all p)) : ND Y Γ (all q) :=
  .mp (.mp (.glob (h.allK p q)) hf) hp
end ND

namespace Normal
variable {Y : Theory .modal} (h : Normal Y)
include h

theorem boxMap {p q} (f : Y (imp p q)) : Y (imp (box p) (box q)) :=
  h.close (.intro (.boxMP h (.glob (h.nec f)) .first))

theorem allMap {p q} (f : Y (imp p q)) : Y (imp (all p) (all q)) :=
  h.close (.intro (.allMP h (.glob (h.gen f)) .first))

/-- D = □∀z implies ∀D by commutativity and axiom 4 of S5. -/
theorem fixed (z) : Y (imp (box (all z)) (all (box (all z)))) :=
  h.close (.intro (.mp (.glob (h.comm (all z)))
    (.mp (.glob (h.boxMap (h.allFour z))) .first)))

/-- If d is invariant under the S5 box, so is its complement. -/
theorem fixedNeg {d} (hd : Y (imp d (all d))) : Y (imp (neg d) (all (neg d))) := by
  have one : Y (imp (neg d) (neg (all d))) :=
    h.close (.intro (.intro (.mp .second (.mp (.glob (h.allT d)) .first))))
  have two : Y (imp (neg (all d)) (neg d)) :=
    h.close (.intro (.intro (.mp .second (.mp (.glob hd) .first))))
  exact h.close (.intro (.mp (.glob (h.allMap two))
    (.mp (.glob (h.allFive d)) (.mp (.glob one) .first))))

end Normal
end MIPC
