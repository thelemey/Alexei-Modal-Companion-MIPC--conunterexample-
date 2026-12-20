import MIPC.ModalRules

/-! §§1–2. Syntactic proof of the modal half for the exact formulas. -/
namespace MIPC.Paper
open Form
variable {Y : Theory .modal} (h : Normal Y)
include h

theorem lowerLocal (p q d : M) (hd : Y (imp d (all d))) :
    Y (imp (all (disj p d)) (imp (imp d q) (disj q (all p)))) := by
  have cut : Y (imp (disj p d) (imp (neg d) p)) := by
    apply h.close
    apply ND.intro
    apply ND.intro
    apply ND.casesOr (.second (q := disj p d))
    · exact .first
    · exact .absurd (.mp .second .first)
  apply h.close
  apply ND.intro
  apply ND.intro
  apply ND.casesOr (.glob (h.em d))
  · exact .inl (.mp .second .first)
  · exact .inr (.allMP h (.allMP h (.glob (h.gen cut)) .third)
      (.mp (.glob (h.fixedNeg hd)) .first))

theorem upperLocal (p q d : M) (hd : Y (imp d (all d))) :
    Y (imp (disj q (all p)) (imp (imp q d) (all (disj p d)))) := by
  have l : Y (imp p (disj p d)) := h.close (.intro (.inl .first))
  have r : Y (imp d (disj p d)) := h.close (.intro (.inr .first))
  apply h.close
  apply ND.intro
  apply ND.intro
  apply ND.casesOr (.second (q := disj q (all p)))
  · exact .mp (.glob (h.allMap r)) (.mp (.glob hd) (.mp .second .first))
  · exact .mp (.glob (h.allMap l)) .first

theorem modalLower : Y (withW lower) := by
  let d := withW D
  let p := tr v
  let q := tr b
  let c := disj q (all p)
  have hd : Y (imp d (all d)) := h.fixed (withW matrix)
  change Y (box (imp (conj (box (all (disj p d))) (box (imp d q))) (box (box c))))
  apply h.nec
  apply h.close
  exact .intro (.mp (.glob (h.boxFour c))
    (.boxMP h (.boxMP h (.glob (h.nec (lowerLocal h p q d hd))) (.left .first))
      (.right .first)))

theorem modalUpper : Y (withW upper) := by
  let d := withW D
  let p := tr v
  let q := tr b
  let c := disj q (all p)
  have hd : Y (imp d (all d)) := h.fixed (withW matrix)
  change Y (box (imp (conj (box (box c)) (box (imp q d))) (box (all (disj p d)))))
  apply h.nec
  apply h.close
  exact .intro (.boxMP h (.boxMP h (.glob (h.nec (upperLocal h p q d hd)))
    (.unbox h (.left .first))) (.right .first))

omit h in
theorem modal_solution : ms4 (withW G) := by
  intro X hx
  exact hx.nec (hx.gen (hx.close (.pair (.glob (modalLower hx)) (.glob (modalUpper hx)))))

omit h in
theorem modal_separation : modalPlus (tr E) (tr F) := by
  intro X hx he
  have hw : X (box (imp (conj (tr H) (withW G)) (tr S))) :=
    hx.subst replaceT he
  exact hx.nec (hx.close (.intro (.mp (.unbox hx (.glob hw))
    (.pair .first (.glob (modal_solution X hx))))))

end MIPC.Paper
