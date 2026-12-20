import MIPC.Logic

/-! The intersection used for MIPC + e is itself a monadic logic. -/
namespace MIPC

theorem ND.map {l} {X Y : Theory l} (inc : ∀ a, X a → Y a) {Γ p}
    (d : ND X Γ p) : ND Y Γ p := by
  induction d with
  | hyp h => exact .hyp h
  | glob h => exact .glob (inc _ h)
  | absurd _ i => exact .absurd i
  | pair _ _ i j => exact .pair i j
  | left _ i => exact .left i
  | right _ i => exact .right i
  | inl _ i => exact .inl i
  | inr _ i => exact .inr i
  | casesOr _ _ _ i j k => exact .casesOr i j k
  | intro _ i => exact .intro i
  | mp _ _ i j => exact .mp i j

theorem plus_monadic (e) : Monadic (plus e) where
  close := fun {_} d X hx he => hx.close (d.map (fun _ hp => hp X hx he))
  subst := fun σ {_} h X hx he => hx.subst σ (h X hx he)
  gen := fun {_} h X hx he => hx.gen (h X hx he)
  infAll := fun a b _ h _ => h.infAll a b
  allT := fun a _ h _ => h.allT a
  allFour := fun a _ h _ => h.allFour a
  supEx := fun a b _ h _ => h.supEx a b
  exT := fun a _ h _ => h.exT a
  exFour := fun a _ h _ => h.exFour a
  frob := fun a b _ h _ => h.frob a b
  exAll := fun a _ h _ => h.exAll a
  allEx := fun a _ h _ => h.allEx a

theorem plus_contains (e p) (h : base p) : plus e p := fun X hx _ => h X hx
theorem plus_axiom (e) : plus e e := fun _ _ he => he

end MIPC
