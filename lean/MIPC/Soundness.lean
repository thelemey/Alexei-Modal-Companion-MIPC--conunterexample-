import MIPC.Stability

/-! S4. Soundness for any substitution-closed collection of persistent valuations. -/
namespace MIPC.Model
open Form

def substVal (V : Val) (σ : Letter → I) : Val := fun i => eval V (σ i)

theorem subst_eval (V : Val) (σ : Letter → I) (a : I) :
    eval V (a.subst σ) = eval (substVal V σ) a := by
  induction a <;> simp only [Form.subst, eval, substVal, *]

def TheoryOf (C : Val → Prop) (a : I) : Prop := ∀ V, C V → ∀ w, eval V a w

def Holds (V : Val) (w : World) (Γ : List I) := ∀ a, a ∈ Γ → eval V a w

theorem Holds.add {V w Γ a} (h : Holds V w Γ) (p : eval V a w) :
    Holds V w (a :: Γ) := by
  intro b hb
  rcases List.mem_cons.mp hb with rfl | m
  · exact p
  · exact h b m

theorem local_sound {C : Val → Prop} {V : Val} (v : C V)
    (mono : ∀ a, Persistent (eval V a)) {Γ : List I} {p : I} (d : ND (TheoryOf C) Γ p) :
    ∀ w, Holds V w Γ → eval V p w := by
  induction d with
  | hyp h => exact fun _ ctx => ctx _ h
  | glob h => exact fun w _ => h V v w
  | absurd _ ih => exact fun w ctx => (show False from ih w ctx).elim
  | pair _ _ i j => exact fun w ctx => And.intro (i w ctx) (j w ctx)
  | left _ i => exact fun w ctx => (i w ctx).1
  | right _ i => exact fun w ctx => (i w ctx).2
  | inl _ i => exact fun w ctx => Or.inl (i w ctx)
  | inr _ i => exact fun w ctx => Or.inr (i w ctx)
  | casesOr _ _ _ i j k =>
    intro w ctx
    exact Or.elim (i w ctx) (fun ha => j w (ctx.add ha)) (fun hb => k w (ctx.add hb))
  | intro _ i =>
    intro w ctx y e ha
    have cy : Holds V y _ := fun a mem => mono a e (ctx a mem)
    exact i y (cy.add ha)
  | mp _ _ i j => exact fun w ctx => i w ctx w (.self _) (j w ctx)

theorem sound (C : Val → Prop)
    (mono : ∀ V, C V → ∀ a, Persistent (eval V a))
    (sub : ∀ V, C V → ∀ σ, C (substVal V σ)) : Monadic (TheoryOf C) where
  close := by
    intro a d V h w
    exact local_sound h (mono V h) d w (by intro a ha; cases ha)
  subst := by
    intro σ a ha V h w
    rw [subst_eval]
    exact ha _ (sub V h σ) w
  gen := fun {_} h V v _ y _ => h V v y
  infAll := by
    intro a b V _ w
    constructor
    · intro y _ h
      exact And.intro (fun z e => (h z e).1) (fun z e => (h z e).2)
    · intro y _ h z e
      exact And.intro (h.1 z e) (h.2 z e)
  allT := fun _ _ _ _ y _ h => h y (.refl y)
  allFour := fun _ _ _ _ _ _ h _ e _ f => h _ (e.trans f)
  supEx := by
    intro a b V _ w
    constructor
    · rintro y _ ⟨z,e,h⟩
      exact Or.elim h (fun p => Or.inl (Exists.intro z (And.intro e p)))
        (fun p => Or.inr (Exists.intro z (And.intro e p)))
    · intro y _ h
      rcases h with ⟨z,e,p⟩ | ⟨z,e,p⟩
      · exact ⟨z,e,Or.inl p⟩
      · exact ⟨z,e,Or.inr p⟩
  exT := fun _ _ _ _ y _ h => ⟨y,rfl,h⟩
  exFour := by
    rintro a V _ w y _ ⟨z,e,x,f,h⟩
    exact ⟨x, f.trans e, h⟩
  frob := by
    rintro a b V _ w y _ ⟨⟨z,e,p⟩,⟨x,f,q⟩⟩
    exact ⟨x,f,And.intro (Exists.intro z (And.intro (e.trans f.symm) p)) q⟩
  exAll := by
    intro a V _ w
    constructor
    · rintro y _ ⟨z,e,h⟩ x f
      exact h x (by unfold Q; rw [e]; exact f)
    · exact fun y _ h => ⟨y,rfl,h⟩
  allEx := by
    intro a V v w
    constructor
    · exact fun y _ h => h y (.refl y)
    · exact fun _ _ h _ e => some_up (mono V v a) e h

theorem valid_monadic : Monadic Valid :=
  sound Allowed (fun _ h p => (admissible h p).mono)
    (fun _ h σ x => admissible h (σ x))

theorem underivable {e f} (he : Valid e) (hf : ¬ Valid f) : ¬ plus e f :=
  fun proof => hf (proof Valid valid_monadic he)

end MIPC.Model
