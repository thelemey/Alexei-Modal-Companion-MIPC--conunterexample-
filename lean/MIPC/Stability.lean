import MIPC.Semantics

/-! S3, Lemma 2. Closure of the tail condition under implication and quantifiers. -/
namespace MIPC.Model
open World

/-- Either there is no obstruction or one finite index suffices. -/
theorem prefixes (B : Nat → Prop) :
    ∃ N, ∀ n ≥ N, (∀ j < n, B j) ↔ ∀ j, B j := by
  by_cases h : ∀ j, B j
  · exact ⟨0, fun _ _ => ⟨fun _ => h, fun _ j _ => h j⟩⟩
  obtain ⟨j, hj⟩ := Classical.not_forall.mp h
  exact ⟨j+1, fun _ hn => ⟨fun p => (hj (p j hn)).elim, fun p k _ => p k⟩⟩

theorem Stable.binary {P B : Region} (p : Stable P) (b : Stable B)
    (op : Prop → Prop → Prop) : Stable (fun w => op (P w) (B w)) := by
  obtain ⟨i, hi⟩ := p
  obtain ⟨j, hj⟩ := b
  refine ⟨max i j, ?_⟩
  intro n hn
  obtain ⟨pa, pc, pr⟩ := hi n (by omega)
  obtain ⟨ba, bc, br⟩ := hj n (by omega)
  simp only [pa, pc, pr, ba, bc, br, iff_self, and_self]

def initial (D : Region) (n : Nat) := ∀ j < n, D (c j)
def totalC (D : Region) := ∀ j, D (c j)

theorem cone_a (D : Region) (n) : (∀ y, R (a n) y → D y) ↔ D (a n) ∧ initial D n := by
  constructor
  · exact fun h => ⟨h _ (.self _), fun j hj => h _ (.early hj)⟩
  · intro h y rxy
    cases rxy with
    | self => exact h.1
    | early e => exact h.2 _ e

theorem cone_c (D : Region) (n) : (∀ y, R (c n) y → D y) ↔ D (c n) ∧ initial D n := by
  constructor
  · exact fun h => ⟨h _ (.self _), fun j hj => h _ (.early hj)⟩
  · intro h y rxy
    cases rxy with
    | self => exact h.1
    | early e => exact h.2 _ e

theorem cone_r (D : Region) (n) :
    (∀ y, R (r n) y → D y) ↔ D (r n) ∧ D (a n) ∧ initial D n := by
  constructor
  · exact fun h => ⟨h _ (.self _), h _ (.branch _), fun j hj => h _ (.early hj)⟩
  · intro h y rxy
    cases rxy with
    | self => exact h.1
    | branch => exact h.2.1
    | early e => exact h.2.2 _ e

theorem cone_al (D : Region) : (∀ y, R al y → D y) ↔ D al ∧ totalC D := by
  constructor
  · exact fun h => ⟨h _ (.self _), fun j => h (c j) (.early trivial)⟩
  · intro h y rxy
    cases rxy with
    | self => exact h.1
    | early => exact h.2 _

theorem cone_cl (D : Region) : (∀ y, R cl y → D y) ↔ D cl ∧ totalC D := by
  constructor
  · exact fun h => ⟨h _ (.self _), fun j => h (c j) (.early trivial)⟩
  · intro h y rxy
    cases rxy with
    | self => exact h.1
    | early => exact h.2 _

theorem cone_rl (D : Region) (i) :
    (∀ y, R (rl i) y → D y) ↔ D (rl i) ∧ D al ∧ totalC D := by
  constructor
  · exact fun h => ⟨h _ (.self _), h _ (.join _), fun j => h (c j) (.early trivial)⟩
  · intro h y rxy
    cases rxy with
    | self => exact h.1
    | join => exact h.2.1
    | early => exact h.2.2 _

theorem Stable.cone {D : Region} (h : Stable D) : Stable (fun x => ∀ y, R x y → D y) := by
  obtain ⟨i, hi⟩ := h
  obtain ⟨j, hj⟩ := prefixes (fun k => D (c k))
  refine ⟨max i j, ?_⟩
  intro n hn
  obtain ⟨ha,hc,hr⟩ := hi n (by omega)
  have tail : initial D n ↔ totalC D := hj n (by omega)
  simp only [cone_a, cone_c, cone_r, cone_al, cone_cl, cone_rl, ha, hc, hr, tail,
    iff_self, and_self]

theorem Stable.arrow {P B : Region} (hp : Stable P) (hb : Stable B) :
    Stable (arrow P B) :=
  (hp.binary hb (fun p b => p → b)).cone

/-- Both parities occur beyond every threshold. -/
theorem parity_large (i : Side) (n : Nat) : ∃ k ≥ n, parity k = i := by
  cases i with
  | plus => exact ⟨2*n, by omega, if_pos (by omega)⟩
  | minus => exact ⟨2*n+1, by omega, if_neg (by omega)⟩

def entire (P : Region) (l : Layer) := ∀ w, layer w = l → P w

theorem Stable.limit {P : Region} (p : Stable P) (alln : ∀ n, entire P (.num n)) :
    entire P .lim := by
  obtain ⟨N, hN⟩ := p
  intro w hw
  cases w <;> simp [layer] at hw
  case al => exact (hN N (Nat.le_refl N)).1.mp (alln N (a N) rfl)
  case cl => exact (hN N (Nat.le_refl N)).2.1.mp (alln N (c N) rfl)
  case rl i =>
    obtain ⟨k,hk,e⟩ := parity_large i N
    rw [← e]
    exact (hN k hk).2.2.mp (alln k (r k) rfl)

theorem Stable.every_tail {P : Region} (p : Stable P) : Stable (every P) := by
  obtain ⟨N, h⟩ := prefixes (fun k => entire P (.num k))
  refine ⟨N, ?_⟩
  intro n hn
  have step (x y : World) (ex : layer x = .num n) (ey : layer y = .lim) :
      every P x ↔ every P y := by
    constructor
    · intro hx
      have nums : ∀ k, entire P (.num k) := by
        apply (h n hn).mp
        intro j hj w ew
        exact hx w (by simp [Q, ex, ew, Up]; omega)
      intro w hw
      unfold Q at hw
      rw [ey] at hw
      cases ew : layer w with
      | num m => exact nums m w ew
      | lim => exact p.limit nums w ew
      | bottom => simp [ew, Up] at hw
    · intro hy w hw
      exact hy w (Q.trans (by simp [Q, ey, ex, Up]) hw)
  exact ⟨step _ _ rfl rfl, step _ _ rfl rfl, step _ _ rfl rfl⟩

theorem some_num {P : Region} (hp : Persistent P) {w n} (e : layer w = .num n) :
    someHere P w ↔ P (a n) ∨ P (c n) := by
  constructor
  · rintro ⟨y, ey, py⟩
    rw [e] at ey
    cases y <;> simp [layer] at ey
    · subst n; exact .inl (hp (.branch _) py)
    · subst n; exact .inl py
    · subst n; exact .inr py
  · rintro (ha|hc)
    · exact ⟨a n, e.symm, ha⟩
    · exact ⟨c n, e.symm, hc⟩

theorem some_lim {P : Region} (hp : Persistent P) {w} (e : layer w = .lim) :
    someHere P w ↔ P al ∨ P cl := by
  constructor
  · rintro ⟨y, ey, py⟩
    rw [e] at ey
    cases y <;> simp [layer] at ey
    · exact .inl (hp (.join _) py)
    · exact .inl py
    · exact .inr py
  · rintro (ha|hc)
    · exact ⟨al, e.symm, ha⟩
    · exact ⟨cl, e.symm, hc⟩

theorem Admissible.some_tail {P : Region} (p : Admissible P) : Stable (someHere P) := by
  obtain ⟨N,hN⟩ := p.tail
  refine ⟨N, ?_⟩
  intro n hn
  obtain ⟨ha,hc,_⟩ := hN n hn
  have step (x y) (ex : layer x = .num n) (ey : layer y = .lim) :
      someHere P x ↔ someHere P y := by rw [some_num p.mono ex, some_lim p.mono ey, ha, hc]
  exact ⟨step _ _ rfl rfl, step _ _ rfl rfl, step _ _ rfl rfl⟩

theorem some_up {P : Region} (p : Persistent P) {x y} (e : Q x y)
    (h : someHere P x) : someHere P y := by
  obtain ⟨w, hw, pw⟩ := h
  have q : Up (layer w) (layer y) := hw.symm ▸ (show Up (layer x) (layer y) from e)
  obtain ⟨z, r, hz⟩ := reach q
  exact ⟨z, hz, p r pw⟩

theorem admissible {V : Val} (h : Allowed V) (p : I) : Admissible (eval V p) := by
  induction p with
  | atom x => exact h x
  | bot => exact ⟨fun _ _ _ a => a, 0, fun _ _ => ⟨Iff.rfl, Iff.rfl, Iff.rfl⟩⟩
  | conj p q hp hq =>
    exact ⟨fun _ _ r a => And.intro (hp.mono r a.1) (hq.mono r a.2),
      hp.tail.binary hq.tail And⟩
  | disj p q hp hq =>
    exact ⟨fun _ _ r a => Or.elim a (fun b => .inl (hp.mono r b)) (fun b => .inr (hq.mono r b)),
      hp.tail.binary hq.tail Or⟩
  | imp p q hp hq =>
    exact ⟨fun _ _ r a z e => a z (r.trans e), hp.tail.arrow hq.tail⟩
  | all p hp =>
    exact ⟨fun _ _ r a z e => a z (r.toQ.trans e), hp.tail.every_tail⟩
  | extra p hp => exact ⟨fun _ _ r a => some_up hp.mono r.toQ a, hp.some_tail⟩

end MIPC.Model
