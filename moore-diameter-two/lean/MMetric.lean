import MBase

/-! From unique geodesics in the subdivided graph to facts about the nodes: lemma (P), lemma (*), next hops. (The same arguments as in
the separate Lean proof for the Petersen graph, for an arbitrary graph.) -/

namespace GeodeticMoore
open SimpleGraph

lemma adj_le {V : Type*} {G : SimpleGraph V} (hG : Geodetic G) {a b : V} (h : G.Adj a b) (y : V) :
    G.dist a y ≤ G.dist b y + 1 := by
  obtain ⟨p, hp, -⟩ := hG b y
  have := SimpleGraph.dist_le (SimpleGraph.Walk.cons h p)
  simpa [hp] using this

lemma closer_exists {V : Type*} {G : SimpleGraph V} (hG : Geodetic G) {p y : V} (h : p ≠ y) :
    ∃ w, G.Adj p w ∧ G.dist w y + 1 = G.dist p y := by
  obtain ⟨q, hq, -⟩ := hG p y
  cases q with
  | nil => exact absurd rfl h
  | @cons _ w _ ha q =>
    refine ⟨w, ha, ?_⟩
    have h1 := SimpleGraph.dist_le q
    have h2 := adj_le hG ha y
    simp only [SimpleGraph.Walk.length_cons] at hq
    omega

lemma closer_unique {V : Type*} {G : SimpleGraph V} (hG : Geodetic G) {p y a b : V} (ha : G.Adj p a) (hb : G.Adj p b)
    (h1 : G.dist a y + 1 = G.dist p y) (h2 : G.dist b y + 1 = G.dist p y) : a = b := by
  obtain ⟨qa, hqa, -⟩ := hG a y
  obtain ⟨qb, hqb, -⟩ := hG b y
  have := (hG p y).unique (y₁ := .cons ha qa) (y₂ := .cons hb qb) (by simp [hqa, h1]) (by simp [hqb, h2])
  simpa using congrArg (fun w => w.getVert 1) this

/-- The shape of a distance function along a path of length `L` all of whose inner points have one closer neighbour. -/
lemma shape (g : ℕ → ℕ) (L : ℕ) (hL : 1 ≤ L) (h1 : ∀ i < L, g (i + 1) ≤ g i + 1 ∧ g i ≤ g (i + 1) + 1)
    (h2 : ∀ i, i + 1 < L → (g i + 1 = g (i + 1) ∨ g (i + 2) + 1 = g (i + 1)) ∧
      ¬ (g i + 1 = g (i + 1) ∧ g (i + 2) + 1 = g (i + 1))) :
    (∀ i ≤ L, g i = g 0 + i) ∨ (∀ i ≤ L, g i + i = g 0) ∨
    ∃ a < L, (∀ i ≤ a, g i = g 0 + i) ∧ ∀ i, a < i → i ≤ L → g i + i = g 0 + 2 * a + 1 := by
  have down : ∀ a < L, g (a + 1) ≤ g a → ∀ i, a < i → i ≤ L → g i + i = g (a + 1) + (a + 1) := by
    intro a ha hle i hai hiL
    obtain ⟨k, rfl⟩ : ∃ k, i = a + 1 + k := ⟨i - (a + 1), by omega⟩
    have key : ∀ k, a + 1 + k ≤ L → g (a + 1 + k) + (a + 1 + k) = g (a + 1) + (a + 1) ∧ g (a + 1 + k) ≤ g (a + k) := by
      intro k
      induction k with
      | zero => intro _; exact ⟨rfl, hle⟩
      | succ k ih =>
        intro hk
        obtain ⟨e1, e2⟩ := ih (by omega)
        have := (h2 (a + k) (by omega)).1
        rw [show a + k + 1 = a + 1 + k by ring, show a + k + 2 = a + 1 + (k + 1) by ring] at this
        rw [show a + (k + 1) = a + 1 + k by ring]
        constructor <;> omega
    exact (key k (by omega)).1
  by_cases hall : ∀ i ≤ L, g i = g 0 + i
  · exact Or.inl hall
  right
  push Not at hall
  classical
  obtain ⟨hbL, hb⟩ := Nat.find_spec hall
  set b := Nat.find hall with hbdef
  have hmin : ∀ i < b, g i = g 0 + i := fun i hi => by
    by_contra hne
    exact Nat.find_min hall hi ⟨by omega, hne⟩
  have hb0 : b ≠ 0 := fun h => by rw [h] at hb; simp at hb
  obtain ⟨a, hab⟩ : ∃ a, b = a + 1 := ⟨b - 1, by omega⟩
  rw [hab] at hb hbL hmin
  have hga := hmin a (by omega)
  have hs := h1 a (by omega)
  have hd := down a (by omega) (by omega)
  rcases Nat.eq_zero_or_pos a with rfl | hapos
  · rcases Nat.lt_or_ge (g 1) (g 0) with hlt | hge
    · left
      intro i hi
      rcases Nat.eq_zero_or_pos i with rfl | hi0
      · rfl
      · have := hd i hi0 hi; simp only [zero_add] at this hs; omega
    · right
      refine ⟨0, by omega, fun i hi => by rw [Nat.le_zero.1 hi]; rfl, fun i hi hiL => ?_⟩
      have := hd i hi hiL; simp only [zero_add] at this hs hb; omega
  · right
    obtain ⟨c, rfl⟩ : ∃ c, a = c + 1 := ⟨a - 1, by omega⟩
    have h3 := (h2 c (by omega)).2
    have hgc := hmin c (by omega)
    refine ⟨c + 1, by omega, fun i hi => hmin i (by omega), fun i hi hiL => ?_⟩
    have := hd i hi hiL
    rw [show c + 1 + 1 = c + 2 by ring] at *
    omega

/-! ## Along a segment -/

variable {V E : Type*} {ends : E → V × V} {x : E → ℕ}

/-- `y` is not an inner point of the segment `e`. -/
def Out (x : E → ℕ) (e : E) (y : SV V x) : Prop := ∀ k : Fin (x e), y ≠ .inr ⟨e, k⟩

lemma out_inl (e) (s : V) : Out x e (.inl s) := fun k => by simp

lemma pt_cases (e) (i : ℕ) : (∃ s, pt ends x e i = .inl s) ∨ ∃ k, pt ends x e i = .inr ⟨e, k⟩ := by
  unfold pt
  split_ifs
  · exact Or.inl ⟨_, rfl⟩
  · exact Or.inr ⟨_, rfl⟩
  · exact Or.inl ⟨_, rfl⟩

lemma out_pt {e f : E} (h : e ≠ f) (i : ℕ) : Out x f (pt ends x e i) := by
  intro k hk
  rcases pt_cases (ends := ends) (x := x) e i with ⟨s, hs⟩ | ⟨k', hk'⟩
  · rw [hs] at hk; simp at hk
  · rw [hk'] at hk
    simp only [Sum.inr.injEq, Sigma.mk.injEq] at hk
    exact h hk.1

variable [hS : Simple ends]

lemma pt_ne2 (e) (i : ℕ) (hi : i + 1 ≤ x e) : pt ends x e i ≠ pt ends x e (i + 2) := by
  have h2 : pt ends x e (i + 2) = .inl (ends e).2 ∨ ∃ h : i + 1 < x e, pt ends x e (i + 2) = .inr ⟨e, ⟨i + 1, h⟩⟩ := by
    rcases Nat.lt_or_ge (i + 1) (x e) with h | h
    · exact Or.inr ⟨h, pt_mid e ⟨i + 1, h⟩⟩
    · left; rw [show i + 2 = x e + 1 by omega]; exact pt_last e
  rcases Nat.eq_zero_or_pos i with rfl | h
  · rw [pt_zero]
    rcases h2 with h2 | ⟨_, h2⟩ <;> rw [h2]
    · simpa using hS.ne e
    · simp
  · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
    rw [pt_mid e ⟨j, by omega⟩]
    rcases h2 with h2 | ⟨_, h2⟩ <;> rw [h2]
    · simp
    · simp; omega

lemma seg_shape (hG : Geodetic (Sub ends x)) (e : E) (y : SV V x) (hy : Out x e y) :
    (∀ i ≤ x e + 1, (Sub ends x).dist (pt ends x e i) y = (Sub ends x).dist (pt ends x e 0) y + i) ∨
    (∀ i ≤ x e + 1, (Sub ends x).dist (pt ends x e i) y + i = (Sub ends x).dist (pt ends x e 0) y) ∨
    ∃ a < x e + 1, (∀ i ≤ a, (Sub ends x).dist (pt ends x e i) y = (Sub ends x).dist (pt ends x e 0) y + i) ∧
      ∀ i, a < i → i ≤ x e + 1 → (Sub ends x).dist (pt ends x e i) y + i = (Sub ends x).dist (pt ends x e 0) y + 2 * a + 1 := by
  refine shape (fun i => (Sub ends x).dist (pt ends x e i) y) (x e + 1) (by omega) ?_ ?_
  · intro i hi
    have ha := step_adj (ends := ends) (x := x) e (i := i) (by omega)
    exact ⟨adj_le hG ha.symm y, adj_le hG ha y⟩
  · intro i hi
    have hp : pt ends x e (i + 1) = .inr ⟨e, ⟨i, by omega⟩⟩ := pt_mid e ⟨i, by omega⟩
    have hne : pt ends x e (i + 1) ≠ y := fun h => hy ⟨i, by omega⟩ (by rw [← h, hp])
    have h1 := step_adj (ends := ends) (x := x) e (i := i) (by omega)
    have h2 := step_adj (ends := ends) (x := x) e (i := i + 1) (by omega)
    constructor
    · obtain ⟨w, hw, hd⟩ := closer_exists hG hne
      rw [hp] at hw
      rcases adj_mid hw with rfl | rfl
      · exact Or.inl hd
      · exact Or.inr hd
    · rintro ⟨e1, e2⟩
      exact pt_ne2 e i (by omega) (closer_unique hG h1.symm h2 e1 e2)

/-- Lemma (P), for an arbitrary point `y` that is not inside the segment. -/
lemma tri_out (hG : Geodetic (Sub ends x)) (e : E) (y : SV V x) (hy : Out x e y) {a b : V}
    (h : ends e = (a, b) ∨ ends e = (b, a)) :
    (Sub ends x).dist (.inl b) y = (Sub ends x).dist (.inl a) y + (x e + 1) ∨
    (Sub ends x).dist (.inl a) y = (Sub ends x).dist (.inl b) y + (x e + 1) ∨
    ((x e + 1 + (Sub ends x).dist (.inl a) y + (Sub ends x).dist (.inl b) y) % 2 = 1 ∧
      (Sub ends x).dist (.inl b) y < (Sub ends x).dist (.inl a) y + (x e + 1) ∧
      (Sub ends x).dist (.inl a) y < (Sub ends x).dist (.inl b) y + (x e + 1)) := by
  have key : ∀ A B : ℕ, A = (Sub ends x).dist (pt ends x e 0) y → B = (Sub ends x).dist (pt ends x e (x e + 1)) y →
      (B = A + (x e + 1) ∨ A = B + (x e + 1) ∨
        ((x e + 1 + A + B) % 2 = 1 ∧ B < A + (x e + 1) ∧ A < B + (x e + 1))) := by
    rintro A B rfl rfl
    rcases seg_shape hG e y hy with h | h | ⟨a, ha, -, h⟩
    · exact Or.inl (h _ le_rfl)
    · exact Or.inr (Or.inl (h _ le_rfl).symm)
    · have := h (x e + 1) ha le_rfl; omega
  rw [pt_zero, pt_last] at key
  rcases h with h | h
  · have := key _ _ rfl rfl; rw [h] at this; exact this
  · have := key _ _ rfl rfl; rw [h] at this
    rcases this with h | h | ⟨h1, h2, h3⟩
    · exact Or.inr (Or.inl h)
    · exact Or.inl h
    · exact Or.inr (Or.inr ⟨by simp only at h1; omega, h3, h2⟩)

/-- The distance between two nodes. -/
noncomputable def D (ends : E → V × V) (x : E → ℕ) (s t : V) : ℕ := (Sub ends x).dist (.inl s) (.inl t)

/-- The neighbour of `s` on the segment towards `w` is closer to `t` if the segment starts a geodesic. -/
lemma first_step (hG : Geodetic (Sub ends x)) {e : E} {s w t : V} (h : ends e = (s, w) ∨ ends e = (w, s))
    (hd : D ends x s t = x e + 1 + D ends x w t) :
    ∃ p, (Sub ends x).Adj (.inl s) p ∧ (Sub ends x).dist p (.inl t) + 1 = (Sub ends x).dist (.inl s) (.inl t) ∧
      (p = .inl w ∨ ∃ k, p = .inr ⟨e, k⟩) := by
  have hs := seg_shape hG e (.inl t) (out_inl e t)
  have e0 : pt ends x e 0 = .inl (ends e).1 := pt_zero e
  have e1 : pt ends x e (x e + 1) = .inl (ends e).2 := pt_last e
  unfold D at hd
  rcases h with h | h <;> rw [h] at e0 e1 <;> simp only at e0 e1
  · refine ⟨pt ends x e 1, ?_, ?_, ?_⟩
    · have := step_adj (ends := ends) (x := x) e (i := 0) (by omega); rwa [e0] at this
    · rcases hs with hs | hs | ⟨a, ha, -, hs⟩
      · have := hs _ le_rfl; rw [e0, e1] at this; omega
      · have := hs 1 (by omega); rwa [e0] at this
      · have := hs _ ha le_rfl; rw [e0, e1] at this; omega
    · rcases Nat.eq_zero_or_pos (x e) with h0 | h0
      · left; rw [h0] at e1; exact e1
      · exact Or.inr ⟨⟨0, h0⟩, pt_mid e ⟨0, h0⟩⟩
  · refine ⟨pt ends x e (x e), ?_, ?_, ?_⟩
    · have := step_adj (ends := ends) (x := x) e (i := x e) le_rfl; rw [e1] at this; exact this.symm
    · rcases hs with hs | hs | ⟨a, ha, -, hs⟩
      · have h1 := hs _ le_rfl; have h2 := hs (x e) (by omega); rw [e1] at h1; rw [e0] at h1 h2; omega
      · have h1 := hs _ le_rfl; rw [e1, e0] at h1; omega
      · have h1 := hs _ ha le_rfl; rw [e0, e1] at h1; omega
    · rcases Nat.eq_zero_or_pos (x e) with h0 | h0
      · left; rw [h0]; exact e0
      · right
        obtain ⟨j, hj⟩ : ∃ j, x e = j + 1 := ⟨x e - 1, by omega⟩
        refine ⟨⟨j, by omega⟩, ?_⟩
        have := pt_mid (ends := ends) (x := x) e ⟨j, by omega⟩
        simp only at this
        rw [← this, ← hj]

lemma D_uniq (hG : Geodetic (Sub ends x)) {s t w w' : V} (h : PA ends s w) (h' : PA ends s w')
    (hd : D ends x s t = seg ends x s w + D ends x w t) (hd' : D ends x s t = seg ends x s w' + D ends x w' t) : w = w' := by
  obtain ⟨e, he⟩ := h
  obtain ⟨e', he'⟩ := h'
  rw [seg_eq he] at hd
  rw [seg_eq he'] at hd'
  obtain ⟨p, p1, p2, p3⟩ := first_step hG he hd
  obtain ⟨q, q1, q2, q3⟩ := first_step hG he' hd'
  have hpq := closer_unique hG p1 q1 p2 q2
  have hne := hS.ne e
  rcases p3 with rfl | ⟨k, rfl⟩ <;> rcases q3 with rfl | ⟨k', rfl⟩
  · simpa using hpq
  · simp at hpq
  · simp at hpq
  · simp only [Sum.inr.injEq, Sigma.mk.injEq] at hpq
    obtain ⟨rfl, -⟩ := hpq
    rcases he with he | he <;> rcases he' with he' | he' <;> rw [he] at he' hne <;>
      simp only [Prod.mk.injEq] at he' hne
    · exact he'.2
    · exact absurd he'.2.symm hne
    · exact absurd he'.1 hne
    · exact he'.1

lemma D_hop (hG : Geodetic (Sub ends x)) {s t : V} (h : s ≠ t) : ∃ w, PA ends s w ∧ D ends x s t = seg ends x s w + D ends x w t := by
  obtain ⟨p, hp, hd⟩ := closer_exists hG (p := (.inl s : SV V x)) (y := .inl t) (by simpa using h)
  obtain ⟨e, ⟨hs, rfl⟩ | ⟨hs, rfl⟩⟩ := adj_node hp
  · refine ⟨(ends e).2, ⟨e, Or.inl (by rw [← hs])⟩, ?_⟩
    rw [seg_eq (e := e) (Or.inl (by rw [← hs]))]
    have e0 : pt ends x e 0 = .inl s := by rw [pt_zero, hs]
    have e1 := pt_last (ends := ends) (x := x) e
    rcases seg_shape hG e (.inl t) (out_inl e t) with h | h | ⟨a, ha, ha1, ha2⟩
    · have := h 1 (by omega); rw [e0] at this; omega
    · have := h _ le_rfl; rw [e0, e1] at this; unfold D; omega
    · rcases Nat.eq_zero_or_pos a with rfl | h0
      · have := ha2 1 (by omega) (by omega); rw [e0] at this; omega
      · have := ha1 1 h0; rw [e0] at this; omega
  · refine ⟨(ends e).1, ⟨e, Or.inr (by rw [← hs])⟩, ?_⟩
    rw [seg_eq (e := e) (Or.inr (by rw [← hs]))]
    have e0 := pt_zero (ends := ends) (x := x) e
    have e1 : pt ends x e (x e + 1) = .inl s := by rw [pt_last, hs]
    rcases seg_shape hG e (.inl t) (out_inl e t) with h | h | ⟨a, ha, ha1, ha2⟩
    · have := h _ le_rfl; rw [e0, e1] at this; unfold D; omega
    · have h1 := h _ le_rfl; have h2 := h (x e) (by omega); rw [e1] at h1; omega
    · have h1 := ha2 _ ha le_rfl; rw [e1] at h1
      rcases Nat.lt_or_ge a (x e) with h0 | h0
      · have := ha2 (x e) h0 (by omega); omega
      · obtain rfl : a = x e := by omega
        have := ha1 _ le_rfl; omega

/-- The contradiction behind lemma (*): a point of `e` leaving towards opposite ends for the two ends of `f`. -/
lemma star_core (hG : Geodetic (Sub ends x)) {e f : E} (hef : e ≠ f) {i : ℕ} (hi : i + 1 ≤ x e) {α β : V}
    (hf : ends f = (α, β) ∨ ends f = (β, α))
    (h1 : (Sub ends x).dist (pt ends x e i) (.inl α) + 1 = (Sub ends x).dist (pt ends x e (i + 1)) (.inl α))
    (h2 : (Sub ends x).dist (pt ends x e (i + 2)) (.inl β) + 1 = (Sub ends x).dist (pt ends x e (i + 1)) (.inl β))
    (hpar : (x f + 1 + (Sub ends x).dist (pt ends x e (i + 1)) (.inl α) + (Sub ends x).dist (pt ends x e (i + 1)) (.inl β)) % 2 = 0) :
    False := by
  have a1 := step_adj (ends := ends) (x := x) e (i := i) (by omega)
  have a2 : (Sub ends x).Adj (pt ends x e (i + 1)) (pt ends x e (i + 2)) := step_adj (ends := ends) (x := x) e (i := i + 1) (by omega)
  have t0 := tri_out hG f _ (out_pt (ends := ends) (x := x) hef (i + 1)) hf
  have t1 := tri_out hG f _ (out_pt (ends := ends) (x := x) hef i) hf
  have t2 := tri_out hG f _ (out_pt (ends := ends) (x := x) hef (i + 2)) hf
  simp only [SimpleGraph.dist_comm (u := (Sum.inl _ : SV V x))] at t0 t1 t2
  have b1 := adj_le hG a1.symm (.inl β)
  have b2 := adj_le hG a2 (.inl α)
  apply pt_ne2 (ends := ends) (x := x) e i hi
  rcases t0 with t0 | t0 | t0
  · exact closer_unique hG a1.symm a2 (y := .inl β) (by omega) h2
  · exact closer_unique hG a1.symm a2 (y := .inl α) h1 (by omega)
  · omega

lemma star_e (hG : Geodetic (Sub ends x)) {e f : E} (hef : e ≠ f) {u v w z : V}
    (he : ends e = (u, v)) (hf : ends f = (w, z) ∨ ends f = (z, w))
    (hw : ¬ (D ends x w v = D ends x w u + (x e + 1) ∨ D ends x w u = D ends x w v + (x e + 1)))
    (hz : ¬ (D ends x z v = D ends x z u + (x e + 1) ∨ D ends x z u = D ends x z v + (x e + 1)))
    (hu : ¬ (D ends x u z = D ends x u w + (x f + 1) ∨ D ends x u w = D ends x u z + (x f + 1))) :
    D ends x u w + D ends x v z = D ends x u z + D ends x v w := by
  have e0 : pt ends x e 0 = .inl u := by rw [pt_zero, he]
  have e1 : pt ends x e (x e + 1) = .inl v := by rw [pt_last, he]
  have tu := tri_out hG f (.inl u) (out_inl f u) hf
  unfold D at *
  simp only [SimpleGraph.dist_comm (u := (Sum.inl w : SV V x)), SimpleGraph.dist_comm (u := (Sum.inl z : SV V x))] at *
  have sw := seg_shape hG e (.inl w) (out_inl e w)
  have sz := seg_shape hG e (.inl z) (out_inl e z)
  rw [e0] at sw sz
  rcases sw with sw | sw | ⟨a, ha, a1, a2⟩
  · have := sw _ le_rfl; rw [e1] at this; exact absurd (Or.inl this) hw
  · have := sw _ le_rfl; rw [e1] at this; exact absurd (Or.inr this.symm) hw
  rcases sz with sz | sz | ⟨b, hb, b1, b2⟩
  · have := sz _ le_rfl; rw [e1] at this; exact absurd (Or.inl this) hz
  · have := sz _ le_rfl; rw [e1] at this; exact absurd (Or.inr this.symm) hz
  have aL := a2 _ ha le_rfl
  have bL := b2 _ hb le_rfl
  rw [e1] at aL bL
  have htu : (x f + 1 + (Sub ends x).dist (.inl u) (.inl w) + (Sub ends x).dist (.inl u) (.inl z)) % 2 = 1 := by
    rcases tu with h | h | h
    · exact absurd (Or.inl h) hu
    · exact absurd (Or.inr h) hu
    · exact h.1
  rcases Nat.lt_trichotomy a b with hab | hab | hab
  · exfalso
    obtain ⟨c, rfl⟩ : ∃ c, b = c + 1 := ⟨b - 1, by omega⟩
    have p1 := b1 c (by omega); have p2 := b1 (c + 1) le_rfl
    have q1 := a2 (c + 1) hab (by omega); have q2 := a2 (c + 2) (by omega) (by omega)
    exact star_core hG hef (i := c) (by omega) (hf.symm) (by omega) (by omega) (by omega)
  · subst hab; omega
  · exfalso
    obtain ⟨c, rfl⟩ : ∃ c, a = c + 1 := ⟨a - 1, by omega⟩
    have p1 := a1 c (by omega); have p2 := a1 (c + 1) le_rfl
    have q1 := b2 (c + 1) hab (by omega); have q2 := b2 (c + 2) (by omega) (by omega)
    exact star_core hG hef (i := c) (by omega) hf (by omega) (by omega) (by omega)


end GeodeticMoore
