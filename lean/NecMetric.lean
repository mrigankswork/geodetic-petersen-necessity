import NecDefs

/-! From unique geodesics in the subdivided graph to facts about the ten nodes: lemma (P), lemma (*), next hops. -/

namespace GeodeticPetersen
open SimpleGraph

variable {x : Fin 15 → ℕ}

/-- `y` is not an inner point of the segment `e`. -/
def Out (x : Fin 15 → ℕ) (e : Fin 15) (y : SV x) : Prop := ∀ k : Fin (x e), y ≠ .inr ⟨e, k⟩

lemma out_inl (e) (s : Fin 10) : Out x e (.inl s) := fun k => by simp

lemma ends_ne : ∀ e, (ends e).1 ≠ (ends e).2 := by decide

lemma pt_cases (e) (i : ℕ) : (∃ s, pt x e i = .inl s) ∨ ∃ k, pt x e i = .inr ⟨e, k⟩ := by
  unfold pt
  split_ifs
  · exact Or.inl ⟨_, rfl⟩
  · exact Or.inr ⟨_, rfl⟩
  · exact Or.inl ⟨_, rfl⟩

lemma out_pt {e f : Fin 15} (h : e ≠ f) (i : ℕ) : Out x f (pt x e i) := by
  intro k hk
  rcases pt_cases (x := x) e i with ⟨s, hs⟩ | ⟨k', hk'⟩
  · rw [hs] at hk; simp at hk
  · rw [hk'] at hk
    simp only [Sum.inr.injEq, Sigma.mk.injEq] at hk
    exact h hk.1

lemma pt_ne2 (e) (i : ℕ) (hi : i + 1 ≤ x e) : pt x e i ≠ pt x e (i + 2) := by
  have h2 : pt x e (i + 2) = .inl (ends e).2 ∨ ∃ h : i + 1 < x e, pt x e (i + 2) = .inr ⟨e, ⟨i + 1, h⟩⟩ := by
    rcases Nat.lt_or_ge (i + 1) (x e) with h | h
    · exact Or.inr ⟨h, pt_mid e ⟨i + 1, h⟩⟩
    · left; rw [show i + 2 = x e + 1 by omega]; exact pt_last e
  rcases Nat.eq_zero_or_pos i with rfl | h
  · rw [pt_zero]
    rcases h2 with h2 | ⟨_, h2⟩ <;> rw [h2]
    · simpa using ends_ne e
    · simp
  · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
    rw [pt_mid e ⟨j, by omega⟩]
    rcases h2 with h2 | ⟨_, h2⟩ <;> rw [h2]
    · simp
    · simp; omega

lemma seg_shape (hG : Geodetic (Sub x)) (e : Fin 15) (y : SV x) (hy : Out x e y) :
    (∀ i ≤ x e + 1, (Sub x).dist (pt x e i) y = (Sub x).dist (pt x e 0) y + i) ∨
    (∀ i ≤ x e + 1, (Sub x).dist (pt x e i) y + i = (Sub x).dist (pt x e 0) y) ∨
    ∃ a < x e + 1, (∀ i ≤ a, (Sub x).dist (pt x e i) y = (Sub x).dist (pt x e 0) y + i) ∧
      ∀ i, a < i → i ≤ x e + 1 → (Sub x).dist (pt x e i) y + i = (Sub x).dist (pt x e 0) y + 2 * a + 1 := by
  refine shape (fun i => (Sub x).dist (pt x e i) y) (x e + 1) (by omega) ?_ ?_
  · intro i hi
    have ha := step_adj (x := x) e (i := i) (by omega)
    exact ⟨adj_le hG ha.symm y, adj_le hG ha y⟩
  · intro i hi
    have hp : pt x e (i + 1) = .inr ⟨e, ⟨i, by omega⟩⟩ := pt_mid e ⟨i, by omega⟩
    have hne : pt x e (i + 1) ≠ y := fun h => hy ⟨i, by omega⟩ (by rw [← h, hp])
    have h1 := step_adj (x := x) e (i := i) (by omega)
    have h2 := step_adj (x := x) e (i := i + 1) (by omega)
    constructor
    · obtain ⟨w, hw, hd⟩ := closer_exists hG hne
      rw [adj_iff, hp] at hw
      simp only [nbrs, List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl
      · exact Or.inl hd
      · exact Or.inr hd
    · rintro ⟨e1, e2⟩
      exact pt_ne2 e i (by omega) (closer_unique hG h1.symm h2 e1 e2)

/-- Lemma (P), for an arbitrary point `y` that is not inside the segment. -/
lemma tri_out (hG : Geodetic (Sub x)) (e : Fin 15) (y : SV x) (hy : Out x e y) {a b : Fin 10}
    (h : ends e = (a, b) ∨ ends e = (b, a)) :
    (Sub x).dist (.inl b) y = (Sub x).dist (.inl a) y + (x e + 1) ∨
    (Sub x).dist (.inl a) y = (Sub x).dist (.inl b) y + (x e + 1) ∨
    ((x e + 1 + (Sub x).dist (.inl a) y + (Sub x).dist (.inl b) y) % 2 = 1 ∧
      (Sub x).dist (.inl b) y < (Sub x).dist (.inl a) y + (x e + 1) ∧
      (Sub x).dist (.inl a) y < (Sub x).dist (.inl b) y + (x e + 1)) := by
  have key : ∀ A B : ℕ, A = (Sub x).dist (pt x e 0) y → B = (Sub x).dist (pt x e (x e + 1)) y →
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
noncomputable def D (x : Fin 15 → ℕ) (s t : Fin 10) : ℕ := (Sub x).dist (.inl s) (.inl t)

/-- The neighbour of `s` on the segment towards `w` is closer to `t` if the segment starts a geodesic. -/
lemma first_step (hG : Geodetic (Sub x)) {e : Fin 15} {s w t : Fin 10} (h : ends e = (s, w) ∨ ends e = (w, s))
    (hd : D x s t = x e + 1 + D x w t) :
    ∃ p, (Sub x).Adj (.inl s) p ∧ (Sub x).dist p (.inl t) + 1 = (Sub x).dist (.inl s) (.inl t) ∧
      (p = .inl w ∨ ∃ k, p = .inr ⟨e, k⟩) := by
  have hs := seg_shape hG e (.inl t) (out_inl e t)
  have e0 : pt x e 0 = .inl (ends e).1 := pt_zero e
  have e1 : pt x e (x e + 1) = .inl (ends e).2 := pt_last e
  unfold D at hd
  rcases h with h | h <;> rw [h] at e0 e1 <;> simp only at e0 e1
  · refine ⟨pt x e 1, ?_, ?_, ?_⟩
    · have := step_adj (x := x) e (i := 0) (by omega); rwa [e0] at this
    · rcases hs with hs | hs | ⟨a, ha, -, hs⟩
      · have := hs _ le_rfl; rw [e0, e1] at this; omega
      · have := hs 1 (by omega); rwa [e0] at this
      · have := hs _ ha le_rfl; rw [e0, e1] at this; omega
    · rcases Nat.eq_zero_or_pos (x e) with h0 | h0
      · left; rw [h0] at e1; exact e1
      · exact Or.inr ⟨⟨0, h0⟩, pt_mid e ⟨0, h0⟩⟩
  · refine ⟨pt x e (x e), ?_, ?_, ?_⟩
    · have := step_adj (x := x) e (i := x e) le_rfl; rw [e1] at this; exact this.symm
    · rcases hs with hs | hs | ⟨a, ha, -, hs⟩
      · have h1 := hs _ le_rfl; have h2 := hs (x e) (by omega); rw [e1] at h1; rw [e0] at h1 h2; omega
      · have h1 := hs _ le_rfl; rw [e1, e0] at h1; omega
      · have h1 := hs _ ha le_rfl; rw [e0, e1] at h1; omega
    · rcases Nat.eq_zero_or_pos (x e) with h0 | h0
      · left; rw [h0]; exact e0
      · right
        obtain ⟨j, hj⟩ : ∃ j, x e = j + 1 := ⟨x e - 1, by omega⟩
        refine ⟨⟨j, by omega⟩, ?_⟩
        have := pt_mid (x := x) e ⟨j, by omega⟩
        simp only at this
        rw [← this, ← hj]

lemma D_uniq (hG : Geodetic (Sub x)) {s t w w' : Fin 10} (h : PA s w) (h' : PA s w')
    (hd : D x s t = seg x s w + D x w t) (hd' : D x s t = seg x s w' + D x w' t) : w = w' := by
  obtain ⟨e, he⟩ := h
  obtain ⟨e', he'⟩ := h'
  rw [seg_eq he] at hd
  rw [seg_eq he'] at hd'
  obtain ⟨p, p1, p2, p3⟩ := first_step hG he hd
  obtain ⟨q, q1, q2, q3⟩ := first_step hG he' hd'
  have hpq := closer_unique hG p1 q1 p2 q2
  have hne := ends_ne e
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

lemma D_hop (hG : Geodetic (Sub x)) {s t : Fin 10} (h : s ≠ t) : ∃ w, PA s w ∧ D x s t = seg x s w + D x w t := by
  obtain ⟨p, hp, hd⟩ := closer_exists hG (p := (.inl s : SV x)) (y := .inl t) (by simpa using h)
  rw [adj_iff] at hp
  simp only [nbrs, List.mem_flatMap, List.mem_append] at hp
  obtain ⟨e, -, hp | hp⟩ := hp
  · split_ifs at hp with hs
    · simp only [List.mem_singleton] at hp
      subst hp
      refine ⟨(ends e).2, ⟨e, Or.inl (by rw [← hs])⟩, ?_⟩
      rw [seg_eq (e := e) (Or.inl (by rw [← hs]))]
      have e0 : pt x e 0 = .inl s := by rw [pt_zero, hs]
      have e1 := pt_last (x := x) e
      rcases seg_shape hG e (.inl t) (out_inl e t) with h | h | ⟨a, ha, ha1, ha2⟩
      · have := h 1 (by omega); rw [e0] at this; omega
      · have := h _ le_rfl; rw [e0, e1] at this; unfold D; omega
      · rcases Nat.eq_zero_or_pos a with rfl | h0
        · have := ha2 1 (by omega) (by omega); rw [e0] at this; omega
        · have := ha1 1 h0; rw [e0] at this; omega
    · simp at hp
  · split_ifs at hp with hs
    · simp only [List.mem_singleton] at hp
      subst hp
      refine ⟨(ends e).1, ⟨e, Or.inr (by rw [← hs])⟩, ?_⟩
      rw [seg_eq (e := e) (Or.inr (by rw [← hs]))]
      have e0 := pt_zero (x := x) e
      have e1 : pt x e (x e + 1) = .inl s := by rw [pt_last, hs]
      rcases seg_shape hG e (.inl t) (out_inl e t) with h | h | ⟨a, ha, ha1, ha2⟩
      · have := h _ le_rfl; rw [e0, e1] at this; unfold D; omega
      · have h1 := h _ le_rfl; have h2 := h (x e) (by omega); rw [e1] at h1; omega
      · have h1 := ha2 _ ha le_rfl; rw [e1] at h1
        rcases Nat.lt_or_ge a (x e) with h0 | h0
        · have := ha2 (x e) h0 (by omega); omega
        · obtain rfl : a = x e := by omega
          have := ha1 _ le_rfl; omega
    · simp at hp

/-- The contradiction behind lemma (*): a point of `e` leaving towards opposite ends for the two ends of `f`. -/
lemma star_core (hG : Geodetic (Sub x)) {e f : Fin 15} (hef : e ≠ f) {i : ℕ} (hi : i + 1 ≤ x e) {α β : Fin 10}
    (hf : ends f = (α, β) ∨ ends f = (β, α))
    (h1 : (Sub x).dist (pt x e i) (.inl α) + 1 = (Sub x).dist (pt x e (i + 1)) (.inl α))
    (h2 : (Sub x).dist (pt x e (i + 2)) (.inl β) + 1 = (Sub x).dist (pt x e (i + 1)) (.inl β))
    (hpar : (x f + 1 + (Sub x).dist (pt x e (i + 1)) (.inl α) + (Sub x).dist (pt x e (i + 1)) (.inl β)) % 2 = 0) :
    False := by
  have a1 := step_adj (x := x) e (i := i) (by omega)
  have a2 : (Sub x).Adj (pt x e (i + 1)) (pt x e (i + 2)) := step_adj (x := x) e (i := i + 1) (by omega)
  have t0 := tri_out hG f _ (out_pt (x := x) hef (i + 1)) hf
  have t1 := tri_out hG f _ (out_pt (x := x) hef i) hf
  have t2 := tri_out hG f _ (out_pt (x := x) hef (i + 2)) hf
  simp only [SimpleGraph.dist_comm (u := (Sum.inl _ : SV x))] at t0 t1 t2
  have b1 := adj_le hG a1.symm (.inl β)
  have b2 := adj_le hG a2 (.inl α)
  apply pt_ne2 (x := x) e i hi
  rcases t0 with t0 | t0 | t0
  · exact closer_unique hG a1.symm a2 (y := .inl β) (by omega) h2
  · exact closer_unique hG a1.symm a2 (y := .inl α) h1 (by omega)
  · omega

lemma star_e (hG : Geodetic (Sub x)) {e f : Fin 15} (hef : e ≠ f) {u v w z : Fin 10}
    (he : ends e = (u, v)) (hf : ends f = (w, z) ∨ ends f = (z, w))
    (hw : ¬ (D x w v = D x w u + (x e + 1) ∨ D x w u = D x w v + (x e + 1)))
    (hz : ¬ (D x z v = D x z u + (x e + 1) ∨ D x z u = D x z v + (x e + 1)))
    (hu : ¬ (D x u z = D x u w + (x f + 1) ∨ D x u w = D x u z + (x f + 1))) :
    D x u w + D x v z = D x u z + D x v w := by
  have e0 : pt x e 0 = .inl u := by rw [pt_zero, he]
  have e1 : pt x e (x e + 1) = .inl v := by rw [pt_last, he]
  have tu := tri_out hG f (.inl u) (out_inl f u) hf
  unfold D at *
  simp only [SimpleGraph.dist_comm (u := (Sum.inl w : SV x)), SimpleGraph.dist_comm (u := (Sum.inl z : SV x))] at *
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
  have htu : (x f + 1 + (Sub x).dist (.inl u) (.inl w) + (Sub x).dist (.inl u) (.inl z)) % 2 = 1 := by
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

end GeodeticPetersen
