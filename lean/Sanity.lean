import NecMain

/-! Sanity checks written by an AI referee: the hypothesis is satisfiable, and none of the three conclusions holds trivially. -/

namespace GeodeticPetersen
open SimpleGraph

/-- distance certificate gives geodetic -/
lemma geod_of {V : Type*} {G : SimpleGraph V} (d : V → V → ℕ) (h0 : ∀ u, d u u = 0)
    (h1 : ∀ u w y, G.Adj u w → d u y ≤ d w y + 1)
    (h2 : ∀ u y, u ≠ y → ∃! w, G.Adj u w ∧ d w y + 1 = d u y) : Geodetic G := by
  have low : ∀ u y (p : G.Walk u y), d u y ≤ p.length := by
    intro u y p
    induction p with
    | nil => simp [h0]
    | cons h q ih => rename_i a b c; have := h1 a b c h; simp only [Walk.length_cons]; omega
  have ex : ∀ n u y, d u y = n → ∃ p : G.Walk u y, p.length = n := by
    intro n
    induction n with
    | zero =>
      intro u y h
      by_cases hu : u = y
      · subst hu; exact ⟨.nil, rfl⟩
      · obtain ⟨w, ⟨_, hw⟩, _⟩ := h2 u y hu; omega
    | succ n ih =>
      intro u y h
      by_cases hu : u = y
      · subst hu; rw [h0] at h; omega
      · obtain ⟨w, ⟨ha, hw⟩, _⟩ := h2 u y hu
        obtain ⟨q, hq⟩ := ih w y (by omega)
        exact ⟨.cons ha q, by simp [hq]⟩
  have uq : ∀ n u y (p q : G.Walk u y), p.length = n → q.length = n → d u y = n → p = q := by
    intro n
    induction n with
    | zero =>
      intro u y p q hp hq _
      cases p with
      | nil => cases q with
        | nil => rfl
        | cons _ _ => simp at hq
      | cons _ _ => simp at hp
    | succ n ih =>
      intro u y p q hp hq hd
      cases p with
      | nil => simp at hp
      | cons hp1 p1 => cases q with
        | nil => simp at hq
        | cons hq1 q1 =>
          rename_i a b
          simp only [Walk.length_cons, Nat.add_right_cancel_iff] at hp hq
          have hne : u ≠ y := by rintro rfl; rw [h0] at hd; omega
          have la := low _ _ p1
          have lb := low _ _ q1
          have ha := h1 u a y hp1
          have hb := h1 u b y hq1
          have : a = b := (h2 u y hne).unique ⟨hp1, by omega⟩ ⟨hq1, by omega⟩
          subst this
          rw [ih a y p1 q1 hp hq (by omega)]
  intro u y
  obtain ⟨p, hp⟩ := ex _ u y rfl
  have hdist : G.dist u y = d u y := by
    obtain ⟨q, hq⟩ := (p.reachable).exists_walk_length_eq_dist
    have := low _ _ q
    have := G.dist_le p
    omega
  exact ⟨p, by simp [hp, hdist], fun q hq => uq _ u y q p (by simp only at hq; omega) hp rfl⟩

def dt (u v : Fin 10) : ℕ := if u = v then 0 else if PA u v then 1 else 2

abbrev x0 : Fin 15 → ℕ := fun _ => 0

lemma adj0 (u v : Fin 10) : (Sub x0).Adj (.inl u) (.inl v) ↔ PA u v := by
  rw [adj_iff]
  simp only [nbrs, List.mem_flatMap, List.mem_finRange, true_and, List.mem_append]
  constructor
  · rintro ⟨e, h | h⟩
    · split_ifs at h with hv
      · simp [pt, x0] at h; exact ⟨e, Or.inl (by rw [← hv, h])⟩
      · simp at h
    · split_ifs at h with hv
      · simp [pt, x0] at h; exact ⟨e, Or.inr (by rw [← hv, h])⟩
      · simp at h
  · rintro ⟨e, h | h⟩
    · exact ⟨e, Or.inl (by simp [h, pt, x0])⟩
    · exact ⟨e, Or.inr (by simp [h, pt, x0])⟩

lemma d1 : ∀ u w y, PA u w → dt u y ≤ dt w y + 1 := by decide +kernel
lemma d2a : ∀ u y, u ≠ y → ∃ w, PA u w ∧ dt w y + 1 = dt u y := by decide +kernel
lemma d2b : ∀ u y, u ≠ y → ∀ w, PA u w → dt w y + 1 = dt u y → ∀ w', PA u w' → dt w' y + 1 = dt u y → w' = w := by
  decide +kernel

/-- non-vacuity of the hypothesis -/
theorem geod0 : Geodetic (Sub x0) := by
  have el : ∀ z : SV x0, ∃ v, z = .inl v := by
    rintro (v | ⟨e, k⟩)
    · exact ⟨v, rfl⟩
    · exact k.elim0
  let d : SV x0 → SV x0 → ℕ := fun a b => match a, b with
    | .inl u, .inl v => dt u v
    | _, _ => 0
  refine geod_of d ?_ ?_ ?_
  · intro u; obtain ⟨u, rfl⟩ := el u; simp [d, dt]
  · intro u w y h
    obtain ⟨u, rfl⟩ := el u; obtain ⟨w, rfl⟩ := el w; obtain ⟨y, rfl⟩ := el y
    exact d1 u w y ((adj0 u w).1 h)
  · intro u y h
    obtain ⟨u, rfl⟩ := el u; obtain ⟨y, rfl⟩ := el y
    have hne : u ≠ y := fun e => h (by rw [e])
    obtain ⟨w, hw, hd⟩ := d2a u y hne
    refine ⟨.inl w, ⟨(adj0 u w).2 hw, hd⟩, ?_⟩
    rintro w' ⟨hw', hd'⟩
    obtain ⟨w', rfl⟩ := el w'
    rw [d2b u y hne w hw hd w' ((adj0 u w').1 hw') hd']

/-- 5-cycles and 6-cycles exist -/
def c5 : Fin 5 → Fin 10 := ![0,7,3,4,9]
def c6 : Fin 6 → Fin 10 := ![0,7,3,4,2,8]
theorem cyc5_ex : IsCyc c5 := ⟨by decide, by decide⟩
theorem cyc6_ex : IsCyc c6 := ⟨by decide, by decide⟩
example : c5 (4 + 1) = c5 0 := rfl
example : c6 (5 + 1) = c6 0 := rfl

/-- every edge is in PA, seg is a genuine positive length, and seg e = x e + 1 -/
example (x) (e : Fin 15) : seg x (ends e).1 (ends e).2 = x e + 1 := seg_eq (Or.inl rfl)

/-- one inserted vertex: Cond2 and Cond3 are false, hence not geodetic -/
abbrev x1 : Fin 15 → ℕ := Pi.single 1 0 + Pi.single 0 1
lemma cyc5_len : cycLen x1 c5 = 6 := by decide +kernel
lemma n2 : ¬ Cond2 x1 := fun h => by
  have := h c5 cyc5_ex; rw [cyc5_len] at this; exact absurd this (by decide)
def c6' : Fin 6 → Fin 10 := ![3,4,2,8,5,1]
lemma n3 : ¬ Cond3 x1 := by
  intro h
  have hc : IsCyc (![3,5,1,6,2,4] : Fin 6 → Fin 10) := ⟨by decide, by decide⟩
  have := h c6 _ cyc6_ex hc
  revert this
  decide +kernel
theorem notgeo1 : ¬ Geodetic (Sub x1) := fun h => n2 (necessity x1 h).2.1

/-- length along a segment is a genuine walk -/
lemma seg_walk (x) (e : Fin 15) : ∀ i ≤ x e + 1, ∃ p : (Sub x).Walk (.inl (ends e).1) (pt x e i), p.length = i := by
  intro i
  induction i with
  | zero => intro _; exact ⟨.nil, rfl⟩
  | succ i ih => intro hi; obtain ⟨p, hp⟩ := ih (by omega); exact ⟨p.concat (step_adj e (by omega)), by simp [hp]⟩
lemma seg_dist_le (x) {u v : Fin 10} (h : PA u v) : ∃ p : (Sub x).Walk (.inl u) (.inl v), p.length = seg x u v := by
  obtain ⟨e, h⟩ := h
  rw [seg_eq h]
  obtain ⟨p, hp⟩ := seg_walk x e (x e + 1) le_rfl
  rcases h with h | h
  · exact ⟨p.copy (by rw [h]) (by rw [pt_last, h]), by simp [hp]⟩
  · exact ⟨(p.copy (by rw [h]) (by rw [pt_last, h])).reverse, by simp [hp]⟩
/-- Cond1 = geodesic: some walk of two segments realises the distance, and always dist <= -/
lemma dist_le2 (x) {u v w : Fin 10} (h : PA u v) (h' : PA v w) : (Sub x).dist (.inl u) (.inl w) ≤ seg x u v + seg x v w := by
  obtain ⟨p, hp⟩ := seg_dist_le x h; obtain ⟨q, hq⟩ := seg_dist_le x h'
  have := (Sub x).dist_le (p.append q); simp [hp, hq] at this; omega

/-- Cond1 fails for a long edge: path 7-0-8 of length 11 versus 7-3-5-8 etc -/
abbrev x2 : Fin 15 → ℕ := Pi.single 0 9
theorem n1 : ¬ Cond1 x2 := by
  intro h
  have h1 := h 7 0 8 (by decide) (by decide) (by decide)
  have a : PA 7 3 := by decide
  have b : PA 3 5 := by decide
  have c : PA 5 8 := by decide
  obtain ⟨p, hp⟩ := seg_dist_le x2 a; obtain ⟨q, hq⟩ := seg_dist_le x2 b; obtain ⟨r, hr⟩ := seg_dist_le x2 c
  have := (Sub x2).dist_le ((p.append q).append r)
  simp only [Walk.length_append, hp, hq, hr, h1] at this
  revert this
  decide +kernel

/-- the conclusion at x = 0 -/
example : Cond1 x0 ∧ Cond2 x0 ∧ Cond3 x0 := necessity x0 geod0
/-- mutations disproved -/
theorem mutEven : ¬ ∀ x, Geodetic (Sub x) → ∀ c : Fin 5 → Fin 10, IsCyc c → Even (cycLen x c) := by
  intro h; have := h x0 geod0 c5 cyc5_ex; revert this
  have : cycLen x0 c5 = 5 := by decide +kernel
  rw [this]; decide
theorem mutNoNe : ¬ ∀ x, Geodetic (Sub x) → ∀ u v w, PA u v → PA v w → (Sub x).dist (.inl u) (.inl w) = seg x u v + seg x v w := by
  intro h; have := h x0 geod0 0 7 0 (by decide) (by decide)
  rw [SimpleGraph.dist_self] at this; revert this; decide +kernel
theorem conn (x) : ∀ u v, ∃ p : (Sub x).Walk u v, p.length = (Sub x).dist u v := by
  have hb : ∀ u : SV x, (Sub x).Reachable (.inl 0) u := by
    have hz : ∀ v : Fin 10, (Sub x).Reachable (.inl 0) (.inl v) := by
      intro v
      rcases eq_or_ne 0 v with rfl | h
      · exact .refl _
      by_cases hp : PA 0 v
      · exact (seg_dist_le x hp).choose.reachable
      · obtain ⟨z, h1, h2⟩ := diam2 0 v h hp
        exact (seg_dist_le x h1).choose.reachable.trans (seg_dist_le x h2).choose.reachable
    rintro (v | ⟨e, k⟩)
    · exact hz v
    · rw [← pt_mid e k]
      exact (hz _).trans (seg_walk x e (k + 1) (by omega)).choose.reachable
  exact fun u v => ((hb u).symm.trans (hb v)).exists_walk_length_eq_dist
/-- dropping uniqueness of the geodesic makes each conclusion false -/
theorem mutConn : ¬ (∀ x, (∀ u v, ∃ p : (Sub x).Walk u v, p.length = (Sub x).dist u v) → Cond1 x) ∧
    ¬ (∀ x, (∀ u v, ∃ p : (Sub x).Walk u v, p.length = (Sub x).dist u v) → Cond2 x) ∧
    ¬ (∀ x, (∀ u v, ∃ p : (Sub x).Walk u v, p.length = (Sub x).dist u v) → Cond3 x) :=
  ⟨fun h => n1 (h _ (conn _)), fun h => n2 (h _ (conn _)), fun h => n3 (h _ (conn _))⟩
end GeodeticPetersen
#print axioms GeodeticPetersen.geod0
#print axioms GeodeticPetersen.mutConn
#print axioms GeodeticPetersen.notgeo1
