import NecB4

/-! The three conditions, and the main theorem. -/

namespace GeodeticPetersen

variable {l D : Fin 10 → Fin 10 → ℕ} {x : Fin 15 → ℕ}

/-- 1 if `e` joins `u` and `v`, else 0. -/
def joins (e : Fin 15) (u v : Fin 10) : ℕ := if ends e = (u, v) ∨ ends e = (v, u) then 1 else 0

/-- 1 if both ends of `e` avoid `y` and its neighbours, else 0. -/
def far (y : Fin 10) (e : Fin 15) : ℕ :=
  if y ≠ (ends e).1 ∧ ¬ PA y (ends e).1 ∧ y ≠ (ends e).2 ∧ ¬ PA y (ends e).2 then 1 else 0

/-- Total length of the 6-cycle avoiding `y` and its neighbours. -/
def S6 (x : Fin 15 → ℕ) (y : Fin 10) : ℕ := ∑ e, far y e * (x e + 1)

lemma seg_joins (u v : Fin 10) : seg x u v = ∑ e, joins e u v * (x e + 1) := by
  unfold seg joins
  exact Finset.sum_congr rfl fun e _ => by split_ifs <;> simp

lemma sum_S6 {c0 c1 c2 c3 c4 c5 y : Fin 10} (h : ∀ e, joins e c0 c1 + joins e c1 c2 + joins e c2 c3 + joins e c3 c4 +
    joins e c4 c5 + joins e c5 c0 = far y e) :
    seg x c0 c1 + seg x c1 c2 + seg x c2 c3 + seg x c3 c4 + seg x c4 c5 + seg x c5 c0 = S6 x y := by
  simp only [seg_joins, S6, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [← h e]; ring

set_option synthInstance.maxHeartbeats 400000 in
set_option synthInstance.maxSize 4096 in
/-- Every 6-cycle is the one avoiding some node and its neighbours. -/
lemma six_center : ∀ c0 c1, PA c0 c1 → ∀ c2, PA c1 c2 → c0 ≠ c2 → ∀ c3, PA c2 c3 → c1 ≠ c3 → ∀ c4, PA c3 c4 →
    c2 ≠ c4 → ∀ c5, PA c4 c5 → PA c5 c0 → c3 ≠ c5 → c4 ≠ c0 → c5 ≠ c1 → ∃ y, ∀ e, joins e c0 c1 + joins e c1 c2 +
      joins e c2 c3 + joins e c3 c4 + joins e c4 c5 + joins e c5 c0 = far y e := by decide +kernel

set_option synthInstance.maxHeartbeats 400000 in
set_option synthInstance.maxSize 4096 in
/-- Adjacent centres have 6-cycles sharing a pair of opposite segments. -/
lemma six_link : ∀ y y', PA y y' → ∃ c2, PA y' c2 ∧ c2 ≠ y ∧ ∃ c5, PA y' c5 ∧ c5 ≠ y ∧ c5 ≠ c2 ∧
    ∃ c0, PA c5 c0 ∧ c0 ≠ y' ∧ ∃ c1, PA c0 c1 ∧ PA c1 c2 ∧ ∃ c3, PA c2 c3 ∧ c3 ≠ y' ∧ c3 ≠ c1 ∧
    ∃ c4, PA c3 c4 ∧ PA c4 c5 ∧ ∃ m, PA c0 m ∧ PA m c3 ∧ ∃ n, PA c1 n ∧ PA n c4 ∧
    (c0 ≠ c2 ∧ c1 ≠ m ∧ c5 ≠ c1 ∧ c0 ≠ n ∧ c0 ≠ c3 ∧ c1 ≠ c4 ∧ c0 ≠ c4 ∧ c5 ≠ c3 ∧ m ≠ c4) ∧
    (∀ e, joins e c0 c1 + joins e c1 c2 + joins e c2 c3 + joins e c3 c4 + joins e c4 c5 + joins e c5 c0 = far y e) ∧
    (∀ e, joins e c0 c1 + joins e c1 n + joins e n c4 + joins e c4 c3 + joins e c3 m + joins e m c0 = far y' e) := by
  decide +kernel

lemma S6_adj (hS : Sys (seg x) D) {y y' : Fin 10} (h : PA y y') : S6 x y = S6 x y' := by
  obtain ⟨c2, -, -, c5, -, -, -, c0, h50, -, c1, h01, h12, c3, h23, -, n31, c4, h34, h45, m, h0m, hm3, n, h1n, hn4,
    ⟨n02, n1m, n51, n0n, n03, n14, n04, n53, nm4⟩, e1, e2⟩ := six_link y y' h
  rw [← sum_S6 e1, ← sum_S6 e2]
  have d1 := hS.turn h0m hm3 n03
  have d2 := hS.turn h1n hn4 n14
  have d3 := hS.turn (PA_symm h50) (PA_symm h45) n04
  have d4 := hS.turn h12 h23 n31.symm
  have f : ∀ a b p r, PA a p → PA a b → p ≠ b → PA p r → D a r = seg x a p + seg x p r → D a r = seg x a b + D b r → False := by
    intro a b p r hap hab hne hpr h1 h2
    exact hS.no2 hap hab hne (t := r) (by rw [hS.edge hpr]; exact h1) h2
  have s := hS.star c0 c1 c3 c4 h01 h34 (by
    rintro (⟨h, -⟩ | ⟨h, -⟩)
    · exact n03 h
    · exact n04 h) (by
    rintro (h | h)
    · exact f c1 c0 c2 c3 h12 (PA_symm h01) n02.symm h23 d4 (by
        rw [hS.dsymm c1 c3, h, hS.dsymm c3 c0, hS.lsymm c1 c0]; omega)
    · exact f c0 c1 m c3 h0m h01 n1m.symm hm3 d1 (by rw [hS.dsymm c0 c3, h, hS.dsymm c3 c1]; omega)) (by
    rintro (h | h)
    · exact f c1 c0 n c4 h1n (PA_symm h01) n0n.symm hn4 d2 (by
        rw [hS.dsymm c1 c4, h, hS.dsymm c4 c0, hS.lsymm c1 c0]; omega)
    · exact f c0 c1 c5 c4 (PA_symm h50) h01 n51 (PA_symm h45) d3 (by
        rw [hS.dsymm c0 c4, h, hS.dsymm c4 c1]; omega)) (by
    rintro (h | h)
    · exact f c4 c3 c5 c0 h45 (PA_symm h34) n53 h50
        (by rw [hS.dsymm c4 c0, d3, hS.lsymm c4 c5, hS.lsymm c5 c0]; omega)
        (by rw [hS.dsymm c4 c0, h, hS.dsymm c3 c0, hS.lsymm c4 c3]; omega)
    · exact f c3 c4 m c0 (PA_symm hm3) h34 nm4 (PA_symm h0m)
        (by rw [hS.dsymm c3 c0, d1, hS.lsymm c3 m, hS.lsymm m c0]; omega)
        (by rw [hS.dsymm c3 c0, h, hS.dsymm c4 c0]; omega))
  have t1 := hS.lsymm c4 c3; have t2 := hS.lsymm c3 m; have t3 := hS.lsymm m c0; have t4 := hS.lsymm c5 c0
  have t5 := hS.lsymm c4 c5
  omega

lemma diam2 : ∀ y y', y ≠ y' → ¬ PA y y' → ∃ z, PA y z ∧ PA z y' := by decide +kernel

lemma S6_all (hS : Sys (seg x) D) (y y' : Fin 10) : S6 x y = S6 x y' := by
  rcases eq_or_ne y y' with rfl | h
  · rfl
  by_cases hp : PA y y'
  · exact S6_adj hS hp
  · obtain ⟨z, h1, h2⟩ := diam2 y y' h hp
    rw [S6_adj hS h1, S6_adj hS h2]

lemma cyc6 {c : Fin 6 → Fin 10} (hc : IsCyc c) : ∃ y, cycLen x c = S6 x y := by
  obtain ⟨hi, ha⟩ := hc
  have hne : ∀ i j : Fin 6, i ≠ j → c i ≠ c j := fun i j h h' => h (hi h')
  obtain ⟨y, hy⟩ := six_center (c 0) (c 1) (ha 0) (c 2) (ha 1) (hne _ _ (by decide)) (c 3) (ha 2) (hne _ _ (by decide))
    (c 4) (ha 3) (hne _ _ (by decide)) (c 5) (ha 4) (ha 5) (hne _ _ (by decide)) (hne _ _ (by decide)) (hne _ _ (by decide))
  refine ⟨y, ?_⟩
  rw [← sum_S6 hy, cycLen, Fin.sum_univ_six]
  rfl

/-- **The necessity conjecture holds for the Petersen graph**: if a graph homeomorphic to the Petersen graph is geodetic,
then (1) every path of two successive segments is a geodesic, (2) every cycle with five segments is odd, and
(3) all cycles with six segments have equal length. -/
theorem necessity : Necessity := by
  intro x hG
  have hS := sys hG
  refine ⟨fun u v w h1 h2 h3 => hS.turn h1 h2 h3, fun c hc => ?_, fun c c' hc hc' => ?_⟩
  · rw [Nat.odd_iff, cycLen, Fin.sum_univ_five]
    exact hS.odd5 (hc.2 0) (hc.2 1) (hc.2 2) (hc.2 3) (hc.2 4)
  · obtain ⟨y, hy⟩ := cyc6 (x := x) hc
    obtain ⟨y', hy'⟩ := cyc6 (x := x) hc'
    rw [hy, hy', S6_all hS y y']

/-- The edge list `ends` is the Petersen graph: the Kneser graph on the 2-subsets of a 5-set. -/
theorem petersen_eq_kneser : ∃ s : Fin 10 → Finset (Fin 5), Function.Injective s ∧ (∀ v, (s v).card = 2) ∧
    ∀ u v, PA u v ↔ Disjoint (s u) (s v) :=
  ⟨![{0,1},{0,2},{0,3},{0,4},{1,2},{1,3},{1,4},{2,3},{2,4},{3,4}], by decide +kernel, by decide +kernel, by decide +kernel⟩

end GeodeticPetersen

#print axioms GeodeticPetersen.necessity
#print axioms GeodeticPetersen.petersen_eq_kneser
