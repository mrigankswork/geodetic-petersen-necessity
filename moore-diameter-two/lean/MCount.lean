import MMoore

/-! Steps (7), (8), (9): the double count, and "all turns are good". -/

namespace GeodeticMoore
open Finset

variable {V : Type*} [Fintype V] {P : SimpleGraph V} {l D : V → V → ℕ} {k : ℕ}

open Classical in
/-- The set `U` of the segment `uv` (`W` is `U v u`). -/
noncomputable def U (l D : V → V → ℕ) (u v : V) : Finset V := univ.filter fun s => Near l D u v s

open Classical in
/-- The set `M` of the segment `uv`. -/
noncomputable def M (l D : V → V → ℕ) (u v : V) : Finset V := univ.filter fun s => Mid l D u v s

lemma mem_U {u v s : V} : s ∈ U l D u v ↔ Near l D u v s := by simp [U]
lemma mem_M {u v s : V} : s ∈ M l D u v ↔ Mid l D u v s := by simp [M]

/-- Number of neighbours of `w` in a set. -/
noncomputable def dg (P : SimpleGraph V) (A : Finset V) (w : V) : ℕ := ∑ z ∈ A, ad P w z

section
variable (S : Sys2 P l D)
include S

lemma sum_split {u v : V} (h : P.Adj u v) (f : V → ℕ) :
    ∑ y, f y = ∑ y ∈ U l D u v, f y + ∑ y ∈ U l D v u, f y + ∑ y ∈ M l D u v, f y := by
  classical
  simp only [U, M, Finset.sum_filter]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun y _ => ?_
  by_cases h1 : Near l D u v y
  · have h2 : ¬ Near l D v u y := fun hh => S.not_both h h1 hh
    rw [if_pos h1, if_neg h2, if_neg fun hh : Mid l D u v y => hh.1 h1]; omega
  · by_cases h2 : Near l D v u y
    · rw [if_neg h1, if_pos h2, if_neg fun hh : Mid l D u v y => hh.2 h2]; omega
    · rw [if_neg h1, if_neg h2, if_pos (show Mid l D u v y from ⟨h1, h2⟩)]; omega

lemma u_mem {u v : V} (h : P.Adj u v) : u ∈ U l D u v := mem_U.2 (S.adj_near h)

open Classical in
lemma dg_W (H : Const P l D) {u v w : V} (h : P.Adj u v) (hw : w ∈ U l D u v) : dg P (U l D v u) w = if w = u then 1 else 0 := by
  have hv : v ∈ U l D v u := u_mem S h.symm
  by_cases hwu : w = u
  · subst hwu
    rw [if_pos rfl, dg, Finset.sum_eq_single_of_mem v hv, ad_one h]
    intro z hz hzv
    rw [ad_zero]; intro hh
    exact hzv (S.five H h (mem_U.1 hw) (mem_U.1 hz) hh).2
  · rw [if_neg hwu, dg, Finset.sum_eq_zero]
    intro z hz
    rw [ad_zero]; intro hh
    exact hwu (S.five H h (mem_U.1 hw) (mem_U.1 hz) hh).1

open Classical in
lemma dg_mid {u v z : V} (h : P.Adj u v) (hz : z ∈ M l D u v) :
    dg P (U l D u v) z = if ∃ y, P.Adj y z ∧ Near l D u v y then 1 else 0 := by
  by_cases hy : ∃ y, P.Adj y z ∧ Near l D u v y
  · rw [if_pos hy]
    obtain ⟨y, h1, h2⟩ := hy
    rw [dg, Finset.sum_eq_single_of_mem y (mem_U.2 h2), ad_one h1.symm]
    intro y' hy' hne
    rw [ad_zero]; intro hh
    exact hne (S.one_nbr h (mem_M.1 hz) hh.symm h1 (mem_U.1 hy') h2)
  · rw [if_neg hy, dg, Finset.sum_eq_zero]
    intro y hyU
    rw [ad_zero]; intro hh
    exact hy ⟨y, hh.symm, mem_U.1 hyU⟩

lemma dg_gate (H : Const P l D) {u v z : V} (h : P.Adj u v) (hz : z ∈ M l D u v) :
    dg P (U l D u v) z * dg P (U l D v u) z = dg P (U l D u v) z := by
  classical
  have hz' : z ∈ M l D v u := mem_M.2 (mem_M.1 hz).symm
  rw [dg_mid S h hz, dg_mid S h.symm hz']
  by_cases hy : ∃ y, P.Adj y z ∧ Near l D u v y
  · have hy' : ∃ y, P.Adj y z ∧ Near l D v u y := by
      obtain ⟨y, h1, h2⟩ := hy
      exact S.gate H h (mem_M.1 hz) h1 h2
    rw [if_pos hy, if_pos hy']
  · rw [if_neg hy, zero_mul]

/-- Step (7): `ab + 2A = ka + alpha + beta`. -/
theorem count (hM : Moore P k) (H : Const P l D) {u v : V} (h : P.Adj u v) :
    (U l D u v).card * (U l D v u).card + ∑ w ∈ U l D u v, dg P (U l D u v) w =
      k * (U l D u v).card + dg P (U l D u v) u + dg P (U l D v u) v := by
  classical
  set A := U l D u v with hA
  set B := U l D v u with hB
  have huA : u ∈ A := u_mem S h
  have hvB : v ∈ B := u_mem S h.symm
  have h1 : ∑ w ∈ A, ∑ z ∈ B, ∑ y, ad P w y * ad P y z + 1 = A.card * B.card := by
    have e1 : ∀ w ∈ A, ∀ z ∈ B, ∑ y, ad P w y * ad P y z + (if w = u then (if z = v then 1 else 0) else 0) = 1 := by
      intro w hw z hz
      by_cases hadj : P.Adj w z
      · obtain ⟨rfl, rfl⟩ := S.five H h (mem_U.1 hw) (mem_U.1 hz) hadj
        rw [hM.none _ _ hadj, if_pos rfl, if_pos rfl]
      · have hne : w ≠ z := by rintro rfl; exact S.not_both h (mem_U.1 hw) (mem_U.1 hz)
        rw [hM.one w z hne hadj]
        by_cases hwu : w = u
        · rw [if_pos hwu, if_neg (by rintro rfl; subst hwu; exact hadj h)]
        · rw [if_neg hwu]
    have e2 : ∑ w ∈ A, ∑ z ∈ B, (∑ y, ad P w y * ad P y z + (if w = u then (if z = v then 1 else 0) else 0)) = ∑ w ∈ A, ∑ z ∈ B, 1 :=
      Finset.sum_congr rfl fun w hw => Finset.sum_congr rfl fun z hz => e1 w hw z hz
    simp only [Finset.sum_add_distrib] at e2
    have e3 : ∑ w ∈ A, ∑ z ∈ B, (if w = u then (if z = v then 1 else 0) else 0) = 1 := by
      rw [Finset.sum_eq_single_of_mem u huA, Finset.sum_eq_single_of_mem v hvB]
      · rw [if_pos rfl, if_pos rfl]
      · intro z _ hz; rw [if_pos rfl, if_neg hz]
      · intro w _ hw; exact Finset.sum_eq_zero fun z _ => by rw [if_neg hw]
    rw [e3] at e2
    rw [e2]; simp
  have h2 : ∑ w ∈ A, ∑ z ∈ B, ∑ y, ad P w y * ad P y z = ∑ y, dg P A y * dg P B y := by
    calc ∑ w ∈ A, ∑ z ∈ B, ∑ y, ad P w y * ad P y z = ∑ w ∈ A, ∑ y, ∑ z ∈ B, ad P w y * ad P y z :=
          Finset.sum_congr rfl fun w _ => Finset.sum_comm
      _ = ∑ y, ∑ w ∈ A, ∑ z ∈ B, ad P w y * ad P y z := Finset.sum_comm
      _ = ∑ y, dg P A y * dg P B y := by
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [dg, dg, Finset.sum_mul_sum]
          exact Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun z _ => by rw [ad_comm w y]
  have h3 : ∑ y ∈ A, dg P A y * dg P B y = dg P A u := by
    rw [Finset.sum_eq_single_of_mem u huA]
    · rw [dg_W S H h huA, if_pos rfl, mul_one]
    · intro y hy hne; rw [dg_W S H h hy, if_neg hne, mul_zero]
  have h4 : ∑ y ∈ B, dg P A y * dg P B y = dg P B v := by
    rw [Finset.sum_eq_single_of_mem v hvB]
    · rw [dg_W S H h.symm hvB, if_pos rfl, one_mul]
    · intro y hy hne; rw [dg_W S H h.symm hy, if_neg hne, zero_mul]
  have h5 : ∑ y ∈ M l D u v, dg P A y * dg P B y = ∑ y ∈ M l D u v, dg P A y :=
    Finset.sum_congr rfl fun y hy => dg_gate S H h hy
  have h6 : ∑ w ∈ A, ∑ y, ad P w y = k * A.card := by
    rw [Finset.sum_congr rfl fun w _ => hM.deg w, sum_const, smul_eq_mul, mul_comm]
  have h7 : ∑ w ∈ A, ∑ y, ad P w y = ∑ w ∈ A, dg P A w + 1 + ∑ y ∈ M l D u v, dg P A y := by
    have e : ∀ w ∈ A, ∑ y, ad P w y = dg P A w + dg P B w + ∑ y ∈ M l D u v, ad P w y := fun w _ => sum_split S h _
    rw [Finset.sum_congr rfl e, Finset.sum_add_distrib, Finset.sum_add_distrib]
    have e2 : ∑ w ∈ A, dg P B w = 1 := by
      rw [Finset.sum_eq_single_of_mem u huA]
      · rw [dg_W S H h huA, if_pos rfl]
      · intro y hy hne; rw [dg_W S H h hy, if_neg hne]
    have e3 : ∑ w ∈ A, ∑ y ∈ M l D u v, ad P w y = ∑ y ∈ M l D u v, dg P A y := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun w _ => ad_comm w y
    rw [e2, e3]
  rw [h2, sum_split S h, h3, h4, h5] at h1
  rw [h6] at h7
  omega

/-- `2A >= 2(a-1)`: every vertex of `U` other than `u` has its parent in `U`. -/
lemma edges_U {u v : V} (h : P.Adj u v) : 2 * (U l D u v).card ≤ ∑ w ∈ U l D u v, dg P (U l D u v) w + 2 := by
  classical
  set A := U l D u v with hA
  let q : V → V → ℕ := fun p w => if P.Adj p w ∧ Near l D p w u then 1 else 0
  have h1 : ∀ p w, q p w + q w p ≤ ad P p w := by
    intro p w
    by_cases hadj : P.Adj p w
    · rw [ad_one hadj]
      by_cases a : Near l D p w u
      · have b : ¬ Near l D w p u := fun hh => S.not_both hadj a hh
        simp only [q]; rw [if_pos ⟨hadj, a⟩, if_neg fun hh => b hh.2]
      · simp only [q]; rw [if_neg fun hh => a hh.2]; split_ifs <;> omega
    · have hadj' : ¬ P.Adj w p := fun hh => hadj hh.symm
      rw [ad_zero hadj]; simp only [q]; rw [if_neg fun hh => hadj hh.1, if_neg fun hh => hadj' hh.1]
  have h2 : ∀ w ∈ A, (if w = u then 0 else 1) ≤ ∑ p ∈ A, q p w := by
    intro w hw
    by_cases hwu : w = u
    · rw [if_pos hwu]; omega
    · rw [if_neg hwu]
      obtain ⟨p, p1, p2⟩ := S.parent hwu
      have hp : p ∈ A := mem_U.2 (S.inherit h (mem_U.1 hw) p1 p2).2
      have : q p w ≤ ∑ p ∈ A, q p w := Finset.single_le_sum (f := fun p => q p w) (fun _ _ => Nat.zero_le _) hp
      have e : q p w = 1 := by simp only [q]; rw [if_pos ⟨p1, p2⟩]
      omega
  have h3 : A.card ≤ ∑ w ∈ A, ∑ p ∈ A, q p w + 1 := by
    have e := Finset.sum_le_sum h2
    have e1 : ∑ w ∈ A, ((if w = u then 0 else 1) + (if w = u then 1 else 0)) = A.card := by
      rw [Finset.card_eq_sum_ones]
      exact Finset.sum_congr rfl fun w _ => by split_ifs <;> rfl
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq' A u] at e1
    rw [if_pos (u_mem S h)] at e1
    omega
  have h4 : ∑ w ∈ A, ∑ p ∈ A, q p w + ∑ w ∈ A, ∑ p ∈ A, q p w ≤ ∑ w ∈ A, dg P A w := by
    calc ∑ w ∈ A, ∑ p ∈ A, q p w + ∑ w ∈ A, ∑ p ∈ A, q p w = ∑ w ∈ A, ∑ p ∈ A, q w p + ∑ w ∈ A, ∑ p ∈ A, q p w := by
          congr 1; exact Finset.sum_comm
      _ = ∑ w ∈ A, ∑ p ∈ A, (q w p + q p w) := by simp only [Finset.sum_add_distrib]
      _ ≤ ∑ w ∈ A, dg P A w := Finset.sum_le_sum fun w _ => Finset.sum_le_sum fun p _ => h1 w p
  omega

/-- `alpha <= a-1`. -/
lemma alpha_le {u v : V} (h : P.Adj u v) : dg P (U l D u v) u + 1 ≤ (U l D u v).card := by
  classical
  have e := Finset.card_erase_add_one (u_mem S h)
  rw [dg, ← Finset.add_sum_erase _ _ (u_mem S h), ad_zero (P.loopless.irrefl u), zero_add]
  have := Finset.sum_le_sum (s := (U l D u v).erase u) fun z _ => ad_le (P := P) u z
  simp only [sum_const, smul_eq_mul, mul_one] at this
  omega

omit S in
/-- If a neighbour `c` of `u` is not in the set `A`, then `A` has at most `k-1` neighbours of `u`. -/
lemma alpha_lt (hM : Moore P k) {A : Finset V} {u c : V} (h : P.Adj u c) (hc : c ∉ A) : dg P A u + 1 ≤ k := by
  classical
  have e : ∑ z ∈ insert c A, ad P u z ≤ ∑ z, ad P u z := Finset.sum_le_sum_of_subset (subset_univ _)
  rw [Finset.sum_insert hc, ad_one h, hM.deg] at e
  unfold dg; omega

lemma v_notMem {u v : V} (h : P.Adj u v) : v ∉ U l D u v := fun hh => S.not_both h (mem_U.1 hh) (S.adj_near h.symm)

end

/-- Step (8), arithmetic. -/
lemma arith {k a b A B α β : ℕ} (hk : 7 ≤ k) (h1 : a * b + A = k * a + α + β) (h2 : a * b + B = k * b + α + β)
    (hA : 2 * a ≤ A + 2) (hα : α + 1 ≤ a) (hβ : β + 1 ≤ k) (hB : B * B + b * b ≤ b * (b * b)) : b ≤ k := by
  by_contra hb
  obtain ⟨t, rfl⟩ : ∃ t, b = k + 1 + t := ⟨b - k - 1, by omega⟩
  have e1 : a * (k + 1 + t) = k * a + a + a * t := by ring
  -- a(t+2) <= k
  have h3 : a * t + 2 * a ≤ k := by omega
  have hat : t ≤ a * t := Nat.le_mul_of_pos_left t (by omega)
  have ht : t + 2 ≤ k := by omega
  -- 2B >= b k
  have e2 : a * (k + 1 + t) ≤ (k + 1 + t) * a := by rw [mul_comm]
  have h4 : 2 * a ≤ k := by omega
  have h5 : (k + 1 + t) * (2 * a) ≤ (k + 1 + t) * k := Nat.mul_le_mul_left _ h4
  have e3 : (k + 1 + t) * (2 * a) = 2 * (a * (k + 1 + t)) := by ring
  have e4 : (k + 1 + t) * k = k * (k + 1 + t) := mul_comm _ _
  have h6 : k * (k + 1 + t) ≤ 2 * B := by omega
  have h7 : k * (k + 1 + t) * (k * (k + 1 + t)) ≤ 2 * B * (2 * B) := Nat.mul_le_mul h6 h6
  have e5 : k * (k + 1 + t) * (k * (k + 1 + t)) = k * k * ((k + 1 + t) * (k + 1 + t)) := by ring
  have e6 : 2 * B * (2 * B) = 4 * (B * B) := by ring
  have e7 : (k + 1 + t) * ((k + 1 + t) * (k + 1 + t)) = (k + t) * ((k + 1 + t) * (k + 1 + t)) + (k + 1 + t) * (k + 1 + t) := by ring
  have h8 : k * k * ((k + 1 + t) * (k + 1 + t)) ≤ 4 * (k + t) * ((k + 1 + t) * (k + 1 + t)) := by
    have e8 : 4 * (k + t) * ((k + 1 + t) * (k + 1 + t)) = 4 * ((k + t) * ((k + 1 + t) * (k + 1 + t))) := by ring
    omega
  have hpos : 0 < (k + 1 + t) * (k + 1 + t) := Nat.mul_pos (by omega) (by omega)
  have h9 : k * k ≤ 4 * (k + t) := Nat.le_of_mul_le_mul_right h8 hpos
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 7 := ⟨k - 7, by omega⟩
  have e9 : (m + 7) * (m + 7) = m * m + 14 * m + 49 := by ring
  omega

section
variable (S : Sys2 P l D) (hM : Moore P k) (hk : 7 ≤ k)
include S hM hk

/-- Step (8): `b <= k`. -/
lemma card_le {u v : V} (h : P.Adj u v) : (U l D v u).card ≤ k := by
  classical
  have H := hM.const hk S
  have h1 := count S hM H h
  have h2 := count S hM H h.symm
  have h3 := edges_U S h
  have h4 := alpha_le S h
  have h5 := alpha_lt hM h.symm (v_notMem S h.symm)
  rw [mul_comm (U l D v u).card, add_right_comm] at h2
  refine arith hk h1 h2 h3 h4 h5 ?_
  -- the girth inequality and Cauchy-Schwarz
  set B := U l D v u
  have g1 : ∑ w ∈ B, (∑ y ∈ B, ad P w y * dg P B y + 1) ≤ ∑ w ∈ B, B.card := Finset.sum_le_sum fun w hw => hM.walks B hw
  have g2 : ∑ w ∈ B, ∑ y ∈ B, ad P w y * dg P B y = ∑ y ∈ B, dg P B y * dg P B y := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [← Finset.sum_mul]
    congr 1
    exact Finset.sum_congr rfl fun w _ => ad_comm w y
  rw [Finset.sum_add_distrib, g2] at g1
  simp only [sum_const, smul_eq_mul, mul_one] at g1
  have g3 := sq_sum_le_card_mul_sum_sq (s := B) (f := dg P B)
  simp only [pow_two, Nat.cast_id] at g3
  have g4 := Nat.mul_le_mul_left B.card g1
  rw [Nat.mul_add] at g4
  omega

/-- Step (9): every `U` has exactly `k` vertices. -/
lemma card_eq {u v : V} (h : P.Adj u v) : (U l D u v).card = k := by
  classical
  -- every vertex other than the root has exactly one parent
  have h1 : ∀ s, ∑ v, ∑ u, ad P u v * (if Near l D u v s then 1 else 0) + 1 = k ^ 2 + 1 := by
    intro s
    have e : ∀ v ∈ (univ : Finset V), ∑ u, ad P u v * (if Near l D u v s then 1 else 0) + (if v = s then 1 else 0) = 1 := by
      intro v _
      by_cases hvs : v = s
      · subst hvs
        rw [if_pos rfl, Finset.sum_eq_zero]
        intro u _
        by_cases hadj : P.Adj u v
        · have hn : ¬ Near l D u v v := fun hh => S.not_both hadj hh (S.adj_near hadj.symm)
          rw [if_neg hn, mul_zero]
        · rw [ad_zero hadj, zero_mul]
      · rw [if_neg hvs]
        obtain ⟨p, p1, p2⟩ := S.parent hvs
        rw [Finset.sum_eq_single_of_mem p (mem_univ _), ad_one p1, if_pos p2]
        intro u _ hup
        by_cases hadj : P.Adj u v
        · have hn : ¬ Near l D u v s := fun hh => hup (S.parent_unique hadj p1 hh p2)
          rw [if_neg hn, mul_zero]
        · rw [ad_zero hadj, zero_mul]
    have e2 := Finset.sum_congr rfl e
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq' univ s, if_pos (mem_univ _)] at e2
    rw [e2, sum_const, smul_eq_mul, mul_one, Finset.card_univ, hM.card]
  have h2 : ∑ v, ∑ u, ad P u v * (U l D u v).card = (k ^ 2 + 1) * k ^ 2 := by
    have e : ∑ s, ∑ v, ∑ u, ad P u v * (if Near l D u v s then 1 else 0) = ∑ s : V, k ^ 2 :=
      Finset.sum_congr rfl fun s _ => by have := h1 s; omega
    rw [sum_const, smul_eq_mul, Finset.card_univ, hM.card] at e
    rw [← e]
    symm
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [← Finset.mul_sum, U, Finset.card_filter]
  have h3 : ∑ v, ∑ u, ad P u v * k = (k ^ 2 + 1) * k ^ 2 := by
    have e : ∀ v ∈ (univ : Finset V), ∑ u, ad P u v * k = k * k := by
      intro v _
      rw [← Finset.sum_mul]
      congr 1
      rw [← hM.deg v]
      exact Finset.sum_congr rfl fun u _ => ad_comm u v
    rw [Finset.sum_congr rfl e, sum_const, smul_eq_mul, Finset.card_univ, hM.card]
    ring
  have hle : ∀ u v, ad P u v * (U l D u v).card ≤ ad P u v * k := by
    intro u v
    by_cases hadj : P.Adj u v
    · exact Nat.mul_le_mul_left _ (card_le S hM hk hadj.symm)
    · rw [ad_zero hadj]; omega
  have h4 := (Finset.sum_eq_sum_iff_of_le fun v (_ : v ∈ (univ : Finset V)) => Finset.sum_le_sum fun u (_ : u ∈ univ) => hle u v).1
    (h2.trans h3.symm) v (mem_univ _)
  have h5 := (Finset.sum_eq_sum_iff_of_le fun u (_ : u ∈ (univ : Finset V)) => hle u v).1 h4 u (mem_univ _)
  rw [ad_one h] at h5
  omega

/-- Step (9): **all turns are good**. -/
theorem turn {u v c : V} (h : P.Adj u v) (hc : P.Adj u c) (hne : c ≠ v) : Near l D u v c := by
  classical
  by_contra hcon
  have H := hM.const hk S
  have h1 := count S hM H h
  have h2 := edges_U S h
  have h3 := alpha_lt hM h.symm (v_notMem S h.symm)
  have h4 : dg P (U l D u v) u + 1 + 1 ≤ k := by
    have hcA : c ∉ insert v (U l D u v) := by
      rw [mem_insert, mem_U]; tauto
    have := alpha_lt hM hc hcA
    rw [dg, Finset.sum_insert (v_notMem S h), ad_one h] at this
    unfold dg; omega
  rw [card_eq S hM hk h, card_eq S hM hk h.symm] at h1
  rw [card_eq S hM hk h] at h2
  omega

end
end GeodeticMoore
