import MSplit
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Chebyshev

/-! Moore graphs of diameter 2 with indicator functions, the girth inequality, and step (4): `d(u,.) - d(v,.)` is constant on `M`. -/

namespace GeodeticMoore
open Finset

variable {V : Type*} [Fintype V] {P : SimpleGraph V} {l D : V → V → ℕ} {k : ℕ}

open Classical in
/-- Adjacency as a number. -/
noncomputable def ad (P : SimpleGraph V) (v w : V) : ℕ := if P.Adj v w then 1 else 0

/-- A Moore graph of diameter 2 and degree `k`, in numbers: `k^2+1` vertices, every vertex has degree `k`, adjacent vertices have no common
neighbour, two different non-adjacent vertices have exactly one. -/
structure Moore (P : SimpleGraph V) (k : ℕ) : Prop where
  card : Fintype.card V = k ^ 2 + 1
  deg : ∀ v, ∑ w, ad P v w = k
  none : ∀ v w, P.Adj v w → ∑ y, ad P v y * ad P y w = 0
  one : ∀ v w, v ≠ w → ¬ P.Adj v w → ∑ y, ad P v y * ad P y w = 1

omit [Fintype V] in
lemma ad_one {v w : V} (h : P.Adj v w) : ad P v w = 1 := by unfold ad; rw [if_pos h]
omit [Fintype V] in
lemma ad_zero {v w : V} (h : ¬ P.Adj v w) : ad P v w = 0 := by unfold ad; rw [if_neg h]
omit [Fintype V] in
lemma ad_comm (v w : V) : ad P v w = ad P w v := by
  by_cases h : P.Adj v w
  · rw [ad_one h, ad_one h.symm]
  · rw [ad_zero h, ad_zero fun h' => h h'.symm]
omit [Fintype V] in
lemma ad_le (v w : V) : ad P v w ≤ 1 := by
  by_cases h : P.Adj v w
  · rw [ad_one h]
  · rw [ad_zero h]; omega

namespace Moore
variable (hM : Moore P k)
include hM

lemma no_tri {a b c : V} (h1 : P.Adj a b) (h2 : P.Adj b c) : ¬ P.Adj a c := by
  intro h
  have := hM.none a c h
  rw [Finset.sum_eq_zero_iff] at this
  have := this b (mem_univ _)
  rw [ad_one h1, ad_one h2] at this
  omega

lemma no_sq {a b c y : V} (hac : a ≠ c) (h1 : P.Adj a b) (h2 : P.Adj b c) (h3 : P.Adj a y) (h4 : P.Adj y c) : b = y := by
  classical
  by_contra hne
  have h5 := hM.one a c hac (hM.no_tri h1 h2)
  have h6 : ∑ z ∈ ({b, y} : Finset V), ad P a z * ad P z c ≤ ∑ z, ad P a z * ad P z c :=
    Finset.sum_le_sum_of_subset (subset_univ _)
  rw [Finset.sum_pair hne, ad_one h1, ad_one h2, ad_one h3, ad_one h4] at h6
  omega

lemma common {a c : V} (hac : a ≠ c) (h : ¬ P.Adj a c) : ∃ b, P.Adj a b ∧ P.Adj b c := by
  have h1 := hM.one a c hac h
  have : ∃ b ∈ (univ : Finset V), ad P a b * ad P b c ≠ 0 := Finset.exists_ne_zero_of_sum_ne_zero (by rw [h1]; omega)
  obtain ⟨b, -, hb⟩ := this
  refine ⟨b, ?_, ?_⟩
  · by_contra hh; rw [ad_zero hh] at hb; simp at hb
  · by_contra hh; rw [ad_zero hh] at hb; simp at hb

/-- A vertex has a neighbour outside any two given vertices (degree at least 3). -/
lemma third (hk : 3 ≤ k) (u v p : V) : ∃ y, P.Adj u y ∧ y ≠ v ∧ y ≠ p := by
  classical
  by_contra hh
  push Not at hh
  have h1 := hM.deg u
  have h2 : ∑ w, ad P u w = ∑ w ∈ ({v, p} : Finset V), ad P u w := by
    symm
    apply Finset.sum_subset (subset_univ _)
    intro w _ hw
    rw [ad_zero]
    intro h
    simp only [mem_insert, mem_singleton, not_or] at hw
    exact hw.2 (hh w h hw.1)
  have h3 : ∑ w ∈ ({v, p} : Finset V), ad P u w ≤ ∑ w ∈ ({v, p} : Finset V), 1 := Finset.sum_le_sum fun w _ => ad_le u w
  have h4 : ({v, p} : Finset V).card ≤ 2 := Finset.card_le_two
  simp only [sum_const, smul_eq_mul, mul_one] at h3
  omega

/-- Two neighbours `v`, `y` of `u` are joined by a path with three edges that avoids `u`. -/
lemma avoid (hk : 3 ≤ k) (u v y : V) (huv : P.Adj u v) (huy : P.Adj u y) (hyv : y ≠ v) :
    ∃ a b, P.Adj y a ∧ P.Adj a b ∧ P.Adj b v ∧ a ≠ u ∧ b ≠ u := by
  obtain ⟨a, ha, hau, -⟩ := hM.third hk y u u
  have hav : a ≠ v := by rintro rfl; exact hM.no_tri huy ha huv
  have hnav : ¬ P.Adj a v := fun h => hau (hM.no_sq hyv ha h huy.symm huv)
  obtain ⟨b, h1, h2⟩ := hM.common hav hnav
  exact ⟨a, b, ha, h1, h2, hau, by rintro rfl; exact hM.no_tri huy ha h1.symm⟩

/-- Number of walks with two edges from `w` inside a set of vertices. -/
lemma walks (A : Finset V) {w : V} (hw : w ∈ A) : ∑ y ∈ A, ad P w y * ∑ z ∈ A, ad P y z + 1 ≤ A.card := by
  classical
  have h1 : ∑ y ∈ A, ad P w y * ∑ z ∈ A, ad P y z = ∑ z ∈ A, ∑ y ∈ A, ad P w y * ad P y z := by
    simp only [Finset.mul_sum]; exact Finset.sum_comm
  have h2 : ∀ z ∈ A.erase w, ∑ y ∈ A, ad P w y * ad P y z + ad P w z ≤ 1 := by
    intro z hz
    have hne : w ≠ z := (Finset.ne_of_mem_erase hz).symm
    have hle : ∑ y ∈ A, ad P w y * ad P y z ≤ ∑ y, ad P w y * ad P y z := Finset.sum_le_sum_of_subset (subset_univ _)
    by_cases h : P.Adj w z
    · rw [hM.none w z h] at hle; have := ad_le (P := P) w z; omega
    · rw [hM.one w z hne h] at hle; rw [ad_zero h]; omega
  have h3 : ∑ y ∈ A, ad P w y * ad P y w = ∑ z ∈ A.erase w, ad P w z := by
    rw [← Finset.add_sum_erase A _ hw, ad_zero (P.loopless.irrefl w)]
    simp only [zero_mul, zero_add]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [ad_comm z w]
    by_cases h : P.Adj w z
    · rw [ad_one h]
    · rw [ad_zero h]
  have h4 : ∑ z ∈ A.erase w, (∑ y ∈ A, ad P w y * ad P y z + ad P w z) ≤ ∑ z ∈ A.erase w, 1 := Finset.sum_le_sum h2
  have h5 := Finset.card_erase_add_one hw
  rw [Finset.sum_add_distrib] at h4
  rw [h1, ← Finset.add_sum_erase A _ hw, h3]
  simp only [sum_const, smul_eq_mul, mul_one] at h4
  omega

/-- A nonempty set in which every vertex has at least `m` neighbours has at least `m^2+1` vertices. -/
lemma big (A : Finset V) {m : ℕ} (hA : A.Nonempty) (hd : ∀ w ∈ A, m ≤ ∑ z ∈ A, ad P w z) : m ^ 2 + 1 ≤ A.card := by
  obtain ⟨w, hw⟩ := hA
  have h1 := hM.walks A hw
  have h2 : ∑ y ∈ A, ad P w y * m ≤ ∑ y ∈ A, ad P w y * ∑ z ∈ A, ad P y z :=
    Finset.sum_le_sum fun y hy => Nat.mul_le_mul_left _ (hd y hy)
  rw [← Finset.sum_mul] at h2
  have h3 := Nat.mul_le_mul_right m (hd w hw)
  have h4 : m ^ 2 = m * m := by ring
  omega

/-- If all but at most two neighbours of every vertex of `A` are in `A`, the degrees inside `A` are at least `k-2`. -/
lemma inner (A : Finset V) {w p q : V} (h : ∀ y, P.Adj y w → y ∉ A → y = p ∨ y = q) : k ≤ ∑ z ∈ A, ad P w z + 2 := by
  classical
  have h1 := hM.deg w
  have h2 : ∑ z, ad P w z = ∑ z ∈ A, ad P w z + ∑ z ∈ Aᶜ, ad P w z := (Finset.sum_add_sum_compl A _).symm
  have h3 : ∑ z ∈ Aᶜ, ad P w z ≤ ∑ z ∈ ({p, q} : Finset V), 1 := by
    calc ∑ z ∈ Aᶜ, ad P w z = ∑ z ∈ Aᶜ ∩ {p, q}, ad P w z := by
          symm
          apply Finset.sum_subset Finset.inter_subset_left
          intro z hz hz'
          rw [ad_zero]
          intro hh
          apply hz'
          rw [mem_inter, mem_insert, mem_singleton]
          exact ⟨hz, h z hh.symm (mem_compl.1 hz)⟩
      _ ≤ ∑ z ∈ Aᶜ ∩ {p, q}, 1 := Finset.sum_le_sum fun z _ => ad_le w z
      _ ≤ ∑ z ∈ ({p, q} : Finset V), 1 := Finset.sum_le_sum_of_subset Finset.inter_subset_right
  have h4 : ({p, q} : Finset V).card ≤ 2 := Finset.card_le_two
  simp only [sum_const, smul_eq_mul, mul_one] at h3
  omega

/-- Step (4): for every segment `uv`, `d(u,.) - d(v,.)` is constant on `M`. -/
theorem const (hk : 7 ≤ k) (S : Sys2 P l D) : Const P l D := by
  classical
  intro u v w z h hw hz
  by_contra hne
  -- a set that is closed inside `M` up to the value of `d(u,.) - d(v,.)`
  have key : ∀ A : Finset V, A.Nonempty → (∀ s ∈ A, Mid l D u v s) →
      (∀ s ∈ A, ∀ t, Mid l D u v t → D u t + D v s = D u s + D v t → t ∈ A) → (k - 2) ^ 2 + 1 ≤ A.card := by
    intro A hA h1 h2
    refine hM.big A hA fun s hs => ?_
    obtain ⟨p, p1, p2⟩ := S.parent (S.mid_ne h (h1 s hs)).1
    obtain ⟨q, q1, q2⟩ := S.parent (S.mid_ne h (h1 s hs)).2
    have := hM.inner A (w := s) (p := p) (q := q) fun y hy hyA => by
      rcases S.lost h (h1 s hs) hy (fun hh => hyA (h2 s hs y hh.1 hh.2)) with hh | hh
      · exact Or.inl (S.parent_unique hy p1 hh p2)
      · exact Or.inr (S.parent_unique hy q1 hh q2)
    omega
  set A := univ.filter fun s => Mid l D u v s ∧ D u s + D v w = D u w + D v s with hAdef
  set B := univ.filter fun s => Mid l D u v s ∧ D u s + D v w ≠ D u w + D v s with hBdef
  have a1 := key A ⟨w, by simp [hAdef, hw]⟩ (fun s hs => by simp only [hAdef, mem_filter, mem_univ, true_and] at hs; exact hs.1)
    (fun s hs t ht hh => by simp only [hAdef, mem_filter, mem_univ, true_and] at hs ⊢; exact ⟨ht, by omega⟩)
  have b1 := key B ⟨z, by simp only [hBdef, mem_filter, mem_univ, true_and]; exact ⟨hz, by omega⟩⟩
    (fun s hs => by simp only [hBdef, mem_filter, mem_univ, true_and] at hs; exact hs.1)
    (fun s hs t ht hh => by simp only [hBdef, mem_filter, mem_univ, true_and] at hs ⊢; exact ⟨ht, by omega⟩)
  have hdis : Disjoint A B := by
    rw [Finset.disjoint_left]; intro s hs hs'
    simp only [hAdef, hBdef, mem_filter, mem_univ, true_and] at hs hs'; exact hs'.2 hs.2
  have huA : u ∉ A ∪ B := by
    intro hh; simp only [hAdef, hBdef, mem_union, mem_filter, mem_univ, true_and] at hh
    rcases hh with hh | hh <;> exact (S.mid_ne h hh.1).1 rfl
  have hvA : v ∉ insert u (A ∪ B) := by
    intro hh; simp only [hAdef, hBdef, mem_insert, mem_union, mem_filter, mem_univ, true_and] at hh
    rcases hh with hh | hh | hh
    · exact h.ne hh.symm
    · exact (S.mid_ne h hh.1).2 rfl
    · exact (S.mid_ne h hh.1).2 rfl
  have hc : (insert v (insert u (A ∪ B))).card ≤ Fintype.card V := Finset.card_le_univ _
  rw [Finset.card_insert_of_notMem hvA, Finset.card_insert_of_notMem huA, Finset.card_union_of_disjoint hdis, hM.card] at hc
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 7 := ⟨k - 7, by omega⟩
  have e : m + 7 - 2 = m + 5 := by omega
  rw [e] at a1 b1
  have e1 : (m + 5) ^ 2 = m ^ 2 + 10 * m + 25 := by ring
  have e2 : (m + 7) ^ 2 = m ^ 2 + 14 * m + 49 := by ring
  omega

end Moore
end GeodeticMoore
