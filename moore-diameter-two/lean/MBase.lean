import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto
import Mathlib.Tactic.Push

/-! Subdivisions of a graph given by the two ends of each edge, and geodetic graphs. -/

namespace GeodeticMoore
open SimpleGraph

variable {V E : Type*}

/-- `ends e` are the two (different) ends of the edge `e`; no two edges have the same ends. -/
class Simple (ends : E → V × V) : Prop where
  ne : ∀ e, (ends e).1 ≠ (ends e).2
  uniq : ∀ e e', (ends e = ends e' ∨ ends e = (ends e').swap) → e = e'

/-- Vertices of the subdivision in which edge `e` receives `x e` new vertices (so it has length `x e + 1`). -/
abbrev SV (V : Type*) {E : Type*} (x : E → ℕ) := V ⊕ (Σ e : E, Fin (x e))

/-- The point at position `i` on the path replacing the edge `e`; positions `0` and `x e + 1` are the two ends. -/
def pt (ends : E → V × V) (x : E → ℕ) (e : E) (i : ℕ) : SV V x :=
  if i = 0 then .inl (ends e).1 else if h : i - 1 < x e then .inr ⟨e, ⟨i - 1, h⟩⟩ else .inl (ends e).2

/-- The graph obtained by replacing each edge `e` by a path with `x e + 1` edges. -/
def Sub (ends : E → V × V) (x : E → ℕ) : SimpleGraph (SV V x) :=
  SimpleGraph.fromRel fun u v => ∃ e, ∃ i ≤ x e, u = pt ends x e i ∧ v = pt ends x e (i + 1)

/-- Every two vertices are joined by exactly one shortest walk (in particular the graph is connected). -/
def Geodetic {V : Type*} (G : SimpleGraph V) : Prop := ∀ u v, ∃! p : G.Walk u v, p.length = G.dist u v

/-- `u` and `v` are the two ends of an edge. -/
def PA (ends : E → V × V) (u v : V) : Prop := ∃ e, ends e = (u, v) ∨ ends e = (v, u)

open Classical in
/-- Number of edges of the segment joining `u` and `v` (0 if there is none). -/
noncomputable def seg (ends : E → V × V) (x : E → ℕ) (u v : V) : ℕ :=
  if h : PA ends u v then x h.choose + 1 else 0

variable {ends : E → V × V} {x : E → ℕ}

lemma pt_zero (e) : pt ends x e 0 = .inl (ends e).1 := rfl
lemma pt_last (e) : pt ends x e (x e + 1) = .inl (ends e).2 := by simp [pt]
lemma pt_mid (e) (i : Fin (x e)) : pt ends x e (i + 1) = .inr ⟨e, i⟩ := by simp [pt]

lemma pt_mid' (e) {i : ℕ} (h : i < x e) : pt ends x e (i + 1) = .inr ⟨e, ⟨i, h⟩⟩ := pt_mid e ⟨i, h⟩

lemma PA_symm {u v : V} (h : PA ends u v) : PA ends v u := by
  obtain ⟨e, h⟩ := h; exact ⟨e, h.symm⟩

section
variable [hS : Simple ends]

lemma PA_ne {u v : V} (h : PA ends u v) : u ≠ v := by
  obtain ⟨e, h⟩ := h
  have := hS.ne e
  rcases h with h | h <;> rw [h] at this
  · exact this
  · exact this.symm

lemma edge_eq {e e' : E} {u v : V} (h : ends e = (u, v) ∨ ends e = (v, u)) (h' : ends e' = (u, v) ∨ ends e' = (v, u)) :
    e = e' := by
  apply hS.uniq
  rcases h with h | h <;> rcases h' with h' | h' <;> rw [h, h'] <;> simp

lemma seg_eq {e : E} {u v : V} (h : ends e = (u, v) ∨ ends e = (v, u)) : seg ends x u v = x e + 1 := by
  have hp : PA ends u v := ⟨e, h⟩
  unfold seg
  rw [dif_pos hp, edge_eq hp.choose_spec h]

lemma seg_comm (u v : V) : seg ends x u v = seg ends x v u := by
  by_cases h : PA ends u v
  · obtain ⟨e, h⟩ := h
    rw [seg_eq h, seg_eq h.symm]
  · unfold seg
    rw [dif_neg h, dif_neg fun h' => h (PA_symm h')]

lemma pt_ne (e) (i : ℕ) (hi : i ≤ x e) : pt ends x e i ≠ pt ends x e (i + 1) := by
  rcases Nat.eq_zero_or_pos i with rfl | h
  · rw [pt_zero]
    rcases Nat.eq_zero_or_pos (x e) with h0 | h0
    · have := pt_last (ends := ends) (x := x) e
      rw [h0] at this; rw [this]; simpa using hS.ne e
    · rw [pt_mid' e h0]; simp
  · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
    rw [pt_mid' e (i := j) (by omega)]
    by_cases h2 : j + 1 < x e
    · rw [pt_mid' e h2]; simp
    · have : j + 1 = x e := by omega
      rw [this, pt_last]; simp

lemma step_adj (e) {i : ℕ} (hi : i ≤ x e) : (Sub ends x).Adj (pt ends x e i) (pt ends x e (i + 1)) := by
  rw [Sub, SimpleGraph.fromRel_adj]
  exact ⟨pt_ne e i hi, Or.inl ⟨e, i, hi, rfl, rfl⟩⟩

end

/-- A neighbour of an inner point of a segment is one of its two neighbours on the segment. -/
lemma adj_mid {e : E} {i : Fin (x e)} {w : SV V x} (h : (Sub ends x).Adj (.inr ⟨e, i⟩) w) :
    w = pt ends x e i ∨ w = pt ends x e (i + 2) := by
  have key : ∀ e' j, j ≤ x e' + 1 → (.inr ⟨e, i⟩ : SV V x) = pt ends x e' j → e' = e ∧ j = i + 1 := by
    intro e' j hj hh
    rcases Nat.eq_zero_or_pos j with rfl | h0
    · rw [pt_zero] at hh; simp at hh
    · obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
      by_cases hk : k < x e'
      · rw [pt_mid' e' hk] at hh
        simp only [Sum.inr.injEq, Sigma.mk.injEq] at hh
        obtain ⟨rfl, hh⟩ := hh
        have := congrArg Fin.val (eq_of_heq hh)
        simp only at this
        exact ⟨rfl, by omega⟩
      · obtain rfl : k = x e' := by omega
        rw [pt_last] at hh; simp at hh
  rw [Sub, SimpleGraph.fromRel_adj] at h
  obtain ⟨-, ⟨e', j, hj, h1, h2⟩ | ⟨e', j, hj, h1, h2⟩⟩ := h
  · obtain ⟨rfl, rfl⟩ := key e' j (by omega) h1
    exact Or.inr h2
  · obtain ⟨rfl, hh⟩ := key e' (j + 1) (by omega) h2
    obtain rfl : j = i := by omega
    exact Or.inl h1

/-- A neighbour of a node is the first point on one of the segments at that node. -/
lemma adj_node {v : V} {w : SV V x} (h : (Sub ends x).Adj (.inl v) w) :
    ∃ e, ((ends e).1 = v ∧ w = pt ends x e 1) ∨ ((ends e).2 = v ∧ w = pt ends x e (x e)) := by
  have key : ∀ e j, j ≤ x e + 1 → (.inl v : SV V x) = pt ends x e j → (j = 0 ∧ (ends e).1 = v) ∨ (j = x e + 1 ∧ (ends e).2 = v) := by
    intro e j hj hh
    rcases Nat.eq_zero_or_pos j with rfl | h0
    · rw [pt_zero] at hh; simp only [Sum.inl.injEq] at hh; exact Or.inl ⟨rfl, hh.symm⟩
    · obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
      by_cases hk : k < x e
      · rw [pt_mid' e hk] at hh; simp at hh
      · obtain rfl : k = x e := by omega
        rw [pt_last] at hh; simp only [Sum.inl.injEq] at hh; exact Or.inr ⟨rfl, hh.symm⟩
  rw [Sub, SimpleGraph.fromRel_adj] at h
  obtain ⟨-, ⟨e, j, hj, h1, h2⟩ | ⟨e, j, hj, h1, h2⟩⟩ := h
  · rcases key e j (by omega) h1 with ⟨rfl, h⟩ | ⟨rfl, -⟩
    · exact ⟨e, Or.inl ⟨h, h2⟩⟩
    · omega
  · rcases key e (j + 1) (by omega) h2 with ⟨h, -⟩ | ⟨h, h'⟩
    · omega
    · obtain rfl : j = x e := by omega
      exact ⟨e, Or.inr ⟨h', h1⟩⟩

end GeodeticMoore
