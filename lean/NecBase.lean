import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto
import Mathlib.Tactic.Push

/-! The Petersen graph, its subdivisions, and geodetic graphs (narrow imports keep memory low). -/

namespace GeodeticPetersen
open SimpleGraph

/-- The 15 edges of the Petersen graph. `petersen_eq_kneser` (in `NecMain.lean`) checks that this is the Kneser graph `K(5,2)`. -/
def ends : Fin 15 → Fin 10 × Fin 10 :=
  ![(0,7),(0,8),(0,9),(1,5),(1,6),(1,9),(2,4),(2,6),(2,8),(3,4),(3,5),(3,7),(4,9),(5,8),(6,7)]

/-- Vertices of the subdivision in which edge `e` receives `x e` new vertices (so it has length `x e + 1`). -/
abbrev SV (x : Fin 15 → ℕ) := Fin 10 ⊕ (Σ e : Fin 15, Fin (x e))

/-- The point at position `i` on the path replacing the edge `e`; positions `0` and `x e + 1` are the two ends. -/
def pt (x : Fin 15 → ℕ) (e : Fin 15) (i : ℕ) : SV x :=
  if i = 0 then .inl (ends e).1 else if h : i - 1 < x e then .inr ⟨e, ⟨i - 1, h⟩⟩ else .inl (ends e).2

/-- The graph obtained from the Petersen graph by replacing each edge `e` by a path with `x e + 1` edges. -/
def Sub (x : Fin 15 → ℕ) : SimpleGraph (SV x) :=
  SimpleGraph.fromRel fun u v => ∃ e, ∃ i ≤ x e, u = pt x e i ∧ v = pt x e (i + 1)

/-- Every two vertices are joined by exactly one shortest walk (in particular the graph is connected). -/
def Geodetic {V : Type*} (G : SimpleGraph V) : Prop := ∀ u v, ∃! p : G.Walk u v, p.length = G.dist u v

/-! ## Adjacency as neighbour lists -/

variable {x : Fin 15 → ℕ}

def nbrs (x : Fin 15 → ℕ) : SV x → List (SV x)
  | .inl v => (List.finRange 15).flatMap fun e =>
      (if (ends e).1 = v then [pt x e 1] else []) ++ (if (ends e).2 = v then [pt x e (x e)] else [])
  | .inr ⟨e, i⟩ => [pt x e i, pt x e (i + 2)]

lemma pt_zero (e) : pt x e 0 = .inl (ends e).1 := rfl
lemma pt_last (e) : pt x e (x e + 1) = .inl (ends e).2 := by simp [pt]
lemma pt_mid (e) (i : Fin (x e)) : pt x e (i + 1) = .inr ⟨e, i⟩ := by simp [pt]

lemma pt_ne (e) (i : ℕ) (hi : i ≤ x e) : pt x e i ≠ pt x e (i + 1) := by
  have hne : ∀ e, (ends e).1 ≠ (ends e).2 := by decide
  rcases Nat.eq_zero_or_pos i with rfl | h
  · rw [pt_zero]
    rcases Nat.eq_zero_or_pos (x e) with h0 | h0
    · have := pt_last (x := x) e
      rw [h0] at this; rw [this]; simpa using hne e
    · rw [pt_mid e ⟨0, h0⟩]; simp
  · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
    rw [pt_mid e ⟨j, by omega⟩]
    by_cases h2 : j + 1 < x e
    · rw [pt_mid e ⟨j + 1, h2⟩]; simp
    · have : j + 1 = x e := by omega
      rw [this, pt_last]; simp

lemma adj_iff (u w : SV x) : (Sub x).Adj u w ↔ w ∈ nbrs x u := by
  rw [Sub, SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨-, ⟨e, i, hi, rfl, rfl⟩ | ⟨e, i, hi, rfl, rfl⟩⟩
    · rcases Nat.eq_zero_or_pos i with rfl | h
      · rw [pt_zero]; simp only [nbrs, List.mem_flatMap]
        exact ⟨e, List.mem_finRange e, by simp⟩
      · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
        rw [pt_mid e ⟨j, by omega⟩]; simp [nbrs]
    · rcases Nat.lt_or_ge i (x e) with h | h
      · rw [pt_mid e ⟨i, h⟩]; simp [nbrs]
      · obtain rfl : i = x e := by omega
        rw [pt_last]; simp only [nbrs, List.mem_flatMap]
        exact ⟨e, List.mem_finRange e, by simp⟩
  · rcases u with v | ⟨e, i⟩
    · simp only [nbrs, List.mem_flatMap, List.mem_append]
      rintro ⟨e, -, h | h⟩
      · split_ifs at h with hv
        · simp only [List.mem_singleton] at h
          subst hv h
          exact ⟨pt_ne e 0 (by omega), Or.inl ⟨e, 0, by omega, rfl, rfl⟩⟩
        · simp at h
      · split_ifs at h with hv
        · simp only [List.mem_singleton] at h
          subst hv h
          rw [← pt_last e]
          exact ⟨(pt_ne e _ le_rfl).symm, Or.inr ⟨e, x e, le_rfl, rfl, rfl⟩⟩
        · simp at h
    · simp only [nbrs, List.mem_cons, List.not_mem_nil, or_false]
      have hi := i.2
      rw [← pt_mid e i]
      rintro (rfl | rfl)
      · exact ⟨(pt_ne e _ (by omega)).symm, Or.inr ⟨e, i, by omega, rfl, rfl⟩⟩
      · exact ⟨pt_ne e _ (by omega), Or.inl ⟨e, i + 1, by omega, rfl, rfl⟩⟩

end GeodeticPetersen
