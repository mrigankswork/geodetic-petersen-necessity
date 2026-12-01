import Mathlib.Data.Nat.Notation

/-! Finite checks for the Hoffman-Singleton graph (Robertson's pentagons and pentagrams), in a file with few imports to keep memory low. -/

namespace GeodeticMoore

/-- Vertex `5a+b`, `a < 10`, `b < 5`: vertex `b` of the pentagon `a` (if `a < 5`) or of the pentagram `a-5`. Pentagon vertices `b`, `c` are joined
if `b - c = ±1`, pentagram vertices if `b - c = ±2`, vertex `b` of pentagon `h` and vertex `c` of pentagram `i` if `c = hi + b` (modulo 5). -/
def hsTab (u v : ℕ) : Bool :=
  if u / 5 < 5 then
    if v / 5 < 5 then u / 5 == v / 5 && ((u % 5 + 1) % 5 == v % 5 || (v % 5 + 1) % 5 == u % 5)
    else (u / 5 * (v / 5 - 5) + u % 5) % 5 == v % 5
  else
    if v / 5 < 5 then (v / 5 * (u / 5 - 5) + v % 5) % 5 == u % 5
    else u / 5 == v / 5 && ((u % 5 + 2) % 5 == v % 5 || (v % 5 + 2) % 5 == u % 5)

/-- A common neighbour of two different non-adjacent vertices `5a+b`, `5c+d`. -/
def hsWit (u v : ℕ) : ℕ :=
  if u / 5 < 5 then
    if v / 5 < 5 then
      if u / 5 == v / 5 then 5 * (u / 5) + (u % 5 + 3 * (v % 5 + 5 - u % 5)) % 5
      else 25 + 5 * (((v % 5 + 5 - u % 5) * ((u / 5 + 5 - v / 5) % 5) ^ 3) % 5) +
        (u / 5 * (((v % 5 + 5 - u % 5) * ((u / 5 + 5 - v / 5) % 5) ^ 3) % 5) + u % 5) % 5
    else
      if (v % 5 + 5 - (u / 5 * (v / 5 - 5) + u % 5) % 5) % 5 == 1 || (v % 5 + 5 - (u / 5 * (v / 5 - 5) + u % 5) % 5) % 5 == 4
      then 5 * (u / 5) + (u % 5 + (v % 5 + 5 - (u / 5 * (v / 5 - 5) + u % 5) % 5)) % 5
      else 5 * (v / 5) + (u / 5 * (v / 5 - 5) + u % 5) % 5
  else
    if v / 5 < 5 then
      if (u % 5 + 5 - (v / 5 * (u / 5 - 5) + v % 5) % 5) % 5 == 1 || (u % 5 + 5 - (v / 5 * (u / 5 - 5) + v % 5) % 5) % 5 == 4
      then 5 * (v / 5) + (v % 5 + (u % 5 + 5 - (v / 5 * (u / 5 - 5) + v % 5) % 5)) % 5
      else 5 * (u / 5) + (v / 5 * (u / 5 - 5) + v % 5) % 5
    else
      if u / 5 == v / 5 then 5 * (u / 5) + (u % 5 + 3 * (v % 5 + 5 - u % 5)) % 5
      else 5 * (((v % 5 + 5 - u % 5) * ((v / 5 + 5 - u / 5) % 5) ^ 3) % 5) +
        (u % 5 + 20 - ((v % 5 + 5 - u % 5) * ((v / 5 + 5 - u / 5) % 5) ^ 3) % 5 * (u / 5 - 5)) % 5

/-- Symmetry and the common neighbours, as one Boolean test for the vertex `u`. -/
def hsTest (u : ℕ) : Bool :=
  (List.range 50).all fun v => (hsTab u v == hsTab v u) &&
    (u == v || hsTab u v || (Nat.blt (hsWit u v) 50 && hsTab u (hsWit u v) && hsTab (hsWit u v) v))

/-- Irreflexivity and degree 7, as one Boolean test for the vertex `u`. -/
def hsDeg (u : ℕ) : Bool := !hsTab u u && ((List.range 50).filter (hsTab u)).length == 7

theorem hsTest_all : (List.range 50).all hsTest = true := by decide +kernel
theorem hsDeg_all : (List.range 50).all hsDeg = true := by decide +kernel

theorem hsTest_one (u v : Fin 50) : (hsTab u v == hsTab v u) = true ∧
    (u.val = v.val ∨ hsTab u v = true ∨ (hsWit u v < 50 ∧ hsTab u (hsWit u v) = true ∧ hsTab (hsWit u v) v = true)) := by
  have h := List.all_eq_true.1 hsTest_all u.val (List.mem_range.2 u.isLt)
  have h2 := List.all_eq_true.1 h v.val (List.mem_range.2 v.isLt)
  simp only [Bool.and_eq_true, Bool.or_eq_true, Nat.blt_eq, beq_iff_eq] at h2
  refine ⟨by simpa using h2.1, ?_⟩
  rcases h2.2 with (h3 | h3) | h3
  · exact Or.inl h3
  · exact Or.inr (Or.inl h3)
  · exact Or.inr (Or.inr ⟨h3.1.1, h3.1.2, h3.2⟩)

theorem hsTab_symm (u v : Fin 50) (h : hsTab u v = true) : hsTab v u = true := by
  have := (hsTest_one u v).1
  rw [beq_iff_eq] at this
  rw [← this]; exact h

theorem hsTab_irrefl (u : Fin 50) : ¬ hsTab u u = true := by
  have h := List.all_eq_true.1 hsDeg_all u.val (List.mem_range.2 u.isLt)
  simp only [hsDeg, Bool.and_eq_true, Bool.not_eq_true'] at h
  rw [h.1]; simp

theorem hs_deg (u : Fin 50) : ((List.range 50).filter (hsTab u)).length = 7 := by
  have h := List.all_eq_true.1 hsDeg_all u.val (List.mem_range.2 u.isLt)
  simp only [hsDeg, Bool.and_eq_true, beq_iff_eq] at h
  exact h.2

theorem hs_diam (v w : Fin 50) (h : v ≠ w) : hsTab v w = true ∨ ∃ y : Fin 50, hsTab v y = true ∧ hsTab y w = true := by
  rcases (hsTest_one v w).2 with h1 | h1 | ⟨h1, h2, h3⟩
  · exact absurd (Fin.ext h1) h
  · exact Or.inl h1
  · exact Or.inr ⟨⟨hsWit v w, h1⟩, h2, h3⟩

end GeodeticMoore
