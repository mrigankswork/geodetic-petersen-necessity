import NecBase

/-! Necessity of the three conditions of Frasser (arXiv:2202.10663, section 3.A) for subdivisions of the Petersen graph. -/

namespace GeodeticPetersen
open SimpleGraph

/-! ## Statement -/

/-- Adjacency in the Petersen graph. -/
def PA (u v : Fin 10) : Prop := ∃ e, ends e = (u, v) ∨ ends e = (v, u)

/-- Bit table of the adjacency, used only to decide `PA` cheaply. -/
def paTab (u v : Fin 10) : Bool := Nat.testBit 0x4c251248642a0c2c15098380 (10 * u.val + v.val)

lemma paTab_iff : ∀ u v, paTab u v = true ↔ ∃ e, ends e = (u, v) ∨ ends e = (v, u) := by decide +kernel

instance : DecidableRel PA := fun u v => decidable_of_iff (paTab u v = true) (paTab_iff u v)

/-- Number of edges of the segment joining the nodes `u` and `v` (0 if there is none). -/
def seg (x : Fin 15 → ℕ) (u v : Fin 10) : ℕ := ∑ e, if ends e = (u, v) ∨ ends e = (v, u) then x e + 1 else 0

/-- `c 0, c 1, …, c (n-1)` are the nodes of a cycle with `n` segments. -/
def IsCyc {n : ℕ} [NeZero n] (c : Fin n → Fin 10) : Prop := Function.Injective c ∧ ∀ i, PA (c i) (c (i + 1))

/-- The length of that cycle. -/
def cycLen (x : Fin 15 → ℕ) {n : ℕ} [NeZero n] (c : Fin n → Fin 10) : ℕ := ∑ i, seg x (c i) (c (i + 1))

/-- (1) Each path composed of two successive segments is a geodesic. -/
def Cond1 (x : Fin 15 → ℕ) : Prop := ∀ u v w, PA u v → PA v w → u ≠ w →
  (Sub x).dist (.inl u) (.inl w) = seg x u v + seg x v w

/-- (2) Each cycle containing five segments has odd length. -/
def Cond2 (x : Fin 15 → ℕ) : Prop := ∀ c : Fin 5 → Fin 10, IsCyc c → Odd (cycLen x c)

/-- (3) All cycles containing six segments have equal length. -/
def Cond3 (x : Fin 15 → ℕ) : Prop := ∀ c c' : Fin 6 → Fin 10, IsCyc c → IsCyc c' → cycLen x c = cycLen x c'

/-- The necessity conjecture for the Petersen graph. -/
def Necessity : Prop := ∀ x : Fin 15 → ℕ, Geodetic (Sub x) → Cond1 x ∧ Cond2 x ∧ Cond3 x

/-! ## Segments -/

variable {x : Fin 15 → ℕ}

lemma edge_unique : ∀ e e' : Fin 15, (ends e = ends e' ∨ ends e = (ends e').swap) → e = e' := by decide

lemma seg_eq {e : Fin 15} {u v : Fin 10} (h : ends e = (u, v) ∨ ends e = (v, u)) : seg x u v = x e + 1 := by
  unfold seg
  rw [Finset.sum_eq_single e]
  · rw [if_pos h]
  · intro b _ hb
    rw [if_neg]
    intro hb'
    apply hb
    apply edge_unique
    rcases h with h | h <;> rcases hb' with h' | h' <;> rw [h, h'] <;> simp
  · simp

lemma seg_comm (u v : Fin 10) : seg x u v = seg x v u := by
  unfold seg; exact Finset.sum_congr rfl fun e _ => by simp only [or_comm]

/-! ## Distances along a segment -/

lemma step_adj (e) {i : ℕ} (hi : i ≤ x e) : (Sub x).Adj (pt x e i) (pt x e (i + 1)) := by
  rw [Sub, SimpleGraph.fromRel_adj]
  exact ⟨pt_ne e i hi, Or.inl ⟨e, i, hi, rfl, rfl⟩⟩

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

end GeodeticPetersen
