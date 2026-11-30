import NecA

/-! Good turns, the parity rule (R) on 5-cycles, and the labelled Petersen graph around a path with four segments. -/

namespace GeodeticPetersen

variable {l D : Fin 10 → Fin 10 → ℕ}

lemma Sys.T_comm (S : Sys l D) {s u v} : T l D s u v ↔ T l D s v u := by
  unfold T; rw [S.lsymm v u]; exact or_comm

/-- Two different neighbours cannot both start the geodesic from `s` to `t`. -/
lemma Sys.no2 (S : Sys l D) {s t w w'} (h : PA s w) (h' : PA s w') (hne : w ≠ w') (e : D s t = l s w + D w t)
    (e' : D s t = l s w' + D w' t) : False := hne (S.uniq s t w w' h h' e e')

lemma Sys.good (S : Sys l D) {a b c} (h1 : PA a b) (h2 : PA b c) (hne : a ≠ c) :
    T l D a b c ↔ D a c = l a b + l b c := by
  have e := S.edge h1
  unfold T
  constructor
  · rintro (h | h)
    · omega
    · exfalso
      refine S.no2 (s := b) (t := a) h2 (PA_symm h1) (Ne.symm hne) ?_ ?_
      · rw [S.dsymm b a, S.dsymm c a, h]; omega
      · rw [S.dsymm b a, S.d0, S.lsymm b a]; omega
  · intro h; left; omega

lemma Sys.good_symm (S : Sys l D) {a b c} (h1 : PA a b) (h2 : PA b c) (hne : a ≠ c) :
    T l D a b c ↔ T l D c b a := by
  rw [S.good h1 h2 hne, S.good (PA_symm h2) (PA_symm h1) hne.symm, S.dsymm c a, S.lsymm c b, S.lsymm b a]
  constructor <;> intro h <;> omega

lemma girth : ∀ s a, PA s a → ∀ b, PA a b → ∀ c, PA b c → ∀ d, PA c d → PA d s →
    s ≠ b ∧ s ≠ c ∧ a ≠ c ∧ a ≠ d ∧ b ≠ d := by decide +kernel

/-- Rule (R): an even 5-cycle has exactly one, an odd 5-cycle zero or two of its three far edges in `T s`. -/
lemma Sys.R5 (S : Sys l D) {s a b c d} (h1 : PA s a) (h2 : PA a b) (h3 : PA b c) (h4 : PA c d) (h5 : PA d s) :
    ((l s a + l a b + l b c + l c d + l d s) % 2 = 0 →
      (T l D s a b ∧ ¬ T l D s b c ∧ ¬ T l D s c d) ∨ (¬ T l D s a b ∧ T l D s b c ∧ ¬ T l D s c d) ∨
      (¬ T l D s a b ∧ ¬ T l D s b c ∧ T l D s c d)) ∧
    ((l s a + l a b + l b c + l c d + l d s) % 2 = 1 →
      (¬ T l D s a b ∧ ¬ T l D s b c ∧ ¬ T l D s c d) ∨ (T l D s a b ∧ T l D s b c ∧ ¬ T l D s c d) ∨
      (T l D s a b ∧ ¬ T l D s b c ∧ T l D s c d) ∨ (¬ T l D s a b ∧ T l D s b c ∧ T l D s c d)) := by
  obtain ⟨n1, n2, n3, n4, n5⟩ := girth s a h1 b h2 c h3 d h4 h5
  have ea := S.edge h1
  have ed := S.edge (PA_symm h5)
  have sd := S.lsymm d s
  have par : ∀ u v, PA u v → (T l D s u v ∧ (l u v + D s u + D s v) % 2 = 0) ∨
      (¬ T l D s u v ∧ (l u v + D s u + D s v) % 2 = 1) := by
    intro u v h
    have := S.tri s u v h
    unfold T; omega
  have notall : ¬ (T l D s a b ∧ T l D s b c ∧ T l D s c d) := by
    rintro ⟨q1, q2, q3⟩
    have g1 := (S.good h1 h2 n1).1 q1
    have g3 := (S.good (PA_symm h5) (PA_symm h4) n2).1 (S.T_comm.1 q3)
    have s1 := S.lsymm b c; have s2 := S.lsymm c d; have s3 := S.lsymm a b
    rcases q2 with q2 | q2
    · refine S.no2 (s := c) (t := s) (PA_symm h3) h4 n5 ?_ ?_
      · rw [S.dsymm c s, S.dsymm b s]; omega
      · rw [S.dsymm c s, S.dsymm d s]; omega
    · refine S.no2 (s := b) (t := s) (PA_symm h2) h3 n3 ?_ ?_
      · rw [S.dsymm b s, S.dsymm a s]; omega
      · rw [S.dsymm b s, S.dsymm c s]; omega
  have p1 := par a b h2
  have p2 := par b c h3
  have p3 := par c d h4
  generalize T l D s a b = A at *
  generalize T l D s b c = B at *
  generalize T l D s c d = C at *
  rcases p1 with ⟨t1, p1⟩ | ⟨t1, p1⟩ <;> rcases p2 with ⟨t2, p2⟩ | ⟨t2, p2⟩ <;> rcases p3 with ⟨t3, p3⟩ | ⟨t3, p3⟩ <;>
    simp only [t1, t2, t3, not_true_eq_false, not_false_eq_true, and_true, and_false, or_true, or_false,
      true_and, implies_true, imp_false, and_self] at notall ⊢ <;> omega

/-- Exactly one of three. -/
structure Ex1 (A B C : Prop) : Prop where
  a : A → ¬ B ∧ ¬ C
  b : B → ¬ A ∧ ¬ C
  c : C → ¬ A ∧ ¬ B
  na : ¬ B → ¬ C → A
  nb : ¬ A → ¬ C → B
  nc : ¬ A → ¬ B → C

/-- Zero or two of three. -/
structure Ex02 (A B C : Prop) : Prop where
  ab : A → ¬ B → C
  ac : A → ¬ C → B
  ba : B → ¬ A → C
  bc : B → ¬ C → A
  ca : C → ¬ A → B
  cb : C → ¬ B → A
  nall : A → B → ¬ C

/-- The inequalities between the vertices of a 5-cycle, packed so that `omega` does not split on them. -/
structure Gir (s a b c d : Fin 10) : Prop where
  sb : s ≠ b
  sc : s ≠ c
  ac : a ≠ c
  ad : a ≠ d
  bd : b ≠ d

lemma gir {s a b c d : Fin 10} (h1 : PA s a) (h2 : PA a b) (h3 : PA b c) (h4 : PA c d) (h5 : PA d s) : Gir s a b c d := by
  obtain ⟨n1, n2, n3, n4, n5⟩ := girth s a h1 b h2 c h3 d h4 h5
  exact ⟨n1, n2, n3, n4, n5⟩

lemma Sys.even (S : Sys l D) {s a b c d} (h1 : PA s a) (h2 : PA a b) (h3 : PA b c) (h4 : PA c d) (h5 : PA d s)
    (hp : (l s a + l a b + l b c + l c d + l d s) % 2 = 0) : Ex1 (T l D s a b) (T l D s b c) (T l D s c d) := by
  have := (S.R5 h1 h2 h3 h4 h5).1 hp
  constructor <;> tauto

lemma Sys.odd (S : Sys l D) {s a b c d} (h1 : PA s a) (h2 : PA a b) (h3 : PA b c) (h4 : PA c d) (h5 : PA d s)
    (hp : (l s a + l a b + l b c + l c d + l d s) % 2 = 1) : Ex02 (T l D s a b) (T l D s b c) (T l D s c d) := by
  have := (S.R5 h1 h2 h3 h4 h5).2 hp
  constructor <;> tauto

/-- Two far edges in `T s`: the cycle is odd. -/
lemma Sys.odd_of (S : Sys l D) {s a b c d} (h1 : PA s a) (h2 : PA a b) (h3 : PA b c) (h4 : PA c d) (h5 : PA d s)
    (ha : T l D s a b) (hb : T l D s b c) : (l s a + l a b + l b c + l c d + l d s) % 2 = 1 := by
  by_contra hne
  exact ((S.even h1 h2 h3 h4 h5 (by omega)).a ha).1 hb

/-- If the geodesic from `a` to `c` starts with `b`, the turn `a m c` through another vertex is bad. -/
lemma Sys.bad_of (S : Sys l D) {a b m c : Fin 10} (hab : PA a b) (hb : D a c = l a b + D b c) (ham : PA a m)
    (hmc : PA m c) (hne : b ≠ m) (hac : a ≠ c) : ¬ T l D a m c := fun h => by
  have e := (S.good ham hmc hac).1 h
  have e2 := S.edge hmc
  exact S.no2 hab ham hne hb (by omega)

lemma nbr3 : ∀ r a, PA r a → ∀ b, PA r b → a ≠ b → ∀ c, PA r c → a ≠ c → b ≠ c → ∀ w, PA r w →
    w = a ∨ w = b ∨ w = c := by decide +kernel

/-- The Petersen graph labelled by a hexagon `v p0 p1 p2 p3 p4` and the opposite claw with centre `c`. -/
structure Lab (v p0 p1 p2 p3 p4 q r t c : Fin 10) : Prop where
  v0 : PA v p0
  e01 : PA p0 p1
  e12 : PA p1 p2
  e23 : PA p2 p3
  e34 : PA p3 p4
  v4 : PA v p4
  q0 : PA q p0
  q3 : PA q p3
  r1 : PA r p1
  r4 : PA r p4
  tv : PA t v
  t2 : PA t p2
  cq : PA c q
  cr : PA c r
  ct : PA c t

variable {v p0 p1 p2 p3 p4 q r t c : Fin 10}

lemma Lab.rev (L : Lab v p0 p1 p2 p3 p4 q r t c) : Lab v p4 p3 p2 p1 p0 r q t c :=
  ⟨L.v4, PA_symm L.e34, PA_symm L.e23, PA_symm L.e12, PA_symm L.e01, L.v0, L.r4, L.r1, L.q3, L.q0, L.tv, L.t2, L.cr,
    L.cq, L.ct⟩

lemma Lab.caseI (L : Lab v p0 p1 p2 p3 p4 q r t c) : Lab v t c q p3 p4 p2 r p0 p1 :=
  ⟨PA_symm L.tv, PA_symm L.ct, L.cq, L.q3, L.e34, L.v4, PA_symm L.t2, L.e23, PA_symm L.cr, L.r4, PA_symm L.v0,
    PA_symm L.q0, L.e12, PA_symm L.r1, PA_symm L.e01⟩

lemma Lab.caseII (L : Lab v p0 p1 p2 p3 p4 q r t c) : Lab p2 t c r p4 p3 v q p1 p0 :=
  ⟨PA_symm L.t2, PA_symm L.ct, L.cr, L.r4, PA_symm L.e34, L.e23, PA_symm L.tv, L.v4, PA_symm L.cq, L.q3, L.e12,
    PA_symm L.r1, PA_symm L.v0, PA_symm L.q0, L.e01⟩

lemma notri : ∀ a b, PA a b → ∀ c, PA b c → ¬ PA c a := by decide +kernel

set_option synthInstance.maxHeartbeats 400000 in
set_option synthInstance.maxSize 4096 in
lemma exists_lab : ∀ p0 p1, PA p0 p1 → ∀ p2, PA p1 p2 → p0 ≠ p2 → ∀ p3, PA p2 p3 → p1 ≠ p3 → ∀ p4, PA p3 p4 →
    p2 ≠ p4 → ¬ PA p0 p4 → ∃ v, PA v p0 ∧ PA v p4 ∧ ∃ q, PA q p0 ∧ PA q p3 ∧ ∃ r, PA r p1 ∧ PA r p4 ∧
      ∃ t, PA t v ∧ PA t p2 ∧ ∃ c, PA c q ∧ PA c r ∧ PA c t := by decide +kernel

end GeodeticPetersen
