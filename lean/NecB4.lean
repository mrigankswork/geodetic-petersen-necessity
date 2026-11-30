import NecB2

/-! Step B4: there is no bad turn. -/

namespace GeodeticPetersen

variable {l D : Fin 10 → Fin 10 → ℕ} {v0 v1 v2 v3 v4 w0 w1 w2 w3 w4 : Fin 10}

/-- A pentagon `v`, its spokes, and the complementary pentagram `w`. -/
structure P5 (v0 v1 v2 v3 v4 w0 w1 w2 w3 w4 : Fin 10) : Prop where
  a0 : PA v0 v1
  a1 : PA v1 v2
  a2 : PA v2 v3
  a3 : PA v3 v4
  a4 : PA v4 v0
  s0 : PA v0 w0
  s1 : PA v1 w1
  s2 : PA v2 w2
  s3 : PA v3 w3
  s4 : PA v4 w4
  b0 : PA w0 w2
  b1 : PA w1 w3
  b2 : PA w2 w4
  b3 : PA w3 w0
  b4 : PA w4 w1

lemma P5.rot (P : P5 v0 v1 v2 v3 v4 w0 w1 w2 w3 w4) : P5 v1 v2 v3 v4 v0 w1 w2 w3 w4 w0 :=
  ⟨P.a1, P.a2, P.a3, P.a4, P.a0, P.s1, P.s2, P.s3, P.s4, P.s0, P.b1, P.b2, P.b3, P.b4, P.b0⟩

lemma P5.refl (P : P5 v0 v1 v2 v3 v4 w0 w1 w2 w3 w4) : P5 v0 v4 v3 v2 v1 w0 w4 w3 w2 w1 :=
  ⟨PA_symm P.a4, PA_symm P.a3, PA_symm P.a2, PA_symm P.a1, PA_symm P.a0, P.s0, P.s4, P.s3, P.s2, P.s1, PA_symm P.b3,
    PA_symm P.b2, PA_symm P.b1, PA_symm P.b0, PA_symm P.b4⟩

set_option synthInstance.maxHeartbeats 400000 in
set_option synthInstance.maxSize 4096 in
lemma exists_P5 : ∀ v0 v1, PA v0 v1 → ∀ v2, PA v1 v2 → ∀ v3, PA v2 v3 → ∀ v4, PA v3 v4 → PA v4 v0 →
    ∃ w0, PA v0 w0 ∧ ∃ w2, PA v2 w2 ∧ PA w0 w2 ∧ ∃ w4, PA v4 w4 ∧ PA w2 w4 ∧ ∃ w1, PA v1 w1 ∧ PA w4 w1 ∧
      ∃ w3, PA v3 w3 ∧ PA w1 w3 ∧ PA w3 w0 := by decide +kernel

/-- All five turns of the pentagon are bad. -/
structure Bad5 (l D : Fin 10 → Fin 10 → ℕ) (v0 v1 v2 v3 v4 : Fin 10) : Prop where
  t1 : ¬ T l D v0 v1 v2
  t2 : ¬ T l D v1 v2 v3
  t3 : ¬ T l D v2 v3 v4
  t4 : ¬ T l D v3 v4 v0
  t0 : ¬ T l D v4 v0 v1

lemma Bad5.rot (B : Bad5 l D v0 v1 v2 v3 v4) : Bad5 l D v1 v2 v3 v4 v0 := ⟨B.t2, B.t3, B.t4, B.t0, B.t1⟩

lemma Bad5.refl (S : Sys l D) (P : P5 v0 v1 v2 v3 v4 w0 w1 w2 w3 w4) (B : Bad5 l D v0 v1 v2 v3 v4) :
    Bad5 l D v0 v4 v3 v2 v1 := by
  have g := gir P.a0 P.a1 P.a2 P.a3 P.a4
  exact ⟨fun h => B.t4 ((S.good_symm P.a3 P.a4 g.sc.symm).2 h), fun h => B.t3 ((S.good_symm P.a2 P.a3 g.bd).2 h),
    fun h => B.t2 ((S.good_symm P.a1 P.a2 g.ac).2 h), fun h => B.t1 ((S.good_symm P.a0 P.a1 g.sb).2 h),
    fun h => B.t0 ((S.good_symm P.a4 P.a0 g.ad.symm).2 h)⟩

section
variable (S : Sys l D) (P : P5 v0 v1 v2 v3 v4 w0 w1 w2 w3 w4) (B : Bad5 l D v0 v1 v2 v3 v4)
include S P B

/-- (i) -/
lemma stepi : D v0 v2 = l v0 w0 + l w0 w2 + l w2 v2 := by
  have g := gir P.a0 P.a1 P.a2 P.a3 P.a4
  obtain ⟨p, q, hp, hq, hqb, hne, hd⟩ := S.three P.a0 P.a1 g.sb B.t1
  have n1 : v1 ≠ w0 := fun h => by subst h; exact notri v1 v2 P.a1 w2 P.s2 (PA_symm P.b0)
  have n4 : v4 ≠ w0 := fun h => by subst h; exact notri v4 v3 (PA_symm P.a3) w3 P.s3 P.b3
  rcases nbr3 v0 v1 P.a0 v4 (PA_symm P.a4) g.ad w0 P.s0 n1 n4 p hp with rfl | rfl | rfl
  · exact absurd rfl hne
  · exfalso
    have hq3 : q = v3 := (no4cyc p q hq v2 hqb (fun h => g.bd h.symm) v3 (PA_symm P.a3) (PA_symm P.a2))
    subst hq3
    have t := S.tr v0 q v2; have e := S.edge hqb; have t2 := S.tr v0 p q; have e1 := S.edge hp; have e2 := S.edge hq
    exact (B.refl S P).t1 ((S.good hp hq g.sc).2 (by omega))
  · have hw : p ≠ v2 := fun h => notri v0 v1 P.a0 v2 P.a1 (by rw [← h]; exact PA_symm hp)
    have hq2 : q = w2 := no4cyc p q hq v2 hqb hw w2 P.b0 (PA_symm P.s2)
    subst hq2
    exact hd

/-- (i), as good turns. -/
lemma goodw : T l D v0 w0 w2 := by
  have h := stepi S P B
  have t := S.tr v0 w2 v2; have e := S.edge (PA_symm P.s2); have t2 := S.tr v0 w0 w2
  have e1 := S.edge P.s0; have e2 := S.edge P.b0
  left; omega

lemma goodw' : T l D v0 w0 w3 := goodw S P.refl (B.refl S P)

/-- (ii) -/
lemma stepii : T l D v0 v1 w1 := by
  by_contra hb
  have g := gir P.a0 P.a1 P.a2 P.a3 P.a4
  have h01 : v0 ≠ w1 := fun h => by subst h; exact notri v0 v4 (PA_symm P.a4) w4 P.s4 P.b4
  have n1 : v1 ≠ w0 := fun h => by subst h; exact notri v1 v2 P.a1 w2 P.s2 (PA_symm P.b0)
  have n4 : v4 ≠ w0 := fun h => by subst h; exact notri v4 v3 (PA_symm P.a3) w3 P.s3 P.b3
  obtain ⟨p, q, hp, hq, hqb, hne, hd⟩ := S.three P.a0 P.s1 h01 hb
  rcases nbr3 v0 v1 P.a0 v4 (PA_symm P.a4) g.ad w0 P.s0 n1 n4 p hp with rfl | rfl | rfl
  · exact absurd rfl hne
  · have := (S.allbad P.a0 P.s1 h01 hb hp hq hqb hd P.s0 (PA_symm P.b3) (PA_symm P.b1) (Ne.symm n4)).1
    exact this (goodw' S P B)
  · have := (S.allbad P.a0 P.s1 h01 hb hp hq hqb hd (PA_symm P.a4) P.s4 P.b4 n4).2.1
    have hv : v4 ≠ w1 := fun h => notri v4 v0 P.a4 v1 P.a0 (by rw [h]; exact P.s1)
    have hg : T l D v4 w4 w1 := goodw S P.rot.rot.rot.rot B.rot.rot.rot.rot
    exact this ((S.good_symm P.s4 P.b4 hv).1 hg)

lemma stepii' : T l D v0 v4 w4 := stepii S P.refl (B.refl S P)

/-- (iii) -/
lemma stepiii : D v0 v2 + D v1 v3 = D v0 v3 + D v1 v2 := by
  have g := gir P.a0 P.a1 P.a2 P.a3 P.a4
  have B' := B.refl S P
  have o3 := S.odd P.a3 P.a4 P.a0 P.a1 P.a2 (S.odd5 P.a3 P.a4 P.a0 P.a1 P.a2)
  have o0 := S.odd P.a0 P.a1 P.a2 P.a3 P.a4 (S.odd5 P.a0 P.a1 P.a2 P.a3 P.a4)
  refine S.star v0 v1 v2 v3 P.a0 P.a2 ?_ ?_ ?_ ?_
  · rintro (⟨h, -⟩ | ⟨h, -⟩)
    · exact g.sb h
    · exact g.sc h
  · intro h; exact B'.t4 (S.T_comm.1 h)
  · intro h
    exact B'.t3 (S.T_comm.1 (o3.ba h B.t4))
  · intro h
    exact B'.t1 (S.T_comm.1 (o0.ba h B.t1))

/-- (iv) -/
lemma stepiv : l v0 v1 + l v1 w1 + (l v4 v3 + l v3 w3) = l v0 w0 + l w0 w3 + (l v4 w4 + l w4 w1) := by
  have P4 := P.rot.rot.rot.rot; have B4 := B.rot.rot.rot.rot
  have P3 := P.rot.rot.rot; have B3 := B.rot.rot.rot
  have P1 := P.rot; have B1 := B.rot
  have h1 : T l D v0 v1 w1 := stepii S P B
  have h2 : T l D v0 w0 w3 := goodw' S P B
  have h3 : T l D v4 v3 w3 := stepii' S P4 B4
  have h4 : T l D v4 w4 w1 := goodw S P4 B4
  have k1 : T l D v1 v0 w0 := stepii' S P1 B1
  have k3 : T l D v3 v4 w4 := stepii S P3 B3
  have g0 := gir P.a0 P.s1 P.b1 P.b3 (PA_symm P.s0)
  have g4 := gir (PA_symm P.a3) P.s3 (PA_symm P.b1) (PA_symm P.b4) (PA_symm P.s4)
  have e1 := (S.good P.a0 P.s1 g0.sb).1 h1
  have e2 := (S.good P.s0 (PA_symm P.b3) g0.sc).1 h2
  have e3 := (S.good (PA_symm P.a3) P.s3 g4.sb).1 h3
  have e4 := (S.good P.s4 P.b4 g4.sc).1 h4
  -- the hypotheses of (*)
  have o0 := S.odd P.a0 P.s1 P.b1 P.b3 (PA_symm P.s0) (S.odd5 P.a0 P.s1 P.b1 P.b3 (PA_symm P.s0))
  have f0 : ¬ T l D v0 w1 w3 := fun h => o0.nall h1 h (S.T_comm.1 h2)
  have o1 := S.odd (PA_symm P.s1) (PA_symm P.a0) (PA_symm P.a4) P.s4 P.b4
    (S.odd5 (PA_symm P.s1) (PA_symm P.a0) (PA_symm P.a4) P.s4 P.b4)
  have f1 : ¬ T l D w1 v0 v4 := fun h => o1.nall ((S.good_symm P.a0 P.s1 g0.sb).1 h1) h
    (S.T_comm.1 ((S.good_symm P.s4 P.b4 g4.sc).1 h4))
  have o3 := S.odd P.b3 (PA_symm P.s0) (PA_symm P.a4) (PA_symm P.a3) P.s3
    (S.odd5 P.b3 (PA_symm P.s0) (PA_symm P.a4) (PA_symm P.a3) P.s3)
  have f3 : ¬ T l D w3 v0 v4 := fun h => o3.nall ((S.good_symm P.s0 (PA_symm P.b3) g0.sc).1 h2) h
    (S.T_comm.1 ((S.good_symm (PA_symm P.a3) P.s3 g4.sb).1 h3))
  have hst := S.star v0 v4 w1 w3 (PA_symm P.a4) P.b1 (by
    rintro (⟨h, -⟩ | ⟨h, -⟩)
    · exact g0.sb h
    · exact g0.sc h) f1 f3 f0
  omega

lemma no_bad5 : False := by
  have P1 := P.rot; have P2 := P1.rot; have P3 := P2.rot; have P4 := P3.rot
  have B1 := B.rot; have B2 := B1.rot; have B3 := B2.rot; have B4 := B3.rot
  have i0 := stepi S P B; have i1 := stepi S P1 B1; have i2 := stepi S P2 B2
  have i3 := stepi S P3 B3; have i4 := stepi S P4 B4
  have t0 := stepiii S P B; have t1 := stepiii S P1 B1; have t2 := stepiii S P2 B2
  have t3 := stepiii S P3 B3; have t4 := stepiii S P4 B4
  have q0 := stepiv S P B; have q1 := stepiv S P1 B1; have q2 := stepiv S P2 B2
  have q3 := stepiv S P3 B3; have q4 := stepiv S P4 B4
  have e0 := S.edge P.a0; have e1 := S.edge P.a1; have e2 := S.edge P.a2; have e3 := S.edge P.a3; have e4 := S.edge P.a4
  have p0 := S.lpos _ _ P.s0
  simp only [S.dsymm v3 v0, S.dsymm v4 v1, S.dsymm v2 v0, S.dsymm v3 v1, S.dsymm v4 v2, S.lsymm w0 v0, S.lsymm w1 v1,
    S.lsymm w2 v2, S.lsymm w3 v3, S.lsymm w4 v4, S.lsymm v1 v0, S.lsymm v2 v1, S.lsymm v3 v2, S.lsymm v4 v3, S.lsymm v0 v4,
    S.lsymm w2 w0, S.lsymm w3 w1, S.lsymm w4 w2, S.lsymm w0 w3, S.lsymm w1 w4] at *
  omega

end

lemma other_cycle : ∀ u v, PA u v → ∀ w, PA v w → u ≠ w → ∀ p, PA u p → p ≠ v → ∃ q, PA p q ∧ PA q w := by decide +kernel

/-- Every turn is good: condition (1). -/
theorem Sys.turn (S : Sys l D) {u v w : Fin 10} (huv : PA u v) (hvw : PA v w) (huw : u ≠ w) : D u w = l u v + l v w := by
  by_contra hne
  have hbad : ¬ T l D u v w := fun h => hne ((S.good huv hvw huw).1 h)
  obtain ⟨p, q, hp, hq, hqb, hpv, hd⟩ := S.three huv hvw huw hbad
  obtain ⟨p', hp', hp'v, hp'p⟩ := exists_third u v p
  obtain ⟨q', hq', hq'w⟩ := other_cycle u v huv w hvw huw p' hp' hp'v
  obtain ⟨b1, b2, b3, b4⟩ := S.allbad huv hvw huw hbad hp hq hqb hd hp' hq' hq'w hp'p
  obtain ⟨w0, s0, w2, s2, b02, w4, s4, b24, w1, s1, b41, w3, s3, b13, b30⟩ :=
    exists_P5 u v huv w hvw q' (PA_symm hq'w) p' (PA_symm hq') (PA_symm hp')
  have P : P5 u v w q' p' w0 w1 w2 w3 w4 :=
    ⟨huv, hvw, PA_symm hq'w, PA_symm hq', PA_symm hp', s0, s1, s2, s3, s4, b02, b13, b24, b30, b41⟩
  have g := gir P.a0 P.a1 P.a2 P.a3 P.a4
  exact no_bad5 S P ⟨hbad, fun h => b3 ((S.good_symm hvw (PA_symm hq'w) g.ac).1 h), b2,
    fun h => b1 ((S.good_symm (PA_symm hq') (PA_symm hp') g.sc.symm).1 h), b4⟩

end GeodeticPetersen
