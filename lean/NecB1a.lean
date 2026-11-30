import NecRule

/-! Step B1, first part: consequences (a)-(d) of a geodesic with four segments. -/

namespace GeodeticPetersen

variable {l D : Fin 10 → Fin 10 → ℕ} {v p0 p1 p2 p3 p4 q r t c : Fin 10}

/-- The distances along a geodesic `p0 p1 p2 p3 p4`. -/
structure Geo (l D : Fin 10 → Fin 10 → ℕ) (p0 p1 p2 p3 p4 : Fin 10) : Prop where
  d02 : D p0 p2 = l p0 p1 + l p1 p2
  d03 : D p0 p3 = l p0 p1 + l p1 p2 + l p2 p3
  d04 : D p0 p4 = l p0 p1 + l p1 p2 + l p2 p3 + l p3 p4
  d13 : D p1 p3 = l p1 p2 + l p2 p3
  d14 : D p1 p4 = l p1 p2 + l p2 p3 + l p3 p4
  d24 : D p2 p4 = l p2 p3 + l p3 p4

lemma Sys.geo (S : Sys l D) (h01 : PA p0 p1) (h12 : PA p1 p2) (h23 : PA p2 p3) (h34 : PA p3 p4)
    (H : D p0 p4 = l p0 p1 + l p1 p2 + l p2 p3 + l p3 p4) : Geo l D p0 p1 p2 p3 p4 := by
  have e01 := S.edge h01; have e12 := S.edge h12; have e23 := S.edge h23; have e34 := S.edge h34
  have t1 := S.tr p0 p1 p2; have t2 := S.tr p0 p2 p3; have t3 := S.tr p0 p3 p4; have t4 := S.tr p1 p2 p3
  have t6 := S.tr p0 p1 p4; have t7 := S.tr p1 p3 p4
  have t9 := S.tr p2 p3 p4; have t10 := S.tr p0 p2 p4
  have t11 := S.tr p1 p2 p4
  have d02 : D p0 p2 = l p0 p1 + l p1 p2 := by omega
  have d03 : D p0 p3 = l p0 p1 + l p1 p2 + l p2 p3 := by omega
  have d14 : D p1 p4 = l p1 p2 + l p2 p3 + l p3 p4 := by omega
  have d24 : D p2 p4 = l p2 p3 + l p3 p4 := by omega
  exact ⟨d02, d03, H, by omega, d14, d24⟩

lemma Geo.rev (G : Geo l D p0 p1 p2 p3 p4) (S : Sys l D) : Geo l D p4 p3 p2 p1 p0 := by
  have s01 := S.lsymm p0 p1; have s12 := S.lsymm p1 p2; have s23 := S.lsymm p2 p3; have s34 := S.lsymm p3 p4
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [S.dsymm, G.d24]; omega
  · rw [S.dsymm, G.d14]; omega
  · rw [S.dsymm, G.d04]; omega
  · rw [S.dsymm, G.d13]; omega
  · rw [S.dsymm, G.d03]; omega
  · rw [S.dsymm, G.d02]; omega

section
variable (S : Sys l D) (L : Lab v p0 p1 p2 p3 p4 q r t c) (G : Geo l D p0 p1 p2 p3 p4)
include S L G

lemma a_q : ¬ T l D p3 p0 q := fun h => by
  have g := gir L.q0 L.e01 L.e12 L.e23 (PA_symm L.q3)
  refine S.bad_of (PA_symm L.e23) ?_ (PA_symm L.q3) L.q0 g.sc.symm g.ad.symm (S.T_comm.1 h)
  rw [S.dsymm p3 p0, S.dsymm p2 p0, G.d03, G.d02, S.lsymm p3 p2]; omega

lemma a_v : ¬ T l D p4 p0 v := fun h => by
  have g := gir L.v0 (PA_symm L.q0) L.q3 L.e34 (PA_symm L.v4)
  refine S.bad_of (PA_symm L.e34) ?_ (PA_symm L.v4) L.v0 g.sc.symm g.ad.symm (S.T_comm.1 h)
  rw [S.dsymm p4 p0, S.dsymm p3 p0, G.d03, G.d04, S.lsymm p4 p3]; omega

/-- The segment `p3 q` is strictly shorter than the way round through `p0`. -/
lemma lt3 : l p3 q < D p3 p0 + l p0 q := by
  have g := gir L.q0 L.e01 L.e12 L.e23 (PA_symm L.q3)
  have e := S.edge (PA_symm L.q3); have e0 := S.edge (PA_symm L.q0)
  by_contra hn
  have u2 := S.tr p3 p2 q; have u3 := S.tr p2 p0 q; have u4 := S.tr p3 p0 q
  have h1 := G.d03; have h2 := G.d02; have h3 := S.dsymm p3 p0; have h4 := S.dsymm p2 p0; have h5 := S.lsymm p3 p2
  have h6 := S.edge L.e23; have h7 := S.dsymm p3 p2
  refine S.no2 (s := p3) (t := q) (PA_symm L.q3) (PA_symm L.e23) g.sc ?_ ?_
  · rw [S.d0]; omega
  · omega

lemma lt0 : l p0 q < D p0 p3 + l p3 q := by
  have g := gir L.q0 L.e01 L.e12 L.e23 (PA_symm L.q3)
  have e := S.edge (PA_symm L.q3); have e0 := S.edge (PA_symm L.q0)
  by_contra hn
  have u2 := S.tr p0 p1 q; have u3 := S.tr p1 p3 q; have u4 := S.tr p0 p3 q
  have h1 := G.d03; have h2 := G.d13; have h6 := S.edge L.e01
  refine S.no2 (s := p0) (t := q) (PA_symm L.q0) L.e01 g.sb ?_ ?_
  · rw [S.d0]; omega
  · omega

lemma b_aux : ¬ T l D p4 p0 q := by
  have g := gir L.q0 L.e01 L.e12 L.e23 (PA_symm L.q3)
  have lt := lt3 S L G
  rintro (h | h)
  · have u1 := S.tr p4 p3 q
    have e := S.edge (PA_symm L.q3); have e4 := S.edge (PA_symm L.e34)
    have h1 := G.d04; have h2 := G.d03; have h3 := S.dsymm p4 p0; have h4 := S.dsymm p3 p0; have h5 := S.lsymm p4 p3
    omega
  · have h1 := G.d04; have h2 := G.d14; have h3 := S.dsymm p4 p0; have h4 := S.dsymm p4 q
    exact S.no2 (s := p0) (t := p4) (PA_symm L.q0) L.e01 g.sb (by omega) (by omega)

lemma b_q : T l D q p3 p4 := by
  have na := a_q S L G; have nb := b_aux S L G
  have tr1 := S.tri p3 p0 q (PA_symm L.q0)
  have tr2 := S.tri p4 p0 q (PA_symm L.q0)
  have tr3 := S.tri q p3 p4 L.e34
  have h1 := G.d04; have h2 := G.d03; have h3 := S.dsymm p4 p0; have h4 := S.dsymm p3 p0
  have h5 := S.dsymm p4 q; have h6 := S.dsymm p3 q
  unfold T at na nb ⊢
  omega

lemma c_odd : (l p3 p2 + l p2 p1 + l p1 p0 + l p0 q + l q p3) % 2 = 1 := by
  refine S.odd_of (PA_symm L.e23) (PA_symm L.e12) (PA_symm L.e01) (PA_symm L.q0) L.q3 (Or.inl ?_) (Or.inl ?_)
  · rw [S.dsymm p3 p1, G.d13, S.edge (PA_symm L.e23), S.lsymm p3 p2, S.lsymm p2 p1]; omega
  · rw [S.dsymm p3 p0, S.dsymm p3 p1, G.d03, G.d13, S.lsymm p1 p0]; omega

lemma c_hex : (l v p0 + l p0 p1 + l p1 p2 + l p2 p3 + l p3 p4 + l p4 v) % 2 = 1 := by
  have nv := a_v S L G
  have tr4 := S.tri p4 p0 v (PA_symm L.v0)
  have h1 := G.d04; have h3 := S.dsymm p4 p0; have h4 := S.edge (PA_symm L.v4); have h5 := S.lsymm p0 v
  unfold T at nv; omega

lemma c_even : (l v p0 + l p0 q + l q p3 + l p3 p4 + l p4 v) % 2 = 0 := by
  have h1 := c_odd S L G; have h2 := c_hex S L G
  have s01 := S.lsymm p0 p1; have s12 := S.lsymm p1 p2; have s23 := S.lsymm p2 p3
  omega

lemma ex_q : Ex1 (T l D q p3 p4) (T l D q p4 v) (T l D q v p0) := by
  refine S.even L.q3 L.e34 (PA_symm L.v4) L.v0 (PA_symm L.q0) ?_
  have := c_even S L G; omega

lemma d_v4 : T l D v p4 p3 := by
  by_contra hd
  have g := gir L.q0 L.e01 L.e12 L.e23 (PA_symm L.q3)
  have k := gir L.v0 (PA_symm L.q0) L.q3 L.e34 (PA_symm L.v4)
  have nq0 := ((ex_q S L G).a (b_q S L G)).2
  have hev := c_even S L G
  have r3 := S.even L.v0 (PA_symm L.q0) L.q3 L.e34 (PA_symm L.v4) (by omega)
  have x1 : ¬ T l D v p0 q := fun h => nq0 (S.T_comm.1 ((S.good_symm L.v0 (PA_symm L.q0) k.sb).1 h))
  have x3 : T l D v q p3 := r3.nb x1 (fun h => hd (S.T_comm.1 h))
  have r4 := S.even L.e34 (PA_symm L.v4) L.v0 (PA_symm L.q0) L.q3 (by omega)
  have x4 : ¬ T l D p3 p4 v := fun h => hd ((S.good_symm L.e34 (PA_symm L.v4) k.sc.symm).1 h)
  have x5 : T l D p3 v p0 := r4.nb x4 (a_q S L G)
  have m1 : v ≠ p1 := (gir L.v0 L.e01 (PA_symm L.r1) L.r4 (PA_symm L.v4)).sb
  have d1 := G.d03; have d2 := G.d13; have d3 := S.dsymm p3 p0; have dv3 := S.dsymm v p3; have sv := S.lsymm p0 v
  rcases x5 with x5 | x5
  · exact S.no2 (s := p0) (t := p3) (PA_symm L.v0) L.e01 m1 (by omega) (by omega)
  · have lt := lt0 S L G
    have ev0 := S.edge L.v0; have e0q := S.edge (PA_symm L.q0); have e23 := S.edge L.e23
    rcases x3 with x3 | x3
    · have u1 := S.tr v p0 p2; have u2 := S.tr v p2 p3; have d2v := S.dsymm p2 v; have d4 := G.d02
      have s32 := S.lsymm p3 p2; have sq3 := S.lsymm p3 q; have dqv := S.dsymm q v
      exact S.no2 (s := p3) (t := v) (PA_symm L.q3) (PA_symm L.e23) g.sc (by omega) (by omega)
    · have u1 := S.tr v p0 q; have sq3 := S.lsymm p3 q
      omega

end

end GeodeticPetersen
