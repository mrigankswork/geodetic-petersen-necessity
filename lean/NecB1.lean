import NecB1a

/-! Step B1: no geodesic between nodes has four (or more) segments. -/

namespace GeodeticPetersen

variable {l D : Fin 10 → Fin 10 → ℕ} {v p0 p1 p2 p3 p4 q r t c : Fin 10}

/-- A hop away from `s` towards `t` seen from `t`. -/
lemma Sys.hopT (S : Sys l D) {s t w : Fin 10} (hd : D s t = l s w + D w t) : T l D t w s := by
  left; rw [S.dsymm t s, S.dsymm t w, S.lsymm w s]; omega

section
variable (S : Sys l D) (L : Lab v p0 p1 p2 p3 p4 q r t c) (G : Geo l D p0 p1 p2 p3 p4)
include S L G

lemma even4 : (l v p4 + l p4 r + l r p1 + l p1 p0 + l p0 v) % 2 = 0 := c_even S L.rev (G.rev S)
lemma d_v0 : T l D v p0 p1 := d_v4 S L.rev (G.rev S)

/-- Exactly one of `p1 p2`, `p2 p3` lies in `T v`. -/
lemma e_one : T l D v p1 p2 ∨ T l D v p2 p3 := by
  have h := c_hex S L G
  have k := gir L.v0 (PA_symm L.q0) L.q3 L.e34 (PA_symm L.v4)
  have m := gir L.v0 L.e01 (PA_symm L.r1) L.r4 (PA_symm L.v4)
  have d1 := (S.good L.v0 L.e01 m.sb).1 (d_v0 S L G)
  have d2 := (S.good L.v4 (PA_symm L.e34) k.sc).1 (d_v4 S L G)
  have t1 := S.tri v p1 p2 L.e12
  have t2 := S.tri v p2 p3 L.e23
  have s1 := S.lsymm p3 p4; have s2 := S.lsymm p4 v
  unfold T; omega

variable (h12 : T l D v p1 p2)
include h12

/-- (f): the only way from `v` to `r` is through `c`. -/
lemma f_vcr : T l D v c r := by
  have hev := even4 S L G
  have s1 := S.lsymm p4 r; have s2 := S.lsymm r p1; have s3 := S.lsymm p1 p0; have s4 := S.lsymm p0 v; have s5 := S.lsymm v p4
  have rf := (S.even L.v0 L.e01 (PA_symm L.r1) L.r4 (PA_symm L.v4) (by omega)).a (d_v0 S L G)
  have m := gir L.v0 L.e01 (PA_symm L.r1) L.r4 (PA_symm L.v4)
  have j := gir L.cq L.q0 L.e01 (PA_symm L.r1) (PA_symm L.cr)
  have i := gir L.cq L.q3 L.e34 (PA_symm L.r4) (PA_symm L.cr)
  obtain ⟨w, hw, hd⟩ := S.hop r v m.sc.symm
  have hTw := S.hopT hd
  rcases nbr3 r p1 L.r1 p4 L.r4 m.bd c (PA_symm L.cr) j.sc.symm i.sc.symm w hw with rfl | rfl | rfl
  · exact absurd hTw rf.1
  · exact absurd (S.T_comm.1 hTw) rf.2
  · exact hTw

lemma odd5 : (l v p0 + l p0 p1 + l p1 p2 + l p2 t + l t v) % 2 = 1 :=
  S.odd_of L.v0 L.e01 L.e12 (PA_symm L.t2) L.tv (d_v0 S L G) h12

lemma even5 : (l t v + l v p4 + l p4 p3 + l p3 p2 + l p2 t) % 2 = 0 := by
  have h1 := odd5 S L G h12; have h2 := c_hex S L G
  have s1 := S.lsymm p4 p3; have s2 := S.lsymm p3 p2; have s3 := S.lsymm p4 v
  omega

lemma n_tv4 : ¬ T l D t v p4 := fun h => by
  have he := even5 S L G h12
  have n := gir L.tv L.v4 (PA_symm L.e34) (PA_symm L.e23) (PA_symm L.t2)
  have g := S.even (PA_symm L.e34) (PA_symm L.e23) (PA_symm L.t2) L.tv L.v4 (by omega)
  have h432 : T l D p4 p3 p2 := by
    rw [S.good (PA_symm L.e34) (PA_symm L.e23) n.bd, S.dsymm p4 p2, G.d24, S.lsymm p4 p3, S.lsymm p3 p2]; omega
  exact (g.a h432).2 (S.T_comm.1 ((S.good_symm L.tv L.v4 n.sb).1 h))

lemma n_t32 : ¬ T l D t p3 p2 := fun h => by
  have he := even5 S L G h12
  have n := gir L.tv L.v4 (PA_symm L.e34) (PA_symm L.e23) (PA_symm L.t2)
  have g := S.even L.e34 (PA_symm L.v4) (PA_symm L.tv) L.t2 L.e23 (by
    have s1 := S.lsymm p3 p4; have s2 := S.lsymm p4 v; have s3 := S.lsymm v t; have s4 := S.lsymm t p2
    have s5 := S.lsymm p2 p3; omega)
  have h34v : T l D p3 p4 v := (S.good_symm L.v4 (PA_symm L.e34) n.ac).1 (d_v4 S L G)
  exact (g.a h34v).2 (S.T_comm.1 ((S.good_symm L.t2 L.e23 n.sc).1 (S.T_comm.1 h)))

lemma t_43 : T l D t p4 p3 := by
  have he := even5 S L G h12
  exact (S.even L.tv L.v4 (PA_symm L.e34) (PA_symm L.e23) (PA_symm L.t2) he).nb (n_tv4 S L G h12) (n_t32 S L G h12)

/-- Case I: the geodesic from `t` to `p4` passes `p3` last. -/
lemma caseI (ht : D t p4 = D t p3 + l p3 p4) : False := by
  have n := gir L.tv L.v4 (PA_symm L.e34) (PA_symm L.e23) (PA_symm L.t2)
  have g := gir L.q0 L.e01 L.e12 L.e23 (PA_symm L.q3)
  have k := gir L.v0 (PA_symm L.q0) L.q3 L.e34 (PA_symm L.v4)
  have j := gir L.cq L.q0 L.e01 (PA_symm L.r1) (PA_symm L.cr)
  have i := gir L.cq L.q3 L.e34 (PA_symm L.r4) (PA_symm L.cr)
  have hf := f_vcr S L G h12
  obtain ⟨w, hw, hd⟩ := S.hop p3 t n.sc.symm
  have hTw := S.hopT hd
  have hwq : w = q := by
    rcases nbr3 p3 p2 (PA_symm L.e23) p4 L.e34 n.bd.symm q (PA_symm L.q3) g.sc.symm k.bd.symm w hw with rfl | rfl | rfl
    · exact absurd (S.T_comm.1 hTw) (n_t32 S L G h12)
    · exfalso; have := S.dsymm p3 t; have := S.dsymm w t; have := S.lpos _ _ L.e34; omega
    · rfl
  subst hwq
  have hqt : w ≠ t := fun h => notri w p3 L.q3 p2 (PA_symm L.e23) (by rw [h]; exact PA_symm L.t2)
  obtain ⟨z, hz, hd2⟩ := S.hop w t hqt
  have hzc : z = c := by
    rcases nbr3 w p0 L.q0 p3 L.q3 g.ad c (PA_symm L.cq) j.sb.symm i.sb.symm z hz with rfl | rfl | rfl
    · exfalso
      refine S.bad_of (PA_symm L.e23) ?_ (PA_symm L.q3) L.q0 g.sc.symm g.ad.symm ?_
      · rw [S.dsymm p3 z, S.dsymm p2 z, G.d03, G.d02, S.lsymm p3 p2]; omega
      · rw [S.good (PA_symm L.q3) L.q0 g.ad.symm]
        have u1 := S.tr p3 z t; have u2 := S.tr p3 w z; have e1 := S.edge (PA_symm L.q3); have e2 := S.edge hz
        omega
    · exfalso; have := S.lpos _ _ hz; have := S.lsymm w z; omega
    · rfl
  subst hzc
  have ec := S.edge L.ct
  have G2 : Geo l D t z w p3 p4 := S.geo (PA_symm L.ct) L.cq L.q3 L.e34 (by
    have s1 := S.lsymm t z; have s2 := S.lsymm z w; have s3 := S.lsymm w p3; have s4 := S.dsymm t p3; omega)
  have hev := even4 S L.caseI G2
  have hvt := d_v0 S L.caseI G2
  have hfin := S.even (PA_symm L.tv) (PA_symm L.ct) L.cr L.r4 (PA_symm L.v4) (by
    have s1 := S.lsymm p4 r; have s2 := S.lsymm r z; have s3 := S.lsymm z t; have s4 := S.lsymm t v
    have s5 := S.lsymm v p4; omega)
  exact (hfin.a hvt).1 hf

/-- Case II: the geodesic from `t` to `p3` passes `p4` last. -/
lemma caseII (ht : D t p3 = D t p4 + l p4 p3) : False := by
  have n := gir L.tv L.v4 (PA_symm L.e34) (PA_symm L.e23) (PA_symm L.t2)
  have g' := gir L.r4 (PA_symm L.e34) (PA_symm L.e23) (PA_symm L.e12) (PA_symm L.r1)
  have k := gir L.v0 (PA_symm L.q0) L.q3 L.e34 (PA_symm L.v4)
  have m := gir L.v0 L.e01 (PA_symm L.r1) L.r4 (PA_symm L.v4)
  have o := gir L.tv L.v0 L.e01 L.e12 (PA_symm L.t2)
  have j := gir L.cq L.q0 L.e01 (PA_symm L.r1) (PA_symm L.cr)
  have i := gir L.cq L.q3 L.e34 (PA_symm L.r4) (PA_symm L.cr)
  obtain ⟨w, hw, hd⟩ := S.hop p4 t n.sb.symm
  have hTw := S.hopT hd
  have hwr : w = r := by
    rcases nbr3 p4 v (PA_symm L.v4) p3 (PA_symm L.e34) k.sc r (PA_symm L.r4) m.sc g'.sb.symm w hw with rfl | rfl | rfl
    · exact absurd hTw (n_tv4 S L G h12)
    · exfalso; have := S.dsymm p4 t; have := S.dsymm w t; have := S.lpos _ _ L.e34; have := S.lsymm p4 w; omega
    · rfl
  subst hwr
  have hrt : w ≠ t := fun h => notri w p4 L.r4 v (PA_symm L.v4) (by rw [h]; exact PA_symm L.tv)
  obtain ⟨z, hz, hd2⟩ := S.hop w t hrt
  have hzc : z = c := by
    rcases nbr3 w p1 L.r1 p4 L.r4 m.bd c (PA_symm L.cr) j.sc.symm i.sc.symm z hz with rfl | rfl | rfl
    · exfalso
      refine S.bad_of (PA_symm L.e34) ?_ (PA_symm L.r4) L.r1 g'.sb.symm g'.ad ?_
      · rw [S.dsymm p4 z, S.dsymm p3 z, G.d14, G.d13, S.lsymm p4 p3]; omega
      · rw [S.good (PA_symm L.r4) L.r1 g'.ad]
        have u1 := S.tr p4 z t; have u2 := S.tr p4 w z; have e1 := S.edge (PA_symm L.r4); have e2 := S.edge hz
        omega
    · exfalso; have := S.lpos _ _ hz; have := S.lsymm w z; omega
    · rfl
  subst hzc
  have ec := S.edge L.ct
  have G2 : Geo l D t z w p4 p3 := S.geo (PA_symm L.ct) L.cr L.r4 (PA_symm L.e34) (by
    have s1 := S.lsymm t z; have s2 := S.lsymm z w; have s3 := S.lsymm w p4; have s4 := S.dsymm t p4; omega)
  have hqct : T l D q z t := b_q S L.caseII.rev (G2.rev S)
  have o1 := c_odd S L.caseII G2
  have o2 := c_odd S L.caseII.rev (G2.rev S)
  have e3 := c_even S L G
  have hfin := S.even (PA_symm L.cq) L.ct L.tv L.v0 (PA_symm L.q0) (by
    have s1 := S.lsymm p4 w; have s2 := S.lsymm w z; have s3 := S.lsymm z t; have s4 := S.lsymm t v
    have s5 := S.lsymm v p4; have s6 := S.lsymm p4 p3; have s7 := S.lsymm z q; have s8 := S.lsymm q p3
    have s9 := S.lsymm v p0; have s10 := S.lsymm p0 q; omega)
  have hno := hfin.a hqct
  have hq4 := ((ex_q S L G).a (b_q S L G)).1
  obtain ⟨y, hy, hyd⟩ := S.hop v q k.sb
  have hTy := S.hopT hyd
  rcases nbr3 v p0 L.v0 p4 L.v4 k.ad t (PA_symm L.tv) o.sb.symm n.sb.symm y hy with rfl | rfl | rfl
  · exact hno.2 (S.T_comm.1 hTy)
  · exact hq4 hTy
  · exact hno.1 hTy

lemma no4_half : False := by
  rcases t_43 S L G h12 with ht | ht
  · exact caseII S L G h12 ht
  · exact caseI S L G h12 (by rw [ht, S.lsymm p4 p3])

end

/-- B1: no geodesic with four segments. -/
lemma Sys.no4 (S : Sys l D) (h01 : PA p0 p1) (h12 : PA p1 p2) (h23 : PA p2 p3) (h34 : PA p3 p4)
    (H : D p0 p4 = l p0 p1 + l p1 p2 + l p2 p3 + l p3 p4) : False := by
  have G := S.geo h01 h12 h23 h34 H
  have q1 := S.lpos _ _ h01; have q2 := S.lpos _ _ h12; have q3 := S.lpos _ _ h23; have q4 := S.lpos _ _ h34
  have n02 : p0 ≠ p2 := fun h => by have := G.d02; rw [h, S.d0] at this; rw [h] at q1; omega
  have n13 : p1 ≠ p3 := fun h => by have := G.d13; rw [h, S.d0] at this; rw [h] at q2; omega
  have n24 : p2 ≠ p4 := fun h => by have := G.d24; rw [h, S.d0] at this; rw [h] at q3; omega
  have na : ¬ PA p0 p4 := fun h => by
    have e := S.edge h
    refine S.no2 (s := p0) (t := p4) h h01 ?_ (by rw [S.d0]; omega) (by rw [G.d14]; omega)
    intro h'; have := G.d14; rw [h', S.d0] at this; omega
  obtain ⟨v, v0, v4, q, hq0, hq3, r, r1, r4, t, tv, t2, c, cq, cr, ct⟩ :=
    exists_lab p0 p1 h01 p2 h12 n02 p3 h23 n13 p4 h34 n24 na
  have L : Lab v p0 p1 p2 p3 p4 q r t c := ⟨v0, h01, h12, h23, h34, v4, hq0, hq3, r1, r4, tv, t2, cq, cr, ct⟩
  rcases e_one S L G with h | h
  · exact no4_half S L G h
  · exact no4_half S L.rev (G.rev S) (S.T_comm.1 h)

end GeodeticPetersen
