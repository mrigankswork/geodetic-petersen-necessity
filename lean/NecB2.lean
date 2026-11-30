import NecB1

/-! Steps B2 (every 5-cycle is odd) and B3 (a bad turn forces an all-bad 5-cycle). -/

namespace GeodeticPetersen

variable {l D : Fin 10 → Fin 10 → ℕ}

lemma no4cyc : ∀ s a, PA s a → ∀ b, PA a b → s ≠ b → ∀ w, PA s w → PA w b → a = w := by decide +kernel

/-- The geodesic replacing a bad turn has exactly three segments. -/
lemma Sys.three (S : Sys l D) {s a b : Fin 10} (hsa : PA s a) (hab : PA a b) (hsb : s ≠ b) (hbad : ¬ T l D s a b) :
    ∃ p q, PA s p ∧ PA p q ∧ PA q b ∧ p ≠ a ∧ D s b = l s p + l p q + l q b := by
  have hna : ¬ PA s b := fun h => notri s a hsa b hab (PA_symm h)
  obtain ⟨p, hp, e1⟩ := S.hop s b hsb
  have hpb : p ≠ b := fun h => hna (h ▸ hp)
  have hpa : p ≠ a := fun h => by
    subst h
    exact hbad ((S.good hsa hab hsb).2 (by rw [e1, S.edge hab]))
  obtain ⟨q, hq, e2⟩ := S.hop p b hpb
  have hqb : q ≠ b := fun h => by
    subst h
    exact hpa (no4cyc s a hsa q hab hsb p hp hq).symm
  obtain ⟨r, hr, e3⟩ := S.hop q b hqb
  refine ⟨p, q, hp, hq, ?_⟩
  rcases eq_or_ne r b with rfl | hrb
  · exact ⟨hr, hpa, by rw [S.d0] at e3; omega⟩
  · exfalso
    obtain ⟨z, hz, e4⟩ := S.hop r b hrb
    have t1 := S.tr s z b; have t2 := S.tr s p z; have t3 := S.tr p q z; have t4 := S.tr q r z
    have k1 := S.edge hp; have k2 := S.edge hq; have k3 := S.edge hr; have k4 := S.edge hz
    exact S.no4 hp hq hr hz (by omega)

/-- A bad turn cannot be prolonged by one more segment. -/
lemma Sys.no_ext (S : Sys l D) {s a b b' : Fin 10} (hsa : PA s a) (hab : PA a b) (hsb : s ≠ b) (hbad : ¬ T l D s a b)
    (hbb : PA b b') (he : D s b' = D s b + l b b') : False := by
  obtain ⟨p, q, hp, hq, hqb, -, hd⟩ := S.three hsa hab hsb hbad
  exact S.no4 hp hq hqb hbb (by omega)

/-- In an even 5-cycle the middle far edge is not in `T s`. -/
lemma Sys.no_mid (S : Sys l D) {s a b c d : Fin 10} (h1 : PA s a) (h2 : PA a b) (h3 : PA b c) (h4 : PA c d) (h5 : PA d s)
    (hp : (l s a + l a b + l b c + l c d + l d s) % 2 = 0) :
    (T l D s a b ∨ T l D s d c) ∧ ¬ (T l D s a b ∧ T l D s d c) := by
  have E := S.even h1 h2 h3 h4 h5 hp
  have g := gir h1 h2 h3 h4 h5
  have hm : ¬ T l D s b c := by
    intro h
    have n1 := (E.b h).1
    have n2 : ¬ T l D s d c := fun h' => (E.b h).2 (S.T_comm.1 h')
    rcases h with h | h
    · exact S.no_ext h1 h2 g.sb n1 h3 h
    · exact S.no_ext (PA_symm h5) (PA_symm h4) g.sc n2 (PA_symm h3) (by rw [h, S.lsymm c b])
  constructor
  · by_cases ha : T l D s a b
    · exact Or.inl ha
    · exact Or.inr (S.T_comm.1 (E.nc ha hm))
  · rintro ⟨x, y⟩
    exact (E.a x).2 (S.T_comm.1 y)

/-- B2: every 5-cycle is odd. -/
lemma Sys.odd5 (S : Sys l D) {v0 v1 v2 v3 v4 : Fin 10} (h0 : PA v0 v1) (h1 : PA v1 v2) (h2 : PA v2 v3) (h3 : PA v3 v4)
    (h4 : PA v4 v0) : (l v0 v1 + l v1 v2 + l v2 v3 + l v3 v4 + l v4 v0) % 2 = 1 := by
  by_contra hne
  have g := gir h0 h1 h2 h3 h4
  have m0 := S.no_mid h0 h1 h2 h3 h4 (by omega)
  have m1 := S.no_mid h1 h2 h3 h4 h0 (by omega)
  have m2 := S.no_mid h2 h3 h4 h0 h1 (by omega)
  have m3 := S.no_mid h3 h4 h0 h1 h2 (by omega)
  have m4 := S.no_mid h4 h0 h1 h2 h3 (by omega)
  rw [S.good_symm h0 h1 g.sb] at m0
  rw [S.good_symm h1 h2 g.ac] at m1
  rw [S.good_symm h2 h3 g.bd] at m2
  rw [S.good_symm h3 h4 g.sc.symm] at m3
  rw [S.good_symm h4 h0 g.ad.symm] at m4
  tauto

/-- B3: the other 5-cycle through a bad turn is bad next to it. -/
lemma Sys.allbad1 (S : Sys l D) {u v w p q p' q' : Fin 10} (huv : PA u v) (hvw : PA v w) (huw : u ≠ w)
    (hbad : ¬ T l D u v w) (hup : PA u p) (hpq : PA p q) (hqw : PA q w) (hd : D u w = l u p + l p q + l q w)
    (hup' : PA u p') (hpq' : PA p' q') (hqw' : PA q' w) (hne : p' ≠ p) : ¬ T l D u p' q' := by
  intro h
  have g := gir huv hvw (PA_symm hqw') (PA_symm hpq') (PA_symm hup')
  have hodd := S.odd huv hvw (PA_symm hqw') (PA_symm hpq') (PA_symm hup')
    (S.odd5 huv hvw (PA_symm hqw') (PA_symm hpq') (PA_symm hup'))
  have hB := hodd.ca (S.T_comm.1 h) hbad
  have e1 := (S.good hup' hpq' g.sc).1 h
  have k1 := S.edge hup; have k2 := S.edge hpq; have k3 := S.edge hqw; have k4 := S.edge hqw'; have k5 := S.edge hpq'
  have s1 := S.lsymm w q'
  have k6 := S.edge (PA_symm hqw')
  rcases hB with hB | hB
  · have t1 := S.tr p q q'; have t2 := S.tr q w q'; have t3 := S.tr u p q'
    exact S.no2 hup' hup hne (t := q') (by omega) (by omega)
  · have t1 := S.tr p' q' w; have t2 := S.tr u p' w; have t3 := S.tr p q w; have t4 := S.tr u p w
    have k7 := S.edge hup'
    exact S.no2 hup' hup hne (t := w) (by omega) (by omega)

lemma Sys.allbad2 (S : Sys l D) {u v w p' q' : Fin 10} (huv : PA u v) (hvw : PA v w) (huw : u ≠ w)
    (hbad : ¬ T l D u v w) (hup' : PA u p') (hpq' : PA p' q') (hqw' : PA q' w) (hb1 : ¬ T l D u p' q') :
    ¬ T l D q' w v := by
  intro h
  have g := gir (PA_symm hpq') (PA_symm hup') huv hvw (PA_symm hqw')
  have hodd := S.odd (PA_symm hpq') (PA_symm hup') huv hvw (PA_symm hqw')
    (S.odd5 (PA_symm hpq') (PA_symm hup') huv hvw (PA_symm hqw'))
  have hA : ¬ T l D q' p' u := fun h' => hb1 ((S.good_symm (PA_symm hpq') (PA_symm hup') g.sb).1 h')
  have hB := hodd.ca (S.T_comm.1 h) hA
  have e1 := (S.good hqw' (PA_symm hvw) g.sc).1 h
  have k1 := S.edge hvw; have k2 := S.edge huv; have s1 := S.lsymm w v; have s2 := S.lsymm q' w
  have d1 := S.dsymm v q'; have d2 := S.dsymm u q'; have d3 := S.dsymm w q'; have k3 := S.edge hqw'
  have s3 := S.lsymm u v
  rcases hB with hB | hB
  · exact S.no2 (s := v) (t := q') (PA_symm huv) hvw huw (by omega) (by omega)
  · have t1 := S.tr q' w u; have d4 := S.dsymm w u
    have t2 := S.tr u v w
    exact hbad ((S.good huv hvw huw).2 (by omega))

/-- Data of a bad turn: its geodesic and, for any other 5-cycle through it, four more bad turns. -/
lemma Sys.allbad (S : Sys l D) {u v w p q p' q' : Fin 10} (huv : PA u v) (hvw : PA v w) (huw : u ≠ w)
    (hbad : ¬ T l D u v w) (hup : PA u p) (hpq : PA p q) (hqw : PA q w) (hd : D u w = l u p + l p q + l q w)
    (hup' : PA u p') (hpq' : PA p' q') (hqw' : PA q' w) (hne : p' ≠ p) :
    ¬ T l D u p' q' ∧ ¬ T l D w q' p' ∧ ¬ T l D q' w v ∧ ¬ T l D p' u v := by
  have hbad' : ¬ T l D w v u := fun h => hbad ((S.good_symm huv hvw huw).2 h)
  have hneq : q' ≠ q := fun h => by
    subst h
    have huq : u ≠ q' := fun h' => notri u v huv w hvw (by rw [h']; exact PA_symm hqw')
    exact hne (no4cyc u p' hup' q' hpq' huq p hup hpq)
  have b1 := S.allbad1 huv hvw huw hbad hup hpq hqw hd hup' hpq' hqw' hne
  have b2 := S.allbad1 (PA_symm hvw) (PA_symm huv) huw.symm hbad' (PA_symm hqw) (PA_symm hpq) (PA_symm hup)
    (by rw [S.dsymm w u, hd, S.lsymm w q, S.lsymm q p, S.lsymm p u]; omega) (PA_symm hqw') (PA_symm hpq') (PA_symm hup') hneq
  exact ⟨b1, b2, S.allbad2 huv hvw huw hbad hup' hpq' hqw' b1,
    S.allbad2 (PA_symm hvw) (PA_symm huv) huw.symm hbad' (PA_symm hqw') (PA_symm hpq') (PA_symm hup') b2⟩

end GeodeticPetersen
