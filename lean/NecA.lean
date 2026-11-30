import NecSys

/-! Lemma (A): every segment is a geodesic. -/

namespace GeodeticPetersen

variable {l D : Fin 10 → Fin 10 → ℕ}

lemma exists_third : ∀ u v p : Fin 10, ∃ y, PA u y ∧ y ≠ v ∧ y ≠ p := by decide +kernel

lemma path_avoid : ∀ u v y : Fin 10, PA u v → PA u y → y ≠ v →
    ∃ a b, PA y a ∧ PA a b ∧ PA b v ∧ a ≠ u ∧ b ≠ u := by decide +kernel

/-- Points on the geodesic from `u` to `v` are determined by their distance from `u`. -/
lemma Sys.on_path (S : Sys l D) (v : Fin 10) : ∀ n u c c', D u c = n → D u c' = n → D u c + D c v = D u v →
    D u c' + D c' v = D u v → c = c' := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro u c c' h1 h2 h3 h4
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [← S.dpos _ _ h1, ← S.dpos _ _ h2]
    · have hc : u ≠ c := fun h => by rw [h, S.d0] at h1; omega
      have hc' : u ≠ c' := fun h => by rw [h, S.d0] at h2; omega
      obtain ⟨w, hw, e1⟩ := S.hop u c hc
      obtain ⟨w', hw', e2⟩ := S.hop u c' hc'
      have t1 := S.tr w c v
      have t2 := S.tr w' c' v
      have t3 := S.tr u w v
      have t4 := S.tr u w' v
      have t5 := S.tri u u w hw
      have t6 := S.tri u u w' hw'
      rw [S.d0] at t5 t6
      have p1 := S.lpos _ _ hw
      have hww : w = w' := S.uniq u v w w' hw hw' (by omega) (by omega)
      subst hww
      exact ih (n - l u w) (by omega) w c c' (by omega) (by omega) (by omega) (by omega)

/-- Lemma (A): every segment is a geodesic. -/
lemma Sys.edge (S : Sys l D) {u v : Fin 10} (h : PA u v) : D u v = l u v := by
  have t := S.tri u u v h
  have p := S.lpos u v h
  rw [S.d0] at t
  rcases t with t | t | ⟨-, t, -⟩
  · omega
  · omega
  exfalso
  have hlt : D u v < l u v := by omega
  -- `uv` lies on no geodesic
  have hT : ∀ s, ¬ T l D s u v := by
    intro s hs
    have a := S.tr s u v; have b := S.tr s v u; have c := S.dsymm u v
    unfold T at hs; omega
  have hpar : ∀ s, (l u v + D s u + D s v) % 2 = 1 := by
    intro s
    have := S.tri s u v h; have := hT s; unfold T at this; omega
  -- an edge is seen alike from `u` and from `v`
  have hTT : ∀ w z, PA w z → (T l D u w z ↔ T l D v w z) := by
    intro w z hwz
    have a := S.tri u w z hwz; have b := S.tri v w z hwz
    have c := hpar w; have d := hpar z
    rw [S.dsymm w u, S.dsymm w v] at c
    rw [S.dsymm z u, S.dsymm z v] at d
    unfold T
    constructor <;> intro hh <;> omega
  have hstar : ∀ w z, PA w z → ¬ ((u = w ∧ v = z) ∨ (u = z ∧ v = w)) → ¬ T l D u w z →
      D u w + D v z = D u z + D v w := fun w z hwz hne hn => S.star u v w z h hwz hne (hT w) (hT z) hn
  -- edges seen in opposite directions lie on the geodesic from `u` to `v`
  have hopp : ∀ n w z, D u w = n → PA w z → D u z = D u w + l w z → D v w = D v z + l w z → D u w + D w v = D u v := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro w z hn hwz e1 e2
      rcases eq_or_ne w u with rfl | hwu
      · rw [S.d0]; omega
      obtain ⟨w', hw', e3⟩ := S.hop w u hwu
      have p1 := S.lpos _ _ hw'
      have s1 := S.dsymm u w; have s2 := S.dsymm u w'; have s3 := S.dsymm v w; have s4 := S.dsymm v w'
      have s5 := S.dsymm v z; have s6 := S.lsymm w w'
      have hTv : T l D v w' w := (hTT w' w (PA_symm hw')).1 (Or.inl (by omega))
      rcases hTv with hTv | hTv
      · have := S.uniq w v w' z hw' hwz (by omega) (by omega)
        subst this; have := S.lpos _ _ hwz; omega
      · have := ih (D u w') (by omega) w' w rfl (PA_symm hw') (by omega) (by omega)
        omega
  -- `h` is constant from `u` along everything that avoids the geodesic
  have hne : u ≠ v := PA_ne h
  have hD0 : D u v ≠ 0 := fun hh => hne (S.dpos _ _ hh)
  obtain ⟨p1, hp1, ep⟩ := S.hop u v hne
  obtain ⟨y, hy, hyv, hyp⟩ := exists_third u v p1
  have duv := S.dsymm u v
  have hyh : D v y = D v u + D u y := by
    by_cases hTu : T l D u u y
    · have hTv := (hTT u y hy).1 hTu
      have := S.lpos _ _ hy
      rcases hTu with hTu | hTu <;> rw [S.d0] at hTu
      · rcases hTv with hTv | hTv
        · omega
        · exact absurd (S.uniq u v y p1 hy hp1 (by rw [S.dsymm y v]; omega) ep) hyp
      · omega
    · have := hstar u y hy (by rintro (⟨-, hh⟩ | ⟨hh, -⟩); exacts [hyv hh.symm, PA_ne hy hh]) hTu
      rw [S.d0] at this; omega
  have hprop : ∀ c c', c ≠ u → PA c c' → D v c = D v u + D u c → D v c' = D v u + D u c' := by
    intro c c' hcu hcc hc
    have hc0 : D u c ≠ 0 := fun hh => hcu (S.dpos _ _ hh).symm
    have hcv : c ≠ v := fun hh => by rw [hh, S.d0] at hc; omega
    have hnot : D u c + D c v ≠ D u v := fun hh => by have := S.dsymm c v; omega
    by_cases hTu : T l D u c c'
    · have hTv := (hTT c c' hcc).1 hTu
      rcases hTu with hTu | hTu <;> rcases hTv with hTv | hTv
      · omega
      · exact absurd (hopp _ c c' rfl hcc hTu hTv) hnot
      · have := hopp _ c' c rfl (PA_symm hcc) (by rw [S.lsymm c' c]; exact hTu) (by rw [S.lsymm c' c]; exact hTv)
        have := S.dsymm c v; have := S.dsymm c' v
        omega
      · omega
    · have := hstar c c' hcc (by rintro (⟨hh, -⟩ | ⟨-, hh⟩); exacts [hcu hh.symm, hcv hh.symm]) hTu
      omega
  obtain ⟨a, b, ha, hb, hbv, hau, hbu⟩ := path_avoid u v y h hy hyv
  have hyu : y ≠ u := (PA_ne hy).symm
  have := hprop b v hbu hbv (hprop a b hau hb (hprop y a hyu ha hyh))
  rw [S.d0] at this
  omega

end GeodeticPetersen
