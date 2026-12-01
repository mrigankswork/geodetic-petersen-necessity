import MMetric

/-! The facts about the nodes as a structure, and lemma (A): every segment is a geodesic. -/

namespace GeodeticMoore

variable {V E : Type*}

/-- `uv` lies on a geodesic from `s` to one of `u`, `v`. -/
def T (l D : V → V → ℕ) (s u v : V) : Prop := D s v = D s u + l u v ∨ D s u = D s v + l u v

/-- Facts (P), (*) and existence and uniqueness of next hops, for a graph `P` with lengths `l` and distances `D`. -/
structure Sys (P : SimpleGraph V) (l D : V → V → ℕ) : Prop where
  lsymm : ∀ u v, l u v = l v u
  lpos : ∀ u v, P.Adj u v → 1 ≤ l u v
  dsymm : ∀ u v, D u v = D v u
  d0 : ∀ u, D u u = 0
  dpos : ∀ u v, D u v = 0 → u = v
  tr : ∀ u v w, D u w ≤ D u v + D v w
  tri : ∀ s u v, P.Adj u v → D s v = D s u + l u v ∨ D s u = D s v + l u v ∨
    ((l u v + D s u + D s v) % 2 = 1 ∧ D s v < D s u + l u v ∧ D s u < D s v + l u v)
  hop : ∀ s t, s ≠ t → ∃ w, P.Adj s w ∧ D s t = l s w + D w t
  uniq : ∀ s t w w', P.Adj s w → P.Adj s w' → D s t = l s w + D w t → D s t = l s w' + D w' t → w = w'
  star : ∀ u v w z, P.Adj u v → P.Adj w z → ¬ ((u = w ∧ v = z) ∨ (u = z ∧ v = w)) → ¬ T l D w u v → ¬ T l D z u v →
    ¬ T l D u w z → D u w + D v z = D u z + D v w

theorem sys {ends : E → V × V} [hS : Simple ends] {x : E → ℕ} {P : SimpleGraph V} (hP : ∀ u v, P.Adj u v ↔ PA ends u v)
    (hG : Geodetic (Sub ends x)) : Sys P (seg ends x) (D ends x) where
  lsymm := seg_comm
  lpos := fun u v h => by
    obtain ⟨e, h⟩ := (hP u v).1 h
    rw [seg_eq h]; omega
  dsymm := fun u v => SimpleGraph.dist_comm
  d0 := fun u => SimpleGraph.dist_self
  dpos := fun u v h => by
    by_contra hne
    obtain ⟨w, hw, hd⟩ := D_hop hG hne
    obtain ⟨e, he⟩ := hw
    rw [seg_eq he] at hd; omega
  tr := fun u v w => by
    obtain ⟨p, hp, -⟩ := hG (.inl u) (.inl v)
    obtain ⟨q, hq, -⟩ := hG (.inl v) (.inl w)
    have := SimpleGraph.dist_le (p.append q)
    simpa [D, hp, hq] using this
  tri := fun s u v h => by
    obtain ⟨e, h⟩ := (hP u v).1 h
    have := tri_out hG e (.inl s) (out_inl e s) h
    simp only [SimpleGraph.dist_comm (v := (Sum.inl s : SV V x))] at this
    rw [seg_eq h]; exact this
  hop := fun s t h => by
    obtain ⟨w, hw, hd⟩ := D_hop hG h
    exact ⟨w, (hP _ _).2 hw, hd⟩
  uniq := fun s t w w' h h' => D_uniq hG ((hP _ _).1 h) ((hP _ _).1 h')
  star := fun u v w z he hf hne hw hz hu => by
    obtain ⟨e, he⟩ := (hP _ _).1 he
    obtain ⟨f, hf⟩ := (hP _ _).1 hf
    have hef : e ≠ f := by
      rintro rfl
      apply hne
      rcases he with he | he <;> rcases hf with hf | hf <;> rw [he] at hf <;> simp only [Prod.mk.injEq] at hf
      · exact Or.inl hf
      · exact Or.inr hf
      · exact Or.inr ⟨hf.2, hf.1⟩
      · exact Or.inl ⟨hf.2, hf.1⟩
    unfold T at hw hz hu
    rw [seg_eq he] at hw hz
    rw [seg_eq hf] at hu
    rcases he with he | he
    · exact star_e hG hef he hf hw hz hu
    · have hu' : ¬ (D ends x v z = D ends x v w + (x f + 1) ∨ D ends x v w = D ends x v z + (x f + 1)) := by
        have c1 := tri_out hG e (.inl w) (out_inl e w) (Or.inr he)
        have c2 := tri_out hG e (.inl z) (out_inl e z) (Or.inr he)
        have c3 := tri_out hG f (.inl u) (out_inl f u) hf
        simp only [SimpleGraph.dist_comm (u := (Sum.inl u : SV V x)), SimpleGraph.dist_comm (u := (Sum.inl v : SV V x)),
          D] at *
        omega
      have := star_e hG hef he hf (fun h => hw h.symm) (fun h => hz h.symm) hu'
      omega

variable {P : SimpleGraph V} {l D : V → V → ℕ}

/-- Points on the geodesic from `u` to `v` are determined by their distance from `u`. -/
lemma Sys.on_path (S : Sys P l D) (v : V) : ∀ n u c c', D u c = n → D u c' = n → D u c + D c v = D u v →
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
lemma Sys.edge (S : Sys P l D) (h3 : ∀ u v p : V, ∃ y, P.Adj u y ∧ y ≠ v ∧ y ≠ p)
    (h4 : ∀ u v y : V, P.Adj u v → P.Adj u y → y ≠ v → ∃ a b, P.Adj y a ∧ P.Adj a b ∧ P.Adj b v ∧ a ≠ u ∧ b ≠ u)
    {u v : V} (h : P.Adj u v) : D u v = l u v := by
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
  have hTT : ∀ w z, P.Adj w z → (T l D u w z ↔ T l D v w z) := by
    intro w z hwz
    have a := S.tri u w z hwz; have b := S.tri v w z hwz
    have c := hpar w; have d := hpar z
    rw [S.dsymm w u, S.dsymm w v] at c
    rw [S.dsymm z u, S.dsymm z v] at d
    unfold T
    constructor <;> intro hh <;> omega
  have hstar : ∀ w z, P.Adj w z → ¬ ((u = w ∧ v = z) ∨ (u = z ∧ v = w)) → ¬ T l D u w z →
      D u w + D v z = D u z + D v w := fun w z hwz hne hn => S.star u v w z h hwz hne (hT w) (hT z) hn
  -- edges seen in opposite directions lie on the geodesic from `u` to `v`
  have hopp : ∀ n w z, D u w = n → P.Adj w z → D u z = D u w + l w z → D v w = D v z + l w z → D u w + D w v = D u v := by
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
      have hTv : T l D v w' w := (hTT w' w (SimpleGraph.Adj.symm hw')).1 (Or.inl (by omega))
      rcases hTv with hTv | hTv
      · have := S.uniq w v w' z hw' hwz (by omega) (by omega)
        subst this; have := S.lpos _ _ hwz; omega
      · have := ih (D u w') (by omega) w' w rfl (SimpleGraph.Adj.symm hw') (by omega) (by omega)
        omega
  -- `h` is constant from `u` along everything that avoids the geodesic
  have hne : u ≠ v := SimpleGraph.Adj.ne h
  have hD0 : D u v ≠ 0 := fun hh => hne (S.dpos _ _ hh)
  obtain ⟨p1, hp1, ep⟩ := S.hop u v hne
  obtain ⟨y, hy, hyv, hyp⟩ := h3 u v p1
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
    · have := hstar u y hy (by rintro (⟨-, hh⟩ | ⟨hh, -⟩); exacts [hyv hh.symm, SimpleGraph.Adj.ne hy hh]) hTu
      rw [S.d0] at this; omega
  have hprop : ∀ c c', c ≠ u → P.Adj c c' → D v c = D v u + D u c → D v c' = D v u + D u c' := by
    intro c c' hcu hcc hc
    have hc0 : D u c ≠ 0 := fun hh => hcu (S.dpos _ _ hh).symm
    have hcv : c ≠ v := fun hh => by rw [hh, S.d0] at hc; omega
    have hnot : D u c + D c v ≠ D u v := fun hh => by have := S.dsymm c v; omega
    by_cases hTu : T l D u c c'
    · have hTv := (hTT c c' hcc).1 hTu
      rcases hTu with hTu | hTu <;> rcases hTv with hTv | hTv
      · omega
      · exact absurd (hopp _ c c' rfl hcc hTu hTv) hnot
      · have := hopp _ c' c rfl (SimpleGraph.Adj.symm hcc) (by rw [S.lsymm c' c]; exact hTu) (by rw [S.lsymm c' c]; exact hTv)
        have := S.dsymm c v; have := S.dsymm c' v
        omega
      · omega
    · have := hstar c c' hcc (by rintro (⟨hh, -⟩ | ⟨-, hh⟩); exacts [hcu hh.symm, hcv hh.symm]) hTu
      omega
  obtain ⟨a, b, ha, hb, hbv, hau, hbu⟩ := h4 u v y h hy hyv
  have hyu : y ≠ u := (SimpleGraph.Adj.ne hy).symm
  have := hprop b v hbu hbv (hprop a b hau hb (hprop y a hyu ha hyh))
  rw [S.d0] at this
  omega

end GeodeticMoore
