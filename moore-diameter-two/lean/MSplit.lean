import MSys

/-! One segment `uv` and the rest of the graph: steps (1), (2), (3), (5), (6) of the proof. Step (4) is the hypothesis `Const`. -/

namespace GeodeticMoore

variable {V : Type*} {P : SimpleGraph V} {l D : V → V → ℕ}

/-- The geodesic from `v` to `s` starts with the segment `vu`. Equivalently, for adjacent `u`, `v`: `u` is the parent of `v` in the tree
of geodesics from `s`. -/
def Near (l D : V → V → ℕ) (u v s : V) : Prop := D s v = D s u + l u v

/-- The segment `uv` is on no geodesic starting at `s`. -/
def Mid (l D : V → V → ℕ) (u v s : V) : Prop := ¬ Near l D u v s ∧ ¬ Near l D v u s

/-- The facts of `Sys`, and (A): segments are geodesics. -/
structure Sys2 (P : SimpleGraph V) (l D : V → V → ℕ) : Prop extends Sys P l D where
  edge : ∀ u v, P.Adj u v → D u v = l u v

lemma Mid.symm {u v s : V} (h : Mid l D u v s) : Mid l D v u s := ⟨h.2, h.1⟩

variable (S : Sys2 P l D)
include S

lemma Sys2.mid {u v s : V} (h : P.Adj u v) (hm : Mid l D u v s) :
    (l u v + D s u + D s v) % 2 = 1 ∧ D s v < D s u + l u v ∧ D s u < D s v + l u v := by
  have t := S.tri s u v h
  have e := S.lsymm u v
  unfold Mid Near at hm
  rcases t with t | t | t
  · exact absurd t hm.1
  · exact absurd (by omega) hm.2
  · exact t

lemma Sys2.not_both {u v s : V} (h : P.Adj u v) (h1 : Near l D u v s) (h2 : Near l D v u s) : False := by
  have := S.lpos u v h; have := S.lsymm u v
  unfold Near at h1 h2; omega

lemma Sys2.parent {s w : V} (h : w ≠ s) : ∃ p, P.Adj p w ∧ Near l D p w s := by
  obtain ⟨p, h1, h2⟩ := S.hop w s h
  refine ⟨p, h1.symm, ?_⟩
  have a := S.dsymm w s; have b := S.dsymm p s; have c := S.lsymm w p
  unfold Near; omega

lemma Sys2.parent_unique {s w p p' : V} (h : P.Adj p w) (h' : P.Adj p' w) (n : Near l D p w s) (n' : Near l D p' w s) : p = p' := by
  have a := S.dsymm w s; have b := S.dsymm p s; have c := S.lsymm w p; have b' := S.dsymm p' s; have c' := S.lsymm w p'
  unfold Near at n n'
  exact S.uniq w s p p' h.symm h'.symm (by omega) (by omega)

lemma Sys2.adj_near {s w : V} (h : P.Adj s w) : Near l D s w s := by
  have := S.edge s w h; have := S.d0 s
  unfold Near; omega

/-- Inside `U`, the parent seen from `u` is the parent seen from `v`, and it is in `U`. -/
lemma Sys2.inherit {u v w p : V} (h : P.Adj u v) (hw : Near l D u v w) (h' : P.Adj p w) (hp : Near l D p w u) :
    Near l D p w v ∧ Near l D u v p := by
  have a := S.tr v p w; have b := S.tr p u v
  have c := S.edge u v h; have d := S.edge p w h'
  have e := S.dsymm w v; have f := S.dsymm w u; have g := S.dsymm p v; have i := S.dsymm p u
  unfold Near at *
  constructor <;> omega

/-- Converse of `inherit`: for `w` in `U`, `w ≠ u`, the parent seen from `v` is the parent seen from `u`. -/
lemma Sys2.inherit' {u v w p : V} (h : P.Adj u v) (hw : Near l D u v w) (hne : w ≠ u) (h' : P.Adj p w) (hp : Near l D p w v) :
    Near l D p w u ∧ Near l D u v p := by
  obtain ⟨q, h1, h2⟩ := S.parent hne
  have h3 := S.inherit h hw h1 h2
  obtain rfl := S.parent_unique h' h1 hp h3.1
  exact ⟨h2, h3.2⟩

/-- The only neighbour of `v` in `U` is `u`. -/
lemma Sys2.adj_v {u v w : V} (h : P.Adj u v) (hw : Near l D u v w) (h' : P.Adj w v) : w = u :=
  S.parent_unique h' h (S.adj_near h') hw

lemma Sys2.mid_ne {u v z : V} (h : P.Adj u v) (hz : Mid l D u v z) : z ≠ u ∧ z ≠ v := by
  have a := S.edge u v h; have b := S.d0 u; have c := S.d0 v; have d := S.dsymm u v; have e := S.lsymm u v
  unfold Mid Near at hz
  constructor <;> rintro rfl
  · apply hz.1; omega
  · apply hz.2; omega

/-- Step (1). An edge `wz` between `U` and `M`: `w` is the parent of `z` seen from `u`, and `wz` is not in the tree of `v`. -/
lemma Sys2.one {u v w z : V} (h : P.Adj u v) (hw : Near l D u v w) (hz : Mid l D u v z) (h' : P.Adj w z) :
    Near l D w z u ∧ ¬ Near l D w z v ∧ ¬ Near l D z w v := by
  have m := S.mid h hz
  have a := S.tri u w z h'; have b := S.tri v w z h'
  have c := S.tr v u z
  have e := S.dsymm w v; have f := S.dsymm w u; have g := S.dsymm z v; have i := S.dsymm z u
  have j := S.lsymm w z; have k := S.dsymm u v; have n := S.edge u v h
  have no1 : ¬ Near l D z w u := fun hh => hz.1 (S.inherit h hw h'.symm hh).2
  have no2 : ¬ Near l D z w v := by
    intro hh
    by_cases hwu : w = u
    · subst hwu
      exact (S.mid_ne h hz).2 (S.parent_unique h'.symm h.symm hh (S.adj_near h.symm))
    · exact hz.1 (S.inherit' h hw hwu h'.symm hh).2
  have no3 : ¬ Near l D w z v := by
    intro hh
    unfold Near at *; omega
  refine ⟨?_, no3, no2⟩
  unfold Near at *
  rcases a with a | a | a
  · exact a
  · exact absurd (by omega) no1
  · rcases b with b | b | b
    · exact absurd b no3
    · exact absurd (by omega) no2
    · omega

/-- Step (3). Edges inside `M` are in both trees or in neither. -/
lemma Sys2.three {u v w z : V} (h : P.Adj u v) (hw : Mid l D u v w) (hz : Mid l D u v z) (h' : P.Adj w z) :
    (Near l D w z u ∨ Near l D z w u) ↔ (Near l D w z v ∨ Near l D z w v) := by
  have m := S.mid h hz; have m' := S.mid h hw
  have a := S.tri u w z h'; have b := S.tri v w z h'
  have e := S.dsymm w v; have f := S.dsymm w u; have g := S.dsymm z v; have i := S.dsymm z u
  have j := S.lsymm w z
  unfold Near
  constructor <;> intro hh <;> omega

/-- Step (3). An edge inside `M` that is not an anti edge does not change `d(u,.) - d(v,.)`. -/
lemma Sys2.same {u v w z : V} (h : P.Adj u v) (hw : Mid l D u v w) (hz : Mid l D u v z) (h' : P.Adj w z)
    (ha : ¬ (Near l D w z u ∧ Near l D z w v)) (hb : ¬ (Near l D z w u ∧ Near l D w z v)) : D u w + D v z = D u z + D v w := by
  have t := S.three h hw hz h'
  have j := S.lsymm w z; have j' := S.lsymm u v
  by_cases hT : T l D u w z
  · unfold T at hT
    unfold Near at *
    omega
  · refine S.star u v w z h h' ?_ ?_ ?_ hT
    · rintro (⟨hh, -⟩ | ⟨-, hh⟩)
      · exact (S.mid_ne h hw).1 hh.symm
      · exact (S.mid_ne h hw).2 hh.symm
    · unfold T; unfold Mid Near at hw; rintro (hh | hh)
      · exact hw.1 hh
      · exact hw.2 (by omega)
    · unfold T; unfold Mid Near at hz; rintro (hh | hh)
      · exact hz.1 hh
      · exact hz.2 (by omega)

/-- A neighbour of `z` (in `M`) that is not in `M` with the same value of `d(u,.) - d(v,.)` is the parent of `z` seen from `u` or from `v`. -/
lemma Sys2.lost {u v z y : V} (h : P.Adj u v) (hz : Mid l D u v z) (h' : P.Adj y z)
    (hl : ¬ (Mid l D u v y ∧ D u y + D v z = D u z + D v y)) : Near l D y z u ∨ Near l D y z v := by
  by_cases hm : Mid l D u v y
  · by_contra hh
    push Not at hh
    exact hl ⟨hm, S.same h hm hz h' (fun q => hh.1 q.1) (fun q => hh.2 q.2)⟩
  · unfold Mid at hm
    by_cases hU : Near l D u v y
    · exact Or.inl (S.one h hU hz h').1
    · have hW : Near l D v u y := by tauto
      exact Or.inr (S.one h.symm hW hz.symm h').1

/-- Step (4), as a statement: `d(u,.) - d(v,.)` is constant on `M`, for every segment. -/
def Const (P : SimpleGraph V) (l D : V → V → ℕ) : Prop := ∀ u v w z, P.Adj u v → Mid l D u v w → Mid l D u v z → D u w + D v z = D u z + D v w

/-- Step (5). `uv` is the only edge between `U` and `W`. -/
lemma Sys2.five (H : Const P l D) {u v w z : V} (h : P.Adj u v) (hw : Near l D u v w) (hz : Near l D v u z) (h' : P.Adj w z) :
    w = u ∧ z = v := by
  by_cases hwu : w = u
  · subst hwu; exact ⟨rfl, S.adj_v h.symm hz h'.symm⟩
  by_cases hzv : z = v
  · subst hzv; exact ⟨S.adj_v h hw h', rfl⟩
  exfalso
  have nb : ¬ Near l D v u w := fun hh => S.not_both h hw hh
  have nb' : ¬ Near l D u v z := fun hh => S.not_both h hh hz
  have hu : Mid l D w z u := ⟨fun hh => nb (S.inherit' h.symm hz hzv h' hh).2, fun hh => nb' (S.inherit h hw h'.symm hh).2⟩
  have hv : Mid l D w z v := ⟨fun hh => nb (S.inherit h.symm hz h' hh).2, fun hh => nb' (S.inherit' h hw hwu h'.symm hh).2⟩
  have c := H w z u v h' hu hv
  have p := S.lpos u v h; have e := S.lsymm u v
  unfold Near at hw hz
  omega

/-- Step (6). A vertex of `M` with a neighbour in `U` has a neighbour in `W`. -/
lemma Sys2.gate (H : Const P l D) {u v z y : V} (h : P.Adj u v) (hz : Mid l D u v z) (h' : P.Adj y z) (hy : Near l D u v y) :
    ∃ t, P.Adj t z ∧ Near l D v u t := by
  obtain ⟨p, h1, h2⟩ := S.parent (S.mid_ne h hz).2
  refine ⟨p, h1, ?_⟩
  by_contra hW
  have hU : ¬ Near l D u v p := fun hh => (S.one h hh hz h1).2.1 h2
  have hM : Mid l D u v p := ⟨hU, hW⟩
  have c := H u v p z h hM hz
  have h3 : Near l D p z u := by
    have e1 := S.dsymm z v; have e2 := S.dsymm p v; have e3 := S.dsymm z u; have e4 := S.dsymm p u
    unfold Near at *; omega
  exact hU (S.parent_unique h' h1 (S.one h hy hz h').1 h3 ▸ hy)

/-- A vertex of `M` has at most one neighbour in `U`. -/
lemma Sys2.one_nbr {u v z y y' : V} (h : P.Adj u v) (hz : Mid l D u v z) (h1 : P.Adj y z) (h2 : P.Adj y' z)
    (hy : Near l D u v y) (hy' : Near l D u v y') : y = y' :=
  S.parent_unique h1 h2 (S.one h hy hz h1).1 (S.one h hy' hz h2).1

end GeodeticMoore
