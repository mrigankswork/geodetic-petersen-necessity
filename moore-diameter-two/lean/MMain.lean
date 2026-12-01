import MCount
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Sym.Sym2
import Mathlib.Algebra.Ring.Parity

/-! The final statements, and steps (10), (11), (12). -/

namespace GeodeticMoore
open Finset

/-! ## Statement -/

section statement
variable {V : Type*} (P : SimpleGraph V)

/-- A Moore graph of diameter 2 and degree `k`: `k^2+1` vertices, every vertex has `k` neighbours, and two different vertices are adjacent
or have a common neighbour. -/
structure IsMoore (k : ℕ) : Prop where
  card : Nat.card V = k ^ 2 + 1
  deg : ∀ v, Nat.card (P.neighborSet v) = k
  diam : ∀ v w, v ≠ w → P.Adj v w ∨ ∃ y, P.Adj v y ∧ P.Adj y w

/-- The two ends of an edge, in some order. -/
noncomputable def edgeEnds (e : P.edgeSet) : V × V := Quot.out (e : Sym2 V)

/-- The subdivision of `P` in which every edge `e` is replaced by a path (a *segment*) with `x e + 1` edges. These are the graphs
homeomorphic to `P`. -/
noncomputable def Subdiv (x : P.edgeSet → ℕ) : SimpleGraph (SV V x) := Sub (edgeEnds P) x

/-- The number of edges of the segment that joins `u` and `v` (0 if there is none). -/
noncomputable def segLen (x : P.edgeSet → ℕ) (u v : V) : ℕ := seg (edgeEnds P) x u v

/-- `c 0, c 1, …, c (n-1)` are the nodes of a cycle with `n` segments. -/
def IsCyc {n : ℕ} [NeZero n] (c : Fin n → V) : Prop := Function.Injective c ∧ ∀ i, P.Adj (c i) (c (i + 1))

/-- The length of that cycle. -/
noncomputable def cycLen (x : P.edgeSet → ℕ) {n : ℕ} [NeZero n] (c : Fin n → V) : ℕ := ∑ i, segLen P x (c i) (c (i + 1))

/-- (1) Each path composed of two successive segments is a geodesic. -/
def Cond1 (x : P.edgeSet → ℕ) : Prop := ∀ u v w, P.Adj u v → P.Adj v w → u ≠ w →
  (Subdiv P x).dist (.inl u) (.inl w) = segLen P x u v + segLen P x v w

/-- (2) Each cycle containing five segments has odd length. -/
def Cond2 (x : P.edgeSet → ℕ) : Prop := ∀ c : Fin 5 → V, IsCyc P c → Odd (cycLen P x c)

/-- (3) All cycles containing six segments have equal length. -/
def Cond3 (x : P.edgeSet → ℕ) : Prop := ∀ c c' : Fin 6 → V, IsCyc P c → IsCyc P c' → cycLen P x c = cycLen P x c'

end statement

/-! ## Part III -/

section
variable {V : Type*} [Fintype V] {P : SimpleGraph V} {l D : V → V → ℕ} {k : ℕ}
variable (S : Sys2 P l D) (hM : Moore P k) (hk : 7 ≤ k)

open Classical in
/-- The constant value of `d(u,.) - d(v,.)` on `M`. -/
noncomputable def g (l D : V → V → ℕ) (u v : V) : ℤ := if h : ∃ z, Mid l D u v z then (D u h.choose : ℤ) - D v h.choose else 0

include S hM hk

lemma g_eq {u v z : V} (h : P.Adj u v) (hz : Mid l D u v z) : g l D u v = (D u z : ℤ) - D v z := by
  have hh : ∃ z, Mid l D u v z := ⟨z, hz⟩
  unfold g
  rw [dif_pos hh]
  have := hM.const hk S u v _ _ h hh.choose_spec hz
  omega

lemma dist2 {u c b : V} (h1 : P.Adj u c) (h2 : P.Adj c b) (hne : b ≠ u) : D u b = l u c + l c b := by
  have := turn S hM hk h1.symm h2 hne
  have e1 := S.dsymm u b; have e2 := S.edge c b h2; have e3 := S.dsymm b c; have e4 := S.lsymm u c
  unfold Near at this
  omega

/-- The fourth vertex of a path with three edges is in `M` for the first segment. -/
lemma path_mid {v u c b : V} (h1 : P.Adj v u) (h2 : P.Adj u c) (h3 : P.Adj c b) (hcv : c ≠ v) (hbu : b ≠ u) : Mid l D u v b := by
  have hnvc : ¬ P.Adj v c := hM.no_tri h1 h2
  have hnub : ¬ P.Adj u b := hM.no_tri h2 h3
  have hbv : b ≠ v := by rintro rfl; exact hnvc h3.symm
  constructor
  · intro hh
    -- `b` in `U`: the geodesic from `b` to `v` runs through `u`, but by (9) it runs through the common neighbour of `b` and `v`
    have hnvb : ¬ P.Adj v b := fun hh => hbu (hM.no_sq hcv.symm h1 h2 hh h3.symm).symm
    obtain ⟨y, y1, y2⟩ := hM.common hbv.symm hnvb
    have hyu : y ≠ u := by rintro rfl; exact hnub y2
    have e1 := dist2 S hM hk y1 y2 hbv
    -- the geodesic from `v` to `b` runs through `y`, hence not through `u`
    have e2 := S.parent_unique (s := b) h1.symm y1.symm hh (by
      have a1 := S.dsymm v b; have a2 := S.edge y b y2; have a3 := S.dsymm b y; have a4 := S.lsymm v y
      unfold Near; omega)
    exact hyu e2.symm
  · intro hh
    -- `b` in `W`: the geodesic from `u` to `b` runs through `v`, but it runs through `c`
    have e1 := dist2 S hM hk h2 h3 hbu
    have e2 := S.parent_unique (s := b) h1 h2.symm hh (by
      have a1 := S.dsymm u b; have a2 := S.edge c b h3; have a3 := S.dsymm b c; have a4 := S.lsymm u c
      unfold Near; omega)
    exact hcv e2.symm

/-- Step (10). -/
lemma ten {v u c b : V} (h1 : P.Adj v u) (h2 : P.Adj u c) (h3 : P.Adj c b) (hcv : c ≠ v) (hbu : b ≠ u) :
    (l u v : ℤ) + g l D u v = l c b + g l D c b := by
  have m1 := path_mid S hM hk h1 h2 h3 hcv hbu
  have m2 := path_mid S hM hk h3.symm h2.symm h1.symm hbu.symm hcv.symm
  rw [g_eq S hM hk h1.symm m1, g_eq S hM hk h3 m2]
  have e1 := dist2 S hM hk h2 h3 hbu
  have e2 := dist2 S hM hk h2.symm h1.symm hcv.symm
  have a1 := S.dsymm v b; have a2 := S.lsymm u c; have a3 := S.lsymm u v
  omega

/-- Step (11): all segments have the same length. -/
lemma eleven {u v u' v' : V} (h : P.Adj u v) (h' : P.Adj u' v') : l u v = l u' v' := by
  have hk3 : 3 ≤ k := by omega
  -- `F(u,.)` is constant
  have f1 : ∀ u v v', P.Adj u v → P.Adj u v' → (l u v : ℤ) + g l D u v = l u v' + g l D u v' := by
    intro u v v' h h'
    obtain ⟨c, c1, c2, c3⟩ := hM.third hk3 u v v'
    obtain ⟨b, b1, b2, -⟩ := hM.third hk3 c u u
    rw [ten S hM hk h.symm c1 b1 c2 b2, ten S hM hk h'.symm c1 b1 c3 b2]
  -- `F` agrees at adjacent vertices
  have f2 : ∀ u c, P.Adj u c → ∀ v b, P.Adj u v → P.Adj c b → (l u v : ℤ) + g l D u v = l c b + g l D c b := by
    intro u c h v b hv hb
    obtain ⟨v1, p1, p2, -⟩ := hM.third hk3 u c c
    obtain ⟨b1, q1, q2, -⟩ := hM.third hk3 c u u
    rw [f1 u v v1 hv p1, f1 c b b1 hb q1]
    exact ten S hM hk p1.symm h q1 p2.symm q2
  have f3 : ∀ u c, ∀ v b, P.Adj u v → P.Adj c b → (l u v : ℤ) + g l D u v = l c b + g l D c b := by
    intro u c v b hv hb
    by_cases huc : u = c
    · subst huc; exact f1 _ _ _ hv hb
    by_cases hadj : P.Adj u c
    · exact f2 u c hadj v b hv hb
    · obtain ⟨y, y1, y2⟩ := hM.common huc hadj
      rw [f2 u y y1 v u hv y1.symm]
      exact f2 y c y2 u b y1.symm hb
  have hg : ∀ u v, P.Adj u v → g l D u v + g l D v u = 0 := by
    intro u v h
    obtain ⟨c, c1, c2, -⟩ := hM.third hk3 u v v
    obtain ⟨b, b1, b2, -⟩ := hM.third hk3 c u u
    have m := path_mid S hM hk h.symm c1 b1 c2 b2
    rw [g_eq S hM hk h m, g_eq S hM hk h.symm m.symm]
    omega
  have q1 := f3 u u' v v' h h'
  have q2 := f3 u v v u h h.symm
  have q3 := f3 u' v' v' u' h' h'.symm
  have q4 := hg u v h; have q5 := hg u' v' h'
  have q6 := S.lsymm u v; have q7 := S.lsymm u' v'
  omega

/-- Step (12): the common length is odd. -/
lemma twelve {u v : V} (h : P.Adj u v) : l u v % 2 = 1 := by
  have hk3 : 3 ≤ k := by omega
  obtain ⟨a, a1, a2, -⟩ := hM.third hk3 v u u
  obtain ⟨z, z1, z2, -⟩ := hM.third hk3 a v v
  -- path u v a z; the edge az and the root u
  have hza : ¬ P.Adj u z := by
    intro hh
    exact z2 (hM.no_sq a2 a1.symm h.symm z1 hh.symm).symm
  have hzu : u ≠ z := by rintro rfl; exact hM.no_tri h a1 z1.symm
  obtain ⟨b, b1, b2⟩ := hM.common hzu hza
  have e1 := dist2 S hM hk h a1 a2
  have e2 := dist2 S hM hk b1 b2 hzu.symm
  have l1 := eleven S hM hk a1 h; have l2 := eleven S hM hk b1 h; have l3 := eleven S hM hk b2 h; have l4 := eleven S hM hk z1 h
  have p := S.lpos u v h
  have t := S.tri u a z z1
  omega

end

/-! ## From the definition of a Moore graph to the counting form -/

lemma IsMoore.moore {V : Type*} [Fintype V] {P : SimpleGraph V} {k : ℕ} (h : IsMoore P k) : Moore P k := by
  classical
  have hcard : Fintype.card V = k ^ 2 + 1 := by rw [← Nat.card_eq_fintype_card]; exact h.card
  have hdeg : ∀ v, ∑ w, ad P v w = k := by
    intro v
    have e : ∑ w, ad P v w = (univ.filter fun w => P.Adj v w).card := by
      rw [Finset.card_filter]; rfl
    rw [e, ← h.deg v]
    exact (Nat.subtype_card _ fun w => by simp).symm
  have key : ∀ v w, v ≠ w → ∑ y, ad P v y * ad P y w + ad P v w = 1 := by
    intro v
    have hge : ∀ w ∈ univ.erase v, 1 ≤ ∑ y, ad P v y * ad P y w + ad P v w := by
      intro w hw
      rcases h.diam v w (Finset.ne_of_mem_erase hw).symm with hh | ⟨y, y1, y2⟩
      · rw [ad_one hh]; omega
      · have : ad P v y * ad P y w ≤ ∑ y, ad P v y * ad P y w :=
          Finset.single_le_sum (f := fun y => ad P v y * ad P y w) (fun _ _ => Nat.zero_le _) (mem_univ y)
        rw [ad_one y1, ad_one y2] at this; omega
    have hsum : ∑ w, (∑ y, ad P v y * ad P y w + ad P v w) = k * k + k := by
      rw [Finset.sum_add_distrib, hdeg, Finset.sum_comm]
      congr 1
      simp only [← Finset.mul_sum, hdeg]
      rw [← Finset.sum_mul, hdeg]
    have hvv : ∑ y, ad P v y * ad P y v + ad P v v = k := by
      rw [ad_zero (P.loopless.irrefl v), add_zero, ← hdeg v]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [ad_comm y v]
      by_cases hh : P.Adj v y
      · rw [ad_one hh]
      · rw [ad_zero hh]
    rw [← Finset.add_sum_erase univ _ (mem_univ v), hvv] at hsum
    have hones : ∑ w ∈ univ.erase v, 1 = k * k := by
      have := Finset.card_erase_add_one (mem_univ v)
      rw [Finset.card_univ, hcard] at this
      rw [sum_const, smul_eq_mul, mul_one]
      have e : k ^ 2 = k * k := by ring
      omega
    intro w hvw
    have := (Finset.sum_eq_sum_iff_of_le hge).1 (by omega) w (Finset.mem_erase.2 ⟨hvw.symm, mem_univ w⟩)
    exact this.symm
  refine ⟨hcard, hdeg, fun v w hvw => ?_, fun v w hne hvw => ?_⟩
  · have := key v w hvw.ne; rw [ad_one hvw] at this; omega
  · have := key v w hne; rw [ad_zero hvw] at this; omega

/-! ## The theorem -/

section main
variable {V : Type*} {P : SimpleGraph V}

instance edgeEnds_simple : Simple (edgeEnds P) where
  ne e h := by
    have h1 : s((edgeEnds P e).1, (edgeEnds P e).2) = (e : Sym2 V) := Quot.out_eq (e : Sym2 V)
    have h2 : P.Adj (edgeEnds P e).1 (edgeEnds P e).2 := by
      rw [← SimpleGraph.mem_edgeSet, h1]; exact e.2
    exact h2.ne h
  uniq e e' h := by
    have h1 : s((edgeEnds P e).1, (edgeEnds P e).2) = (e : Sym2 V) := Quot.out_eq (e : Sym2 V)
    have h2 : s((edgeEnds P e').1, (edgeEnds P e').2) = (e' : Sym2 V) := Quot.out_eq (e' : Sym2 V)
    apply Subtype.ext
    rw [← h1, ← h2]
    rcases h with h | h
    · rw [h]
    · rw [h]; exact Sym2.eq_swap

lemma adj_iff_PA (u v : V) : P.Adj u v ↔ PA (edgeEnds P) u v := by
  constructor
  · intro h
    refine ⟨⟨s(u, v), h⟩, ?_⟩
    have h1 : s((edgeEnds P ⟨s(u, v), h⟩).1, (edgeEnds P ⟨s(u, v), h⟩).2) = s(u, v) := Quot.out_eq s(u, v)
    rw [Sym2.eq_iff] at h1
    rcases h1 with ⟨a, b⟩ | ⟨a, b⟩
    · exact Or.inl (Prod.ext a b)
    · exact Or.inr (Prod.ext a b)
  · rintro ⟨e, h⟩
    have h1 : s((edgeEnds P e).1, (edgeEnds P e).2) = (e : Sym2 V) := Quot.out_eq (e : Sym2 V)
    have h2 : s(u, v) = (e : Sym2 V) := by
      rw [← h1]
      rcases h with h | h <;> rw [h]
      exact Sym2.eq_swap
    rw [← SimpleGraph.mem_edgeSet, h2]; exact e.2

variable {k : ℕ}

lemma IsMoore.fintype (h : IsMoore P k) : Nonempty (Fintype V) := by
  have : Finite V := Nat.finite_of_card_ne_zero (by rw [h.card]; omega)
  exact ⟨Fintype.ofFinite V⟩

lemma sys2 [Fintype V] (hM : Moore P k) (hk : 7 ≤ k) {x : P.edgeSet → ℕ} (hG : Geodetic (Subdiv P x)) :
    Sys2 P (segLen P x) (D (edgeEnds P) x) where
  toSys := sys adj_iff_PA hG
  edge := fun _ _ h => (sys adj_iff_PA hG).edge (fun u v p => hM.third (by omega) u v p)
    (fun u v y h1 h2 h3 => hM.avoid (by omega) u v y h1 h2 h3) h

/-- **Main theorem.** Let `P` be a Moore graph of diameter 2 and degree `k ≥ 7` (the Hoffman-Singleton graph, or a Moore graph of degree 57 if
one exists). If a graph homeomorphic to `P` is geodetic, then all its segments have the same odd length, and the distance between the ends
of any two successive segments is twice that length. -/
theorem uniform (hP : IsMoore P k) (hk : 7 ≤ k) (x : P.edgeSet → ℕ) (hG : Geodetic (Subdiv P x)) :
    ∃ L, Odd L ∧ (∀ e, x e + 1 = L) ∧
      ∀ u v w, P.Adj u v → P.Adj v w → u ≠ w → (Subdiv P x).dist (.inl u) (.inl w) = L + L := by
  obtain ⟨hF⟩ := hP.fintype
  have hM := hP.moore
  have S := sys2 hM hk hG
  have hseg : ∀ (e : P.edgeSet), ∃ u v, P.Adj u v ∧ segLen P x u v = x e + 1 := fun e =>
    ⟨(edgeEnds P e).1, (edgeEnds P e).2, (adj_iff_PA _ _).2 ⟨e, Or.inl rfl⟩, seg_eq (Or.inl rfl)⟩
  have hne : Nonempty V := by
    have : 0 < Fintype.card V := by rw [hM.card]; omega
    exact Fintype.card_pos_iff.1 this
  obtain ⟨r⟩ := hne
  obtain ⟨r', hr, -⟩ := hM.third (by omega) r r r
  refine ⟨segLen P x r r', Nat.odd_iff.2 (twelve S hM hk hr), fun e => ?_, fun u v w h1 h2 h3 => ?_⟩
  · obtain ⟨u, v, h, he⟩ := hseg e
    rw [← he]; exact eleven S hM hk h hr
  · have := dist2 S hM hk h1 h2 h3.symm
    rw [eleven S hM hk h1 hr, eleven S hM hk h2 hr] at this
    exact this

/-- **Necessity of Frasser's three conditions** (arXiv:2202.10663, section 3.A, second statement, diameter 2) for every Moore graph of degree
`k ≥ 7`. -/
theorem necessity (hP : IsMoore P k) (hk : 7 ≤ k) (x : P.edgeSet → ℕ) (hG : Geodetic (Subdiv P x)) :
    Cond1 P x ∧ Cond2 P x ∧ Cond3 P x := by
  obtain ⟨L, hL, h1, h2⟩ := uniform hP hk x hG
  have hs : ∀ u v, P.Adj u v → segLen P x u v = L := fun u v h => by
    obtain ⟨e, he⟩ := (adj_iff_PA u v).1 h
    rw [← h1 e]; exact seg_eq he
  have hc : ∀ {n : ℕ} [NeZero n] (c : Fin n → V), IsCyc P c → cycLen P x c = n * L := by
    intro n _ c hc
    unfold cycLen
    rw [Finset.sum_congr rfl fun i _ => hs _ _ (hc.2 i)]
    simp
  refine ⟨fun u v w a b c => ?_, fun c h => ?_, fun c c' h h' => ?_⟩
  · rw [hs u v a, hs v w b]; exact h2 u v w a b c
  · rw [hc c h]; exact Odd.mul (by decide) hL
  · rw [hc c h, hc c' h']

end main
end GeodeticMoore

#print axioms GeodeticMoore.uniform
#print axioms GeodeticMoore.necessity
