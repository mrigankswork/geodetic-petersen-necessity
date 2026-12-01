import MHS

/-! Sanity check: the hypotheses of the theorem can be satisfied. A Moore graph with all segments of length 1 is geodetic in the sense of
`Geodetic (Subdiv P x)`. Not used in the theorem. -/

namespace GeodeticMoore
open SimpleGraph

lemma geodetic_of_common {V : Type*} (H : SimpleGraph V)
    (h : ∀ u v, u ≠ v → ¬ H.Adj u v → ∃ y, (H.Adj u y ∧ H.Adj y v) ∧ ∀ z, H.Adj u z → H.Adj z v → z = y) : Geodetic H := by
  intro u v
  by_cases huv : u = v
  · subst huv
    refine ⟨.nil, by simp, fun p hp => ?_⟩
    rw [SimpleGraph.dist_self] at hp
    cases p with
    | nil => rfl
    | cons _ _ => simp at hp
  by_cases hadj : H.Adj u v
  · have hd : H.dist u v = 1 := SimpleGraph.dist_eq_one_iff_adj.2 hadj
    refine ⟨.cons hadj .nil, by simp [hd], fun p hp => ?_⟩
    rw [hd] at hp
    cases p with
    | nil => exact absurd rfl huv
    | cons h1 p =>
      cases p with
      | nil => rfl
      | cons _ _ => simp at hp
  · obtain ⟨y, ⟨y1, y2⟩, hy⟩ := h u v huv hadj
    have hd : H.dist u v = 2 := by
      have a : H.dist u v ≤ 2 := SimpleGraph.dist_le (.cons y1 (.cons y2 .nil))
      have r : H.Reachable u v := ⟨.cons y1 (.cons y2 .nil)⟩
      have b : H.dist u v ≠ 0 := fun hh => huv ((r.dist_eq_zero_iff).1 hh)
      have c : H.dist u v ≠ 1 := fun hh => hadj (SimpleGraph.dist_eq_one_iff_adj.1 hh)
      omega
    refine ⟨.cons y1 (.cons y2 .nil), by simp [hd], fun p hp => ?_⟩
    rw [hd] at hp
    cases p with
    | nil => exact absurd rfl huv
    | cons h1 p =>
      cases p with
      | nil => simp at hp
      | cons h2 p =>
        cases p with
        | nil =>
          obtain rfl := hy _ h1 h2
          rfl
        | cons _ _ => simp at hp

lemma adj_zero {V : Type*} {P : SimpleGraph V} (u v : V) :
    (Subdiv P fun _ => 0).Adj (.inl u) (.inl v) ↔ P.Adj u v := by
  constructor
  · intro h
    obtain ⟨e, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := adj_node h
    · have e1 := pt_last (ends := edgeEnds P) (x := fun _ => 0) e
      rw [h2.trans e1, ] at h
      simp only [Nat.reduceAdd] at e1
      rw [e1] at h2
      refine (adj_iff_PA u v).2 ⟨e, Or.inl (Prod.ext h1 ?_)⟩
      simpa using h2.symm
    · rw [pt_zero] at h2
      refine (adj_iff_PA u v).2 ⟨e, Or.inr (Prod.ext ?_ h1)⟩
      simpa using h2.symm
  · intro h
    obtain ⟨e, he⟩ := (adj_iff_PA u v).1 h
    have s := step_adj (ends := edgeEnds P) (x := fun _ => 0) e (i := 0) (le_refl _)
    have e0 := pt_zero (ends := edgeEnds P) (x := fun _ => 0) e
    have e1 : pt (edgeEnds P) (fun _ => 0) e (0 + 1) = .inl (edgeEnds P e).2 := pt_last (ends := edgeEnds P) (x := fun _ => 0) e
    rw [e0, e1] at s
    rcases he with he | he <;> rw [he] at s
    · exact s
    · exact s.symm

/-- A Moore graph itself (all segments of length 1) satisfies the hypothesis of the theorem. -/
theorem moore_geodetic {V : Type*} {P : SimpleGraph V} {k : ℕ} (hP : IsMoore P k) : Geodetic (Subdiv P fun _ => 0) := by
  obtain ⟨hF⟩ := hP.fintype
  have hM := hP.moore
  apply geodetic_of_common
  rintro (u | ⟨e, ⟨i, hi⟩⟩) (v | ⟨f, ⟨j, hj⟩⟩) hne hadj
  · rw [adj_zero] at hadj
    have huv : u ≠ v := fun hh => hne (by rw [hh])
    obtain ⟨y, y1, y2⟩ := hM.common huv hadj
    refine ⟨.inl y, ⟨(adj_zero u y).2 y1, (adj_zero y v).2 y2⟩, ?_⟩
    rintro (z | ⟨f, ⟨j, hj⟩⟩) h1 h2
    · rw [adj_zero] at h1 h2
      rw [hM.no_sq huv h1 h2 y1 y2]
    · exact absurd hj (Nat.not_lt_zero j)
  · exact absurd hj (Nat.not_lt_zero j)
  · exact absurd hi (Nat.not_lt_zero i)
  · exact absurd hi (Nat.not_lt_zero i)

theorem hs_geodetic : Geodetic (Subdiv HS fun _ => 0) := moore_geodetic hs_isMoore

end GeodeticMoore

#print axioms GeodeticMoore.hs_geodetic
