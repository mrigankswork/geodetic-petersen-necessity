import MMain
import MHSData

/-! The Hoffman-Singleton graph (Robertson's pentagons and pentagrams) is a Moore graph of degree 7, so the theorem applies to it. -/

namespace GeodeticMoore

/-- The Hoffman-Singleton graph. -/
def HS : SimpleGraph (Fin 50) where
  Adj u v := hsTab u v = true
  symm := ⟨fun u v h => hsTab_symm u v h⟩
  loopless := ⟨fun u h => hsTab_irrefl u h⟩

theorem hs_isMoore : IsMoore HS 7 where
  card := by rw [Nat.card_eq_fintype_card, Fintype.card_fin]; rfl
  deg v := by
    classical
    have hnd : ((List.range 50).filter (hsTab v)).Nodup := List.Nodup.filter _ List.nodup_range
    have e : Nat.card (HS.neighborSet v) = Nat.card {w : ℕ // w ∈ ((List.range 50).filter (hsTab v)).toFinset} := by
      refine Nat.card_congr ⟨fun w => ⟨w.1.val, ?_⟩, fun w => ⟨⟨w.1, ?_⟩, ?_⟩, fun w => rfl, fun w => rfl⟩
      · have hw : hsTab v w.1 = true := w.2
        rw [List.mem_toFinset, List.mem_filter, List.mem_range]; exact ⟨w.1.isLt, hw⟩
      · have hw := w.2
        rw [List.mem_toFinset, List.mem_filter, List.mem_range] at hw; exact hw.1
      · have hw := w.2
        rw [List.mem_toFinset, List.mem_filter, List.mem_range] at hw; exact hw.2
    rw [e, Nat.subtype_card _ fun w => Iff.rfl, List.toFinset_card_of_nodup hnd, hs_deg]
  diam := hs_diam

/-- Every geodetic graph homeomorphic to the Hoffman-Singleton graph has all segments of one common odd length. -/
theorem hs_uniform (x : HS.edgeSet → ℕ) (hG : Geodetic (Subdiv HS x)) : ∃ L, Odd L ∧ ∀ e, x e + 1 = L := by
  obtain ⟨L, h1, h2, -⟩ := uniform hs_isMoore (by omega) x hG
  exact ⟨L, h1, h2⟩

/-- Degree 57. -/
theorem degree57_uniform {V : Type*} {P : SimpleGraph V} (hP : IsMoore P 57) (x : P.edgeSet → ℕ) (hG : Geodetic (Subdiv P x)) :
    ∃ L, Odd L ∧ ∀ e, x e + 1 = L := by
  obtain ⟨L, h1, h2, -⟩ := uniform hP (by omega) x hG
  exact ⟨L, h1, h2⟩

end GeodeticMoore

#print axioms GeodeticMoore.hs_uniform
#print axioms GeodeticMoore.degree57_uniform
