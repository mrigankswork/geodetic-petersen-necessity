import NecMetric

/-! The facts about the ten nodes as a structure. -/

namespace GeodeticPetersen

/-- `uv` lies on a geodesic from `s` to one of `u`, `v`. -/
def T (l D : Fin 10 → Fin 10 → ℕ) (s u v : Fin 10) : Prop := D s v = D s u + l u v ∨ D s u = D s v + l u v
instance (l D s u v) : Decidable (T l D s u v) := by unfold T; infer_instance

structure Sys (l D : Fin 10 → Fin 10 → ℕ) : Prop where
  lsymm : ∀ u v, l u v = l v u
  lpos : ∀ u v, PA u v → 1 ≤ l u v
  dsymm : ∀ u v, D u v = D v u
  d0 : ∀ u, D u u = 0
  dpos : ∀ u v, D u v = 0 → u = v
  tr : ∀ u v w, D u w ≤ D u v + D v w
  tri : ∀ s u v, PA u v → D s v = D s u + l u v ∨ D s u = D s v + l u v ∨
    ((l u v + D s u + D s v) % 2 = 1 ∧ D s v < D s u + l u v ∧ D s u < D s v + l u v)
  hop : ∀ s t, s ≠ t → ∃ w, PA s w ∧ D s t = l s w + D w t
  uniq : ∀ s t w w', PA s w → PA s w' → D s t = l s w + D w t → D s t = l s w' + D w' t → w = w'
  star : ∀ u v w z, PA u v → PA w z → ¬ ((u = w ∧ v = z) ∨ (u = z ∧ v = w)) → ¬ T l D w u v → ¬ T l D z u v →
    ¬ T l D u w z → D u w + D v z = D u z + D v w

lemma PA_symm {u v : Fin 10} (h : PA u v) : PA v u := by
  obtain ⟨e, h⟩ := h; exact ⟨e, h.symm⟩

lemma PA_irrefl : ∀ u, ¬ PA u u := by decide
lemma PA_ne {u v : Fin 10} (h : PA u v) : u ≠ v := fun e => PA_irrefl v (e ▸ h)

theorem sys {x : Fin 15 → ℕ} (hG : Geodetic (Sub x)) : Sys (seg x) (D x) where
  lsymm := seg_comm
  lpos := fun u v ⟨e, h⟩ => by rw [seg_eq h]; omega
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
  tri := fun s u v ⟨e, h⟩ => by
    have := tri_out hG e (.inl s) (out_inl e s) h
    simp only [SimpleGraph.dist_comm (v := (Sum.inl s : SV x))] at this
    rw [seg_eq h]; exact this
  hop := fun s t h => D_hop hG h
  uniq := fun s t w w' h h' => D_uniq hG h h'
  star := fun u v w z ⟨e, he⟩ ⟨f, hf⟩ hne hw hz hu => by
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
    · have hu' : ¬ (D x v z = D x v w + (x f + 1) ∨ D x v w = D x v z + (x f + 1)) := by
        have c1 := tri_out hG e (.inl w) (out_inl e w) (Or.inr he)
        have c2 := tri_out hG e (.inl z) (out_inl e z) (Or.inr he)
        have c3 := tri_out hG f (.inl u) (out_inl f u) hf
        simp only [SimpleGraph.dist_comm (u := (Sum.inl u : SV x)), SimpleGraph.dist_comm (u := (Sum.inl v : SV x)),
          D] at *
        omega
      have := star_e hG hef he hf (fun h => hw h.symm) (fun h => hz h.symm) hu'
      omega

end GeodeticPetersen
