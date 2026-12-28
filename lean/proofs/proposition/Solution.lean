import Target
import Cut
open Finset

theorem wishpool_solution : wishpool_target_prop := by
  classical
  intro n G deg D x y _ _ size _hx _hy hxy inside _ common
  obtain ⟨z,hz,hxZ,hyZ⟩ := common
  have a := inside z hz
  rw [ite_eq_right (not_or_intro hxZ.ne.symm hyZ.ne.symm)] at a
  have b := Cut.split (deg z) D
  have eq : ({x,y} : Finset (Fin n)) = limitedNeighbors G D z := by
    apply eq_of_subset_of_card_le
    · intro w hw
      rcases mem_insert.mp hw with rfl | h
      · exact mem_filter.mpr ⟨_hx,hxZ.symm⟩
      · rw [mem_singleton] at h
        subst w
        exact mem_filter.mpr ⟨_hy,hyZ.symm⟩
    · rw [card_pair hxy]
      omega
  refine ⟨z,hz,?_,?_⟩
  · rw [card_erase_of_mem hz,size]
    omega
  intro v hv
  have vd := (mem_erase.mp hv).2
  have rel : v = x ∨ v = y ↔ G.Adj v z := by
    have e := congrArg (fun s : Finset (Fin n) => v ∈ s) eq
    simp [limitedNeighbors,vd] at e
    exact e.trans ⟨fun h => h.symm,fun h => h.symm⟩
  have p := inside v vd
  have q := Cut.split (deg v) D
  have t := Cut.erase (G := G) (v := v) hz
  simp only [rel] at p
  split at p <;> rename_i h
  · rw [ite_eq_left h] at t
    omega
  · rw [ite_eq_right h] at t
    omega
