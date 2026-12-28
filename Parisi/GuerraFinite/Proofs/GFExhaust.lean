module
public import Parisi.GuerraFinite.Statements.Cuts

namespace Parisi.GuerraFinite.Proofs

open MeasureTheory Filter

private lemma exists_pos_atom (X : Type) [MeasurableSpace X] [MeasurableSingletonClass X]
    [Countable X] (ν : Measure X) [IsProbabilityMeasure ν] :
    ∃ x0 : X, ν {x0} ≠ 0 := by
  by_contra h
  have hzero : ∀ x : X, ν {x} = 0 := fun x => not_not.1 (fun hx => h ⟨x, hx⟩)
  have h1 : ν (⋃ x : X, ({x} : Set X)) = 0 :=
    measure_iUnion_null (fun x => hzero x)
  have h2 : (⋃ x : X, ({x} : Set X)) = Set.univ := by
    ext y
    simp
  rw [h2, measure_univ] at h1
  exact one_ne_zero h1

public theorem GFExhaust : Parisi.GFExhaustStatement := by
  classical
  intro X _ _ _ ν _
  obtain ⟨x0, hx0⟩ := exists_pos_atom X ν
  have hne : Nonempty X := ⟨x0⟩
  obtain ⟨f, hf⟩ := exists_surjective_nat X
  refine ⟨fun n => insert x0 ((Finset.range (n + 1)).image f), ?_, ?_⟩
  · intro n
    have hsub : ({x0} : Set X) ⊆ ↑(insert x0 ((Finset.range (n + 1)).image f)) := by
      intro y hy
      rw [Set.mem_singleton_iff] at hy
      rw [hy]
      exact Finset.mem_coe.2 (Finset.mem_insert_self _ _)
    have h2 : ν {x0} ≤ ν ↑(insert x0 ((Finset.range (n + 1)).image f)) :=
      measure_mono hsub
    intro hzero
    exact hx0 (le_zero_iff.1 (le_of_le_of_eq h2 hzero))
  · intro x
    obtain ⟨k, rfl⟩ := hf x
    refine Filter.eventually_atTop.2 ⟨k, fun n hn => ?_⟩
    have hk : k < n + 1 := by omega
    have hmem : f k ∈ (Finset.range (n + 1)).image f :=
      Finset.mem_image.2 ⟨k, Finset.mem_range.2 hk, rfl⟩
    exact Finset.mem_coe.2 (Finset.mem_insert_of_mem hmem)

end Parisi.GuerraFinite.Proofs
