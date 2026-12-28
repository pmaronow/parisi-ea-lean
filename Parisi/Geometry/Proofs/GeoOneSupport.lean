module
public import Parisi.Geometry.Statements.Incidence

namespace Parisi.Geometry.Proofs

private theorem geoOneSupport_fwd (d : Dim) (f : Axis d → ℕ) (h : ∑ i, f i = 1) :
    ∃ i, f i = 1 ∧ ∀ j, j ≠ i → f j = 0 := by
  have hne : ∑ i, f i ≠ 0 := by
    rw [h]
    exact one_ne_zero
  obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  have hsplit : f i + ∑ x ∈ Finset.univ.erase i, f x = 1 :=
    (Finset.add_sum_erase _ _ (Finset.mem_univ i)).trans h
  have hS : ∑ x ∈ Finset.univ.erase i, f x = 0 := by
    omega
  have hfi : f i = 1 := by
    omega
  refine ⟨i, hfi, ?_⟩
  intro j hj
  exact Finset.sum_eq_zero_iff.mp hS j (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩)

private theorem geoOneSupport_bwd (d : Dim) (f : Axis d → ℕ) (i : Axis d) (hi : f i = 1)
    (hj : ∀ j, j ≠ i → f j = 0) : ∑ j, f j = 1 := by
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i) (fun j _ hne => hj j hne), hi]

public theorem GeoOneSupport : Parisi.GeoOneSupportStatement := by
  unfold Parisi.GeoOneSupportStatement
  intro d f
  constructor
  · exact geoOneSupport_fwd d f
  · rintro ⟨i, hi, hj⟩
    exact geoOneSupport_bwd d f i hi hj

end Parisi.Geometry.Proofs
