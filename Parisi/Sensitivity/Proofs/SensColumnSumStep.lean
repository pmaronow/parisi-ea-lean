module
public import Parisi.Sensitivity.Statements.Site

namespace Parisi.Sensitivity.Proofs

open Parisi

private theorem sum_features_eq_columns {V : Type} [Fintype V] [DecidableEq V] (i : V)
    (F : Features V → ℝ)
    (hinj : Function.Injective (sensColumns i))
    (hrange : ∀ j : Features V, j ∈ Set.range (sensColumns i) ↔ j ≠ Sum.inl i) :
    (∑ j, F j) = F (Sum.inl i) + ∑ x, F (sensColumns i x) := by
  have himg : Finset.univ.image (sensColumns i) = Finset.univ.erase (Sum.inl i) := by
    ext j
    rw [Finset.mem_image, Finset.mem_erase]
    constructor
    · rintro ⟨a, -, ha⟩
      refine ⟨?_, Finset.mem_univ _⟩
      subst ha
      exact (hrange _).mp ⟨a, rfl⟩
    · rintro ⟨hne, -⟩
      obtain ⟨a, ha⟩ := (hrange j).mpr hne
      exact ⟨a, Finset.mem_univ _, ha⟩
  rw [← Finset.add_sum_erase Finset.univ F (Finset.mem_univ (Sum.inl i)),
    ← himg, Finset.sum_image (fun x _ y _ h => hinj h)]

public theorem SensColumnSumStep : Parisi.SensColumnSumStepStatement := by
  intro hcols
  unfold Parisi.SensColumnsStatement at hcols
  unfold Parisi.SensColumnSumStatement
  intro V _ _ i F
  obtain ⟨hinj, hrange⟩ := hcols V i
  rw [sum_features_eq_columns i F hinj hrange,
    Fintype.sum_sum_type (fun x => F (sensColumns i x)), add_assoc]

end Parisi.Sensitivity.Proofs
