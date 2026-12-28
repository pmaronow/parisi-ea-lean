module
public import Parisi.SpectralMoments.Statements.Moments

namespace Parisi.SpectralMoments.Proofs

private theorem sm_sum_le {J : Type} [Fintype J] (w : J → ℝ) (f g : J → ℝ) (C : ℝ)
    (hw0 : ∀ t, 0 ≤ w t) (hw1 : ∑ t, w t = 1) (h : ∀ t, f t ≤ C + g t) :
    ∑ t, w t * f t ≤ C + ∑ t, w t * g t := by
  have h1 : ∑ t, w t * f t ≤ ∑ t, w t * (C + g t) :=
    Finset.sum_le_sum fun t _ => mul_le_mul_of_nonneg_left (h t) (hw0 t)
  have h2 : ∑ t, w t * (C + g t) = C + ∑ t, w t * g t := by
    rw [Finset.sum_congr rfl (fun t _ => mul_add (w t) C (g t)), Finset.sum_add_distrib,
      ← Finset.sum_mul, hw1, one_mul]
  linarith

public theorem SmAverageLe : Parisi.SmAverageLeStatement := by
  unfold Parisi.SmAverageLeStatement
  intro p d L i hF F G C hle
  obtain ⟨w, hw0, hw1, hrep⟩ := hF
  unfold Parisi.smEval
  rw [hrep 0 1 (by decide) F, hrep 0 1 (by decide) G]
  exact sm_sum_le w _ _ C hw0 hw1 hle

end Parisi.SpectralMoments.Proofs
