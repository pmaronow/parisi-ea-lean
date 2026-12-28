module
public import Parisi.AuxLevel.Statements.Observables

namespace Parisi.AuxLevel.Proofs

private theorem abs_mul_le_sq_add_sq (a b : ℝ) : |a * b| ≤ a ^ 2 + b ^ 2 := by
  rw [abs_le]
  constructor
  · nlinarith [sq_nonneg (a + b), sq_nonneg a, sq_nonneg b]
  · nlinarith [sq_nonneg (a - b), sq_nonneg a, sq_nonneg b]

private theorem abs_sum_mul_le {ι : Type} [Fintype ι] (v w : ι → ℝ) :
    |∑ x, v x * w x| ≤ (∑ x, v x ^ 2) + ∑ x, w x ^ 2 := by
  rw [← Finset.sum_add_distrib]
  exact (Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun x _ => abs_mul_le_sq_add_sq (v x) (w x))

private theorem measurable_sum_mul {X ι : Type} [MeasurableSpace X] [Fintype ι]
    (F G : X → ι → ℝ) (hF : ∀ i, Measurable (fun z => F z i))
    (hG : ∀ i, Measurable (fun z => G z i)) :
    Measurable (fun z => ∑ x, F z x * G z x) := by
  have h : ∀ x : ι, Measurable (fun z => F z x * G z x) :=
    fun x => (hF x).mul (hG x)
  exact Finset.measurable_sum Finset.univ fun x _ => h x

public theorem ALProductSmall : Parisi.ALProductSmallStatement := by
  intro d L F G hF hG
  unfold Parisi.alVecBound at hF hG
  obtain ⟨hFm, C₁, hC₁, hFb⟩ := hF
  obtain ⟨hGm, C₂, hC₂, hGb⟩ := hG
  unfold Parisi.alSmall
  refine ⟨?_, C₁ + C₂, add_pos hC₁ hC₂, fun z => ?_⟩
  · unfold Parisi.Spatial.ip
    exact measurable_sum_mul F G hFm hGm
  · have h1 := abs_sum_mul_le (F z) (G z)
    have h2 := hFb z
    have h3 := hGb z
    unfold Parisi.Spatial.sizeSq at h2 h3
    unfold Parisi.Spatial.ip
    calc |∑ x, F z x * G z x|
        ≤ (∑ x, F z x ^ 2) + ∑ x, G z x ^ 2 := h1
      _ ≤ C₁ * (1 + ‖z‖) ^ 2 + C₂ * (1 + ‖z‖) ^ 2 := by linarith
      _ = (C₁ + C₂) * (1 + ‖z‖) ^ 2 := by ring

end Parisi.AuxLevel.Proofs
