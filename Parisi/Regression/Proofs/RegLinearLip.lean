module
public import Parisi.Regression.Statements.Fluctuation

namespace Parisi.Regression.Proofs

private lemma linMeasurable_aux {I : Type} [Fintype I] (u : I → ℝ) :
    Measurable (Parisi.Local.lin u) := by
  unfold Parisi.Local.lin
  exact Finset.measurable_sum Finset.univ fun i _ =>
    (measurable_const.mul (measurable_pi_apply i))

private lemma linLip_aux {I : Type} [Fintype I] (u : I → ℝ) :
    Parisi.Local.lip (Real.sqrt (Parisi.Local.sqNorm u)) (Parisi.Local.lin u) := by
  unfold Parisi.Local.lip
  intro x y
  have hnn : 0 ≤ Parisi.Local.sqNorm u :=
    Finset.sum_nonneg fun i _ => sq_nonneg (u i)
  have hsub : Parisi.Local.lin u x - Parisi.Local.lin u y
      = ∑ i, u i * (x i - y i) := by
    unfold Parisi.Local.lin
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => (mul_sub (u i) (x i) (y i)).symm
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u (fun i => x i - y i)
  rw [Real.sq_sqrt hnn, hsub]
  unfold Parisi.Local.sqNorm
  simpa [Pi.sub_apply] using hcs

public theorem RegLinearLip : Parisi.RegLinearLipStatement := by
  intro I _ u
  exact ⟨linMeasurable_aux u, linLip_aux u⟩

end Parisi.Regression.Proofs
