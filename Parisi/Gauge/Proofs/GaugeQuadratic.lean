module
public import Parisi.Gauge.Statements.Curvature

namespace Parisi.Gauge.Proofs

private lemma sum_basis_smul (n : ℕ) (u : Fin n → ℝ) :
    ∑ i, u i • (Pi.single i 1 : Fin n → ℝ) = u := by
  funext k
  simp [Finset.sum_apply, Pi.single_apply]

private lemma expand_first {n : ℕ} (B : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) →L[ℝ] ℝ)
    (v w : Fin n → ℝ) :
    B v w = ∑ j, v j * B (Pi.single j 1) w := by
  conv_lhs => rw [← sum_basis_smul n v]
  simp only [map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul]

private lemma expand_second {n : ℕ} (L : (Fin n → ℝ) →L[ℝ] ℝ) (v : Fin n → ℝ) :
    L v = ∑ i, v i * L (Pi.single i 1) := by
  conv_lhs => rw [← sum_basis_smul n v]
  simp only [map_sum, map_smul, smul_eq_mul]

public theorem GaugeQuadratic : Parisi.GaugeQuadraticStatement := by
  intro n B A hA u

  have h1 : B u u = ∑ j, u j * ∑ i, u i * B (Pi.single j 1) (Pi.single i 1) := by
    rw [expand_first B u u]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [expand_second (B (Pi.single j 1)) u]
  rw [h1]

  have h2 : dotProduct u (A.mulVec u) = ∑ i, u i * ∑ j, A i j * u j := by
    simp only [Matrix.mulVec, dotProduct]
  rw [h2]
  simp only [hA, Finset.mul_sum]

  refine Finset.sum_comm.trans ?_
  refine Finset.sum_congr rfl fun i _ => ?_
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

end Parisi.Gauge.Proofs
