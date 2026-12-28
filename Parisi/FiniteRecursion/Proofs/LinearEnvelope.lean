module
public import Parisi.FiniteRecursion.Statements.Mark

namespace Parisi.FiniteRecursion.Proofs

private theorem tilt_fun_eq {r : ℕ} (d : Fin r → ℝ) (c : ℝ) :
    Parisi.FiniteRecursion.tilt d c = fun y => ∑ i, c * Real.sqrt (d i) * y i := by
  funext y
  unfold Parisi.FiniteRecursion.tilt Parisi.FiniteRecursion.linear
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

private theorem tilt_measurable {r : ℕ} (d : Fin r → ℝ) (c : ℝ) :
    Measurable (Parisi.FiniteRecursion.tilt d c) := by
  rw [tilt_fun_eq]
  have hcont : Continuous fun y : Fin r → ℝ => ∑ i, c * Real.sqrt (d i) * y i := by
    fun_prop
  exact hcont.measurable

private theorem tilt_bound {r : ℕ} (d : Fin r → ℝ) (c : ℝ) (y : Fin r → ℝ) :
    |Parisi.FiniteRecursion.tilt d c y| ≤ 0 + ∑ i, |c * Real.sqrt (d i) * y i| := by
  rw [tilt_fun_eq, zero_add]
  dsimp only
  exact Finset.abs_sum_le_sum_abs _ _

public theorem LinearEnvelope : Parisi.FiniteRecursion.LinearEnvelopeStatement := by
  unfold Parisi.FiniteRecursion.LinearEnvelopeStatement
  intro hN r d c
  unfold Parisi.Cascade.MarkEnvelope
  refine ⟨tilt_measurable d c, 0, fun i y => |c * Real.sqrt (d i) * y|,
    fun i => ⟨?_, ?_, ?_⟩, ?_⟩
  · exact (continuous_const.mul continuous_id).abs.measurable
  · intro y
    exact abs_nonneg _
  · exact (hN (c * Real.sqrt (d i))).2.2
  · intro y
    exact tilt_bound d c y

end Parisi.FiniteRecursion.Proofs
