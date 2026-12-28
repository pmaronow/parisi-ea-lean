module
public import Parisi.AuxPath.Statements.IPLog

namespace Parisi.AuxPath.Proofs

open MeasureTheory

private lemma spinRef_singleton_toReal (d : Parisi.Dim) (L : Parisi.Side)
    (σ : Parisi.AuxPath.IP.Spins d L) :
    ((Parisi.AuxPath.IP.spinRef d L).toMeasure {σ}).toReal =
      (Fintype.card (Parisi.AuxPath.IP.Spins d L) : ℝ)⁻¹ := by
  have hsum : ∑ _y : Parisi.AuxPath.IP.Spins d L, Real.exp 0 =
      (Fintype.card (Parisi.AuxPath.IP.Spins d L) : ℝ) := by
    simp [Finset.sum_const, Finset.card_univ]
  have hnn : (0 : ℝ) ≤ Real.exp 0 / ∑ _y : Parisi.AuxPath.IP.Spins d L, Real.exp 0 :=
    div_nonneg (Real.exp_pos 0).le (Finset.sum_nonneg fun _ _ => (Real.exp_pos 0).le)
  unfold Parisi.AuxPath.IP.spinRef
  unfold Parisi.boltzmann
  rw [Measure.coe_toProbabilityMeasure]
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton σ)]
  rw [PMF.ofFintype_apply]
  simp only [Real.exp_zero] at hsum hnn ⊢
  rw [hsum, ENNReal.toReal_ofReal (by positivity), one_div]

private lemma spinRef_integral_fixed (d : Parisi.Dim) (L : Parisi.Side)
    (H : Parisi.AuxPath.IP.Energy d L) (x : Parisi.Spatial.Vec d L) :
    (∫ σ, Real.exp (Parisi.AuxPath.IP.fixed H x σ)
        ∂(Parisi.AuxPath.IP.spinRef d L).toMeasure) =
      ∑ σ : Parisi.AuxPath.IP.Spins d L,
        (Fintype.card (Parisi.AuxPath.IP.Spins d L) : ℝ)⁻¹ *
          Real.exp (Parisi.AuxPath.IP.fixed H x σ) := by
  rw [integral_fintype]
  · refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Measure.real, spinRef_singleton_toReal, smul_eq_mul]
  · exact Integrable.of_finite

public theorem auxPathIPUniform : Parisi.auxPathIPUniformStatement := by
  intro d L H x
  have hc : (0 : ℝ) < (Fintype.card (Parisi.AuxPath.IP.Spins d L) : ℝ) := by
    exact_mod_cast Fintype.card_pos
  rw [spinRef_integral_fixed]
  unfold Parisi.partition
  refine Finset.sum_congr rfl fun σ _ => ?_
  unfold Parisi.AuxPath.IP.fixed
  rw [Real.exp_add, Real.exp_log hc, ← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul]

end Parisi.AuxPath.Proofs
