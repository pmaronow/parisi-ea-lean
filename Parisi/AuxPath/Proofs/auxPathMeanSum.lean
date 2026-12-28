module
public import Parisi.AuxPath.Statements.Aggregate

namespace Parisi.AuxPath.Proofs

open Parisi

private lemma weighted_term_integrable (p : Parameters) (d : Dim) (L : Side)
    (hexp : Parisi.AuxPath.expInt p d L) {F : Parisi.AuxPath.Obs d L}
    (hF : Parisi.AuxPath.boundedObs F) (σ : Spin (Torus d L)) :
    MeasureTheory.Integrable (fun z : Parisi.Spatial.Inputs d L → ℝ =>
        Real.exp (Parisi.Spatial.pathLog p 1 z σ) * F z σ)
      (Parisi.iid (Parisi.Spatial.Inputs d L)).toMeasure := by
  unfold Parisi.AuxPath.boundedObs at hF
  obtain ⟨hm, C, hC⟩ := hF
  have hw : MeasureTheory.Integrable (fun z : Parisi.Spatial.Inputs d L → ℝ =>
      C * Real.exp (Parisi.Spatial.pathLog p 1 z σ))
      (Parisi.iid (Parisi.Spatial.Inputs d L)).toMeasure :=
    (hexp σ).const_mul C
  refine hw.mono' ?_ (MeasureTheory.ae_of_all _ fun z => ?_)
  · exact (hexp σ).aestronglyMeasurable.mul (hm σ).aestronglyMeasurable
  · have h0 : 0 < Real.exp (Parisi.Spatial.pathLog p 1 z σ) := Real.exp_pos _
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos h0, mul_comm C]
    exact mul_le_mul_of_nonneg_left (hC z σ) h0.le

private lemma regroup_spins {d : Dim} {L : Side} {I : Type} [Fintype I]
    (w : Spin (Torus d L) → ℝ) (a : I → ℝ) (G : I → Spin (Torus d L) → ℝ) :
    ∑ σ, w σ * ∑ i, a i * G i σ = ∑ i, a i * ∑ σ, w σ * G i σ := by
  simp only [Finset.mul_sum]
  refine (Finset.sum_comm).trans (Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun σ _ => ?_)))
  ring

public theorem auxPathMeanSum : Parisi.auxPathMeanSumStatement := by
  unfold Parisi.auxPathMeanSumStatement
  intro p d L hexp
  unfold Parisi.AuxPath.linearMean
  intro I hI a F hF
  have key : ∀ z : Parisi.Spatial.Inputs d L → ℝ,
      ∑ σ, Real.exp (Parisi.Spatial.pathLog p 1 z σ) * ∑ i, a i * F i z σ
        = ∑ i, a i * ∑ σ, Real.exp (Parisi.Spatial.pathLog p 1 z σ) * F i z σ :=
    fun z => regroup_spins (fun σ => Real.exp (Parisi.Spatial.pathLog p 1 z σ)) a
      (fun i σ => F i z σ)
  have hint : ∀ i : I, MeasureTheory.Integrable (fun z : Parisi.Spatial.Inputs d L → ℝ =>
      a i * ∑ σ, Real.exp (Parisi.Spatial.pathLog p 1 z σ) * F i z σ)
      (Parisi.iid (Parisi.Spatial.Inputs d L)).toMeasure := by
    intro i
    exact (MeasureTheory.integrable_finsetSum _
      (fun σ _ => weighted_term_integrable p d L hexp (hF i) σ)).const_mul (a i)
  unfold Parisi.Spatial.pathMean
  calc (∫ z, ∑ σ, Real.exp (Parisi.Spatial.pathLog p 1 z σ) * ∑ i, a i * F i z σ
          ∂(Parisi.iid (Parisi.Spatial.Inputs d L)).toMeasure)
      = ∫ z, ∑ i, a i * ∑ σ, Real.exp (Parisi.Spatial.pathLog p 1 z σ) * F i z σ
          ∂(Parisi.iid (Parisi.Spatial.Inputs d L)).toMeasure :=
        MeasureTheory.integral_congr_ae (MeasureTheory.ae_of_all _ key)
    _ = ∑ i, ∫ z, a i * ∑ σ, Real.exp (Parisi.Spatial.pathLog p 1 z σ) * F i z σ
          ∂(Parisi.iid (Parisi.Spatial.Inputs d L)).toMeasure :=
        MeasureTheory.integral_finsetSum _ (fun i _ => hint i)
    _ = ∑ i, a i * ∫ z, ∑ σ, Real.exp (Parisi.Spatial.pathLog p 1 z σ) * F i z σ
          ∂(Parisi.iid (Parisi.Spatial.Inputs d L)).toMeasure :=
        Finset.sum_congr rfl (fun i _ => MeasureTheory.integral_const_mul _ _)

end Parisi.AuxPath.Proofs
