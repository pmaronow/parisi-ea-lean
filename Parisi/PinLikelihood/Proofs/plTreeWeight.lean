module
public import Parisi.PinLikelihood.Statements.Factor

namespace Parisi.PinLikelihood.Proofs

open MeasureTheory

private lemma weight_generic {Ω T : Type} [MeasurableSpace Ω] [MeasurableSpace T]
    (μ : Measure Ω) (ν : Measure T) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (F : Ω × T → ℝ) (D : Ω → ℝ) (hF : Measurable F) (hFb : ∀ ω, |F ω| ≤ 1)
    (hD : Integrable D μ) :
    Integrable (fun ω : Ω × T => D ω.1 * F ω) (μ.prod ν) ∧
      (∫ ω, D ω.1 * F ω ∂(μ.prod ν)) = ∫ z, D z * (∫ τ, F (z, τ) ∂ν) ∂μ := by
  have hD2 : Integrable (fun ω : Ω × T => D ω.1) (μ.prod ν) := hD.comp_fst ν
  have hFm : AEStronglyMeasurable F (μ.prod ν) := hF.aestronglyMeasurable
  have hbd : ∀ ω, ‖F ω‖ ≤ 1 := fun ω => by
    rw [Real.norm_eq_abs]
    exact hFb ω
  have hint : Integrable (fun ω : Ω × T => D ω.1 * F ω) (μ.prod ν) :=
    hD2.mul_bdd hFm (ae_of_all _ hbd)
  refine ⟨hint, ?_⟩
  rw [integral_prod _ hint]
  apply integral_congr_ae
  refine ae_of_all _ fun z => ?_
  show ∫ τ, D z * F (z, τ) ∂ν = D z * ∫ τ, F (z, τ) ∂ν
  exact integral_const_mul (D z) (fun τ => F (z, τ))

private lemma treeLaw_isProb (d : Parisi.Dim) (L : Parisi.Side) :
    IsProbabilityMeasure (Parisi.Spatial.treeLaw d L) := by
  unfold Parisi.Spatial.treeLaw Parisi.Cascade.markedLaw
  infer_instance

public theorem plTreeWeight : Parisi.plTreeWeightStatement := by
  unfold Parisi.plTreeWeightStatement
  intro d L F D hF hFb hD
  have hν : IsProbabilityMeasure (Parisi.Spatial.treeLaw d L) := treeLaw_isProb d L
  have hμ : IsProbabilityMeasure (Parisi.iid (Parisi.Features (Parisi.Torus d L))).toMeasure :=
    inferInstance
  obtain ⟨h1, h2⟩ := weight_generic (Parisi.iid (Parisi.Features (Parisi.Torus d L))).toMeasure
    (Parisi.Spatial.treeLaw d L) F D hF hFb hD
  unfold Parisi.Spatial.ambient Parisi.plAverage
  exact ⟨h1, h2⟩

end Parisi.PinLikelihood.Proofs
