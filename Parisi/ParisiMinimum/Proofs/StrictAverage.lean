module
public import Parisi.ParisiMinimum.Statements.Convexity

namespace Parisi.ParisiMinimum.Proofs

open MeasureTheory ProbabilityTheory

private lemma integral_lt_of_pointwise_lt {G : Measure ℝ} [IsProbabilityMeasure G]
    {f g : ℝ → ℝ} (hf : Integrable f G) (hg : Integrable g G)
    (hpt : ∀ h, g h < f h) :
    ∫ h, g h ∂G < ∫ h, f h ∂G := by
  have hD : Integrable (fun h => f h - g h) G := hf.sub hg
  have hnonneg : (0 : ℝ → ℝ) ≤ fun h => f h - g h := fun h => (sub_pos.mpr (hpt h)).le
  have hsupp : Function.support (fun h => f h - g h) = Set.univ :=
    Set.eq_univ_of_forall fun h => (sub_pos.mpr (hpt h)).ne'
  have hint : 0 < ∫ h, (f h - g h) ∂G := by
    rw [integral_pos_iff_support_of_nonneg hnonneg hD, hsupp, measure_univ]
    exact one_pos
  rw [integral_sub hf hg] at hint
  exact sub_pos.mp hint

public theorem StrictAverage : Parisi.ParisiMinimum.StrictAverageStatement := by
  intro hstrict hrec p μ ν hne θ hθ
  have hi : ∀ η : Parisi.OrderLaw,
      Integrable (Parisi.phi p η) (gaussianReal 0 p.γ.toNNReal) :=
    fun η => (hrec p).2.2 η
  have hf : Integrable
      (fun h => (1 - θ.val) * Parisi.phi p μ h + θ.val * Parisi.phi p ν h)
      (gaussianReal 0 p.γ.toNNReal) :=
    ((hi μ).const_mul (1 - θ.val)).add ((hi ν).const_mul θ.val)
  have hg : Integrable (Parisi.phi p (Parisi.Cascade.mix μ ν θ))
      (gaussianReal 0 p.γ.toNNReal) :=
    hi (Parisi.Cascade.mix μ ν θ)
  have hpt : ∀ h, Parisi.phi p (Parisi.Cascade.mix μ ν θ) h <
      (1 - θ.val) * Parisi.phi p μ h + θ.val * Parisi.phi p ν h :=
    fun h => hstrict p μ ν hne θ hθ h
  have key : ∫ h, Parisi.phi p (Parisi.Cascade.mix μ ν θ) h ∂gaussianReal 0 p.γ.toNNReal <
      ∫ h, ((1 - θ.val) * Parisi.phi p μ h + θ.val * Parisi.phi p ν h)
        ∂gaussianReal 0 p.γ.toNNReal :=
    integral_lt_of_pointwise_lt hf hg hpt
  have hμ := hi μ
  have hν := hi ν
  rw [integral_add (hμ.const_mul (1 - θ.val)) (hν.const_mul θ.val),
    integral_const_mul, integral_const_mul] at key
  exact key

end Parisi.ParisiMinimum.Proofs
