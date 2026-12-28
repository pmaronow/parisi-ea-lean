module
public import Parisi.SingleTransfer.Statements.Orbit

namespace Parisi.SingleTransfer.Proofs

open MeasureTheory

private lemma measurable_gaugeNoise_st {V : Type} (σ : Parisi.Spin V) :
    Measurable (fun z : Parisi.Noise V => Parisi.Local.gaugeNoise σ z) := by
  unfold Parisi.Local.gaugeNoise
  exact Measurable.of_eval (fun j => by fun_prop)

private lemma isProbability_mu_st (d : Parisi.Dim) (L : Parisi.Side) :
    IsProbabilityMeasure (Parisi.ST.μ d L) := by
  unfold Parisi.ST.μ
  infer_instance

private lemma integrable_bdd_st {d : Parisi.Dim} {L : Parisi.Side} {g : Parisi.ST.W d L → ℝ}
    (hg : Measurable g) {C : ℝ} (hC : ∀ w, |g w| ≤ C) :
    Integrable g (Parisi.ST.μ d L) := by
  have := isProbability_mu_st d L
  refine Integrable.of_bound hg.aestronglyMeasurable C (ae_of_all _ fun w => ?_)
  simpa [Real.norm_eq_abs] using hC w

private lemma map_gauge_st (hG : Parisi.Contracts.GaugeStatement) (d : Parisi.Dim)
    (L : Parisi.Side) (τ : Parisi.Spin (Parisi.Torus d L)) :
    Measure.map (Parisi.Local.gaugeNoise τ) (Parisi.ST.μ d L) = Parisi.ST.μ d L := by
  unfold Parisi.Contracts.GaugeStatement at hG
  have h := (hG (Parisi.Torus d L) 0).1 τ
  exact congrArg ProbabilityMeasure.toMeasure h

private lemma integral_gauge_term_st (hG : Parisi.Contracts.GaugeStatement) {d : Parisi.Dim}
    {L : Parisi.Side} {b : Parisi.ST.W d L → ℝ} (hb : Measurable b)
    (τ : Parisi.Spin (Parisi.Torus d L)) :
    ∫ w, b (Parisi.Local.gaugeNoise τ w) ∂(Parisi.ST.μ d L) = ∫ w, b w ∂(Parisi.ST.μ d L) := by
  have h1 : ∫ y, b y ∂(Measure.map (Parisi.Local.gaugeNoise τ) (Parisi.ST.μ d L)) =
      ∫ x, b (Parisi.Local.gaugeNoise τ x) ∂(Parisi.ST.μ d L) :=
    integral_map (measurable_gaugeNoise_st τ).aemeasurable hb.aestronglyMeasurable
  rw [map_gauge_st hG d L τ] at h1
  exact h1.symm

public theorem StGaugeIntegral : Parisi.StGaugeIntegralStatement := by
  intro hG d L b hb
  obtain ⟨hmeas, B, hB⟩ := hb
  have : Nonempty (Parisi.Spin (Parisi.Torus d L)) := ⟨fun _ => true⟩
  have hc : Fintype.card (Parisi.Spin (Parisi.Torus d L)) ≠ 0 := Fintype.card_ne_zero
  have hN : (Fintype.card (Parisi.Spin (Parisi.Torus d L)) : ℝ) ≠ 0 := by
    exact_mod_cast hc
  have hint : ∀ τ : Parisi.Spin (Parisi.Torus d L),
      Integrable (fun w => b (Parisi.Local.gaugeNoise τ w)) (Parisi.ST.μ d L) := fun τ =>
    integrable_bdd_st (hmeas.comp (measurable_gaugeNoise_st τ))
      (fun w => hB (Parisi.Local.gaugeNoise τ w))
  have key : ∀ w, Parisi.ST.gaugeB b w =
      (∑ τ, b (Parisi.Local.gaugeNoise τ w)) /
        (Fintype.card (Parisi.Spin (Parisi.Torus d L)) : ℝ) :=
    fun w => rfl
  calc ∫ w, Parisi.ST.gaugeB b w ∂(Parisi.ST.μ d L)
      = ∫ w, (∑ τ, b (Parisi.Local.gaugeNoise τ w)) /
          (Fintype.card (Parisi.Spin (Parisi.Torus d L)) : ℝ) ∂(Parisi.ST.μ d L) := by
        simp only [key]
    _ = (∫ w, ∑ τ, b (Parisi.Local.gaugeNoise τ w) ∂(Parisi.ST.μ d L)) /
          (Fintype.card (Parisi.Spin (Parisi.Torus d L)) : ℝ) :=
        integral_div _ _
    _ = (∑ τ, ∫ w, b (Parisi.Local.gaugeNoise τ w) ∂(Parisi.ST.μ d L)) /
          (Fintype.card (Parisi.Spin (Parisi.Torus d L)) : ℝ) := by
        rw [integral_finsetSum Finset.univ (fun τ _ => hint τ)]
    _ = (∑ _τ : Parisi.Spin (Parisi.Torus d L), ∫ w, b w ∂(Parisi.ST.μ d L)) /
          (Fintype.card (Parisi.Spin (Parisi.Torus d L)) : ℝ) := by
        congr 1
        exact Finset.sum_congr rfl (fun τ _ => integral_gauge_term_st hG hmeas τ)
    _ = (Fintype.card (Parisi.Spin (Parisi.Torus d L)) : ℝ) *
          (∫ w, b w ∂(Parisi.ST.μ d L)) /
          (Fintype.card (Parisi.Spin (Parisi.Torus d L)) : ℝ) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ = ∫ w, b w ∂(Parisi.ST.μ d L) := mul_div_cancel_left₀ _ hN

end Parisi.SingleTransfer.Proofs
