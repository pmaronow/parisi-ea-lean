module
public import Parisi.PinSeries.Statements.Limit

namespace Parisi.PinSeries.Proofs

open MeasureTheory Filter Topology

private lemma psFatou_nonneg_ae {X : Type} [MeasurableSpace X] {μ : Measure X}
    {f : ℕ → X → ℝ} {g : X → ℝ} (hnn : ∀ r x, 0 ≤ f r x)
    (hlim : ∀ᵐ x ∂μ, Tendsto (fun r => f r x) atTop (𝓝 (g x))) :
    0 ≤ᵐ[μ] g := by
  filter_upwards [hlim] with x hx
  exact ge_of_tendsto hx (Eventually.of_forall fun r => hnn r x)

private lemma psFatou_aesm {X : Type} [MeasurableSpace X] {μ : Measure X}
    {f : ℕ → X → ℝ} {g : X → ℝ} (hint : ∀ r, Integrable (f r) μ)
    (hlim : ∀ᵐ x ∂μ, Tendsto (fun r => f r x) atTop (𝓝 (g x))) :
    AEStronglyMeasurable g μ :=
  aestronglyMeasurable_of_tendsto_ae atTop (fun r => (hint r).aestronglyMeasurable) hlim

private lemma psFatou_lintegral_le {X : Type} [MeasurableSpace X] {μ : Measure X}
    {f : ℕ → X → ℝ} {g : X → ℝ} {a : ℕ → ℝ} {b : ℝ} (hint : ∀ r, Integrable (f r) μ)
    (hnn : ∀ r x, 0 ≤ f r x)
    (hlim : ∀ᵐ x ∂μ, Tendsto (fun r => f r x) atTop (𝓝 (g x)))
    (hbound : ∀ r, (∫ x, f r x ∂μ) ≤ a r) (ha : Tendsto a atTop (𝓝 b)) :
    ∫⁻ x, ENNReal.ofReal (g x) ∂μ ≤ ENNReal.ofReal b := by
  have hae : ∀ᵐ x ∂μ, ENNReal.ofReal (g x)
      = liminf (fun r => ENNReal.ofReal (f r x)) atTop := by
    filter_upwards [hlim] with x hx
    exact (ENNReal.tendsto_ofReal hx).liminf_eq.symm
  have h1 : ∫⁻ x, ENNReal.ofReal (g x) ∂μ
      ≤ liminf (fun r => ∫⁻ x, ENNReal.ofReal (f r x) ∂μ) atTop := by
    rw [lintegral_congr_ae hae]
    exact lintegral_liminf_le' fun r => (hint r).aemeasurable.ennreal_ofReal
  have h2 : liminf (fun r => ∫⁻ x, ENNReal.ofReal (f r x) ∂μ) atTop
      ≤ liminf (fun r => ENNReal.ofReal (a r)) atTop := by
    refine Filter.liminf_le_liminf ?_ (by isBoundedDefault) (by isBoundedDefault)
    filter_upwards with r
    rw [← ofReal_integral_eq_lintegral_ofReal (hint r) (Eventually.of_forall fun x => hnn r x)]
    exact ENNReal.ofReal_le_ofReal (hbound r)
  have h3 : liminf (fun r => ENNReal.ofReal (a r)) atTop = ENNReal.ofReal b :=
    (ENNReal.tendsto_ofReal ha).liminf_eq
  exact h1.trans (h2.trans_eq h3)

public theorem PsFatou : Parisi.PsFatouStatement := by
  intro X _ μ f g a b hint hnn hlim hbound ha
  have hg0 : 0 ≤ᵐ[μ] g := psFatou_nonneg_ae hnn hlim
  have hgm : AEStronglyMeasurable g μ := psFatou_aesm hint hlim
  have hle : ∫⁻ x, ENNReal.ofReal (g x) ∂μ ≤ ENNReal.ofReal b :=
    psFatou_lintegral_le hint hnn hlim hbound ha
  have hb : 0 ≤ b :=
    ge_of_tendsto ha (Eventually.of_forall fun r =>
      le_trans (integral_nonneg fun x => hnn r x) (hbound r))
  have hfin : HasFiniteIntegral g μ :=
    (hasFiniteIntegral_iff_ofReal hg0).2 (lt_of_le_of_lt hle ENNReal.ofReal_lt_top)
  refine ⟨⟨hgm, hfin⟩, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae hg0 hgm]
  exact ENNReal.toReal_le_of_le_ofReal hb hle

end Parisi.PinSeries.Proofs
