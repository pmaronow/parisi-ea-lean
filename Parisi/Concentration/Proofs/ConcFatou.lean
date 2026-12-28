module
public import Parisi.Concentration.Statements.Tails

namespace Parisi.Concentration.Proofs

open MeasureTheory Filter Topology
open scoped ENNReal

private theorem concFatou_core {X : Type} [MeasurableSpace X] (μ : Measure X)
    (G : ℕ → X → ℝ) (H : X → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (hG0 : ∀ k x, 0 ≤ G k x) (hGi : ∀ k, Integrable (G k) μ)
    (hbd : ∀ k, ∫ x, G k x ∂μ ≤ C)
    (hlim : ∀ x, Tendsto (fun k => G k x) atTop (𝓝 (H x))) :
    Integrable H μ ∧ ∫ x, H x ∂μ ≤ C := by
  have hGae : ∀ k, AEStronglyMeasurable (G k) μ := fun k => (hGi k).aestronglyMeasurable
  have hlimae : ∀ᵐ x ∂μ, Tendsto (fun k => G k x) atTop (𝓝 (H x)) :=
    Eventually.of_forall hlim
  have hHm : AEStronglyMeasurable H μ :=
    aestronglyMeasurable_of_tendsto_ae atTop hGae hlimae
  have hH0 : ∀ x, 0 ≤ H x := fun x =>
    ge_of_tendsto (hlim x) (Eventually.of_forall fun k => hG0 k x)
  have hH0ae : 0 ≤ᵐ[μ] H := Eventually.of_forall hH0
  have hGl : ∀ k, AEMeasurable (fun x => ENNReal.ofReal (G k x)) μ :=
    fun k => (hGae k).aemeasurable.ennreal_ofReal
  have hint : ∀ k, ∫⁻ x, ENNReal.ofReal (G k x) ∂μ ≤ ENNReal.ofReal C := by
    intro k
    rw [← ofReal_integral_eq_lintegral_ofReal (hGi k) (Eventually.of_forall (hG0 k))]
    exact ENNReal.ofReal_le_ofReal (hbd k)
  have h1 : ∫⁻ x, liminf (fun k => ENNReal.ofReal (G k x)) atTop ∂μ ≤
      liminf (fun k => ∫⁻ x, ENNReal.ofReal (G k x) ∂μ) atTop :=
    lintegral_liminf_le' hGl
  have h2 : ∀ x, liminf (fun k => ENNReal.ofReal (G k x)) atTop = ENNReal.ofReal (H x) :=
    fun x => (ENNReal.tendsto_ofReal (hlim x)).liminf_eq
  have h3 : liminf (fun k => ∫⁻ x, ENNReal.ofReal (G k x) ∂μ) atTop ≤ ENNReal.ofReal C :=
    liminf_le_of_frequently_le' (Frequently.of_forall hint)
  have h4 : ∫⁻ x, ENNReal.ofReal (H x) ∂μ =
      ∫⁻ x, liminf (fun k => ENNReal.ofReal (G k x)) atTop ∂μ :=
    lintegral_congr fun x => (h2 x).symm
  have hfat : ∫⁻ x, ENNReal.ofReal (H x) ∂μ ≤ ENNReal.ofReal C := by
    rw [h4]
    exact h1.trans h3
  have hfin : ∫⁻ x, ENNReal.ofReal (H x) ∂μ ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hfat
  refine ⟨(lintegral_ofReal_ne_top_iff_integrable hHm hH0ae).mp hfin, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae hH0ae hHm]
  exact ENNReal.toReal_le_of_le_ofReal hC hfat

public theorem ConcFatou : Parisi.ConcFatouStatement := by
  intro X _ P G H C hC hG0 hGi hlim
  exact concFatou_core P.toMeasure G H C hC hG0 (fun k => (hGi k).1) (fun k => (hGi k).2) hlim

end Parisi.Concentration.Proofs
