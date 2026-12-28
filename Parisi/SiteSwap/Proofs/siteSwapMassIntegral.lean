module
public import Parisi.SiteSwap.Statements.Score

namespace Parisi.SiteSwap.Proofs

open MeasureTheory

private theorem integrable_inner {X : Type} [MeasurableSpace X] {μ : Measure X}
    {W : ℕ → ℕ → X → ℝ} (hW : ∀ a b, Integrable (W a b) μ) (b : ℕ) :
    Integrable (fun σ => ∑ a ∈ Finset.range b, W a b σ) μ :=
  integrable_finsetSum (Finset.range b) (fun a _ => hW a b)

private theorem integrable_outer {X : Type} [MeasurableSpace X] {μ : Measure X}
    {W : ℕ → ℕ → X → ℝ} (hW : ∀ a b, Integrable (W a b) μ) :
    Integrable (fun σ => ∑ b ∈ Finset.range 4, ∑ a ∈ Finset.range b, W a b σ) μ :=
  integrable_finsetSum (Finset.range 4) (fun b _ => integrable_inner hW b)

private theorem mass_integrable {X : Type} [MeasurableSpace X] {μ : Measure X}
    {W : ℕ → ℕ → X → ℝ} (hW : ∀ a b, Integrable (W a b) μ) :
    Integrable (fun σ => Parisi.siteSwapMass (fun a b => W a b σ)) μ := by
  have hA := integrable_outer hW
  have hB : Integrable (fun σ => ∑ a ∈ Finset.range 4, W a 4 σ) μ :=
    integrable_finsetSum (Finset.range 4) (fun a _ => hW a 4)
  have hC : Integrable (fun σ => W 4 (4 + 1) σ) μ := hW 4 (4 + 1)
  simp only [Parisi.siteSwapMass]
  exact (hA.add (hB.const_mul _)).add (hC.const_mul _)

private theorem mass_integral {X : Type} [MeasurableSpace X] {μ : Measure X}
    {W : ℕ → ℕ → X → ℝ} (hW : ∀ a b, Integrable (W a b) μ) :
    (∫ σ, Parisi.siteSwapMass (fun a b => W a b σ) ∂μ) =
      Parisi.siteSwapMass (fun a b => ∫ σ, W a b σ ∂μ) := by
  have hA := integrable_outer hW
  have hB : Integrable (fun σ => ∑ a ∈ Finset.range 4, W a 4 σ) μ :=
    integrable_finsetSum (Finset.range 4) (fun a _ => hW a 4)
  have hC : Integrable (fun σ => W 4 (4 + 1) σ) μ := hW 4 (4 + 1)
  have hAB : Integrable (fun σ => (∑ b ∈ Finset.range 4, ∑ a ∈ Finset.range b, W a b σ)
      + ((4 : ℕ) : ℝ) * ∑ a ∈ Finset.range 4, W a 4 σ) μ :=
    hA.add (hB.const_mul _)
  have hAint : (∫ σ, ∑ b ∈ Finset.range 4, ∑ a ∈ Finset.range b, W a b σ ∂μ) =
      ∑ b ∈ Finset.range 4, ∑ a ∈ Finset.range b, ∫ σ, W a b σ ∂μ := by
    rw [integral_finsetSum (Finset.range 4) (fun b _ => integrable_inner hW b)]
    exact Finset.sum_congr rfl
      (fun b _ => integral_finsetSum (Finset.range b) (fun a _ => hW a b))
  have hBint : (∫ σ, ∑ a ∈ Finset.range 4, W a 4 σ ∂μ) =
      ∑ a ∈ Finset.range 4, ∫ σ, W a 4 σ ∂μ :=
    integral_finsetSum (Finset.range 4) (fun a _ => hW a 4)
  simp only [Parisi.siteSwapMass]
  rw [integral_add hAB (hC.const_mul _), integral_add hA (hB.const_mul _),
    integral_const_mul, integral_const_mul, hAint, hBint]

public theorem siteSwapMassIntegral : Parisi.siteSwapMassIntegralStatement := by
  unfold Parisi.siteSwapMassIntegralStatement
  intro X _ μ W hW
  exact ⟨mass_integrable hW, mass_integral hW⟩

end Parisi.SiteSwap.Proofs
