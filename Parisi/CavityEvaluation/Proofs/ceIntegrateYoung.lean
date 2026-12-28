module
public import Parisi.CavityEvaluation.Statements.Sample

namespace Parisi.CavityEvaluation.Proofs

open MeasureTheory

private lemma rhs_integral {X : Type} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    (n : ℕ) (d B : X → ℝ) (b : ℝ)
    (hd : Integrable (fun x => d x ^ 2) μ) (hB : Integrable B μ)
    (hB_int : (∫ x, B x ∂μ) = b) :
    (∫ x, ((n : ℝ) * d x ^ 2 + (B x + b) / 2) ∂μ) = (n : ℝ) * (∫ x, d x ^ 2 ∂μ) + b := by
  have h1 : Integrable (fun x => (n : ℝ) * d x ^ 2) μ := hd.const_mul _
  have hBb : Integrable (fun x => B x + b) μ := hB.add (integrable_const b)
  have h2 : Integrable (fun x => (B x + b) / 2) μ := hBb.div_const 2
  rw [integral_add h1 h2]
  have h3 : (∫ x, (n : ℝ) * d x ^ 2 ∂μ) = (n : ℝ) * (∫ x, d x ^ 2 ∂μ) := integral_const_mul _ _
  have h4 : (∫ x, (B x + b) / 2 ∂μ) = ((∫ x, B x ∂μ) + b) / 2 := by
    rw [integral_div, integral_add hB (integrable_const b)]
    simp
  rw [h3, h4, hB_int]
  ring

public theorem ceIntegrateYoung : Parisi.ceIntegrateYoungStatement := by
  intro X _ μ _ n hn F d B z b hF hd hB hdb hB_int hpt
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hsqrt : 0 < Real.sqrt n := Real.sqrt_pos.mpr hnpos
  have hz : Integrable (fun _ : X => z) μ := integrable_const z
  have hFz : Integrable (fun x => F x - z) μ := hF.sub hz
  have habs : Integrable (fun x => |F x - z|) μ := hFz.abs
  refine ⟨habs, ?_⟩
  have hRHS_int : Integrable (fun x => (n : ℝ) * d x ^ 2 + (B x + b) / 2) μ :=
    (hd.const_mul _).add ((hB.add (integrable_const b)).div_const 2)
  have hmono : (∫ x, Real.sqrt n * |F x - z| ∂μ) ≤
      ∫ x, ((n : ℝ) * d x ^ 2 + (B x + b) / 2) ∂μ :=
    integral_mono (habs.const_mul _) hRHS_int (fun x => hpt x)
  rw [integral_const_mul, rhs_integral μ n d B b hd hB hB_int] at hmono
  have hnd : (n : ℝ) * (∫ x, d x ^ 2 ∂μ) ≤ b := by
    have h1 := mul_le_mul_of_nonneg_left hdb hnpos.le
    have h2 : (n : ℝ) * (b / n) = b := by field_simp
    linarith
  have hkey : Real.sqrt n * (∫ x, |F x - z| ∂μ) ≤ 2 * b := by linarith
  rw [le_div_iff₀ hsqrt, mul_comm]
  exact hkey
