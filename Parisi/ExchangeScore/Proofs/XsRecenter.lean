module
public import Parisi.ExchangeScore.Statements.Finite

namespace Parisi.ExchangeScore.Proofs

open Parisi MeasureTheory

private theorem xsFeature_measurable (d : Dim) (L : Side) (j : XsJ d L) :
    Measurable (fun c : XsSpin d L => feature c j) :=
  measurable_of_finite _

private theorem xsFeature_bound (d : Dim) (L : Side) (j : XsJ d L) :
    ∃ C : ℝ, ∀ c : XsSpin d L, |feature c j| ≤ C := by
  obtain ⟨c₀, hc₀⟩ := Finite.exists_max (fun c : XsSpin d L => |feature c j|)
  exact ⟨|feature c₀ j|, fun c => hc₀ c⟩

private theorem xsFresh_integrable (d : Dim) (L : Side) (G : Law (XsSpin d L))
    (j : XsJ d L) (n : ℕ) (U : Spatial.Test d L)
    (hUm : Measurable U) (hUb : ∃ M : ℝ, 0 ≤ M ∧ ∀ σ, |U σ| ≤ M) :
    Integrable (fun σ => U σ * feature (σ n) j) (replicas G).toMeasure := by
  obtain ⟨M, hM0, hM⟩ := hUb
  obtain ⟨C, hC⟩ := xsFeature_bound d L j
  have hχ : Measurable (fun σ : ℕ → XsSpin d L => feature (σ n) j) :=
    (xsFeature_measurable d L j).comp (measurable_pi_apply n)
  have hmeas : Measurable (fun σ : ℕ → XsSpin d L => U σ * feature (σ n) j) :=
    hUm.mul hχ
  refine Integrable.of_bound hmeas.aestronglyMeasurable (M * C) (ae_of_all _ fun σ => ?_)
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul (hM σ) (hC _) (abs_nonneg _) hM0

public theorem XsRecenter : Parisi.XsRecenterStatement := by
  intro d L G j n U hU hI hfresh
  obtain ⟨hUm, hUb, hUi⟩ := hU
  obtain ⟨-, -, hIi⟩ := hI
  have hfr : Integrable (fun σ => U σ * feature (σ n) j) (replicas G).toMeasure :=
    xsFresh_integrable d L G j n U hUm hUb
  have hUi' : Integrable U (replicas G).toMeasure := hUi G
  have hIi' : Integrable (xsInsert n j U) (replicas G).toMeasure := hIi G
  have hpt : ∀ σ : ℕ → XsSpin d L, xsCentered n j G U σ =
      xsInsert n j U σ + (n : ℝ) * (U σ * feature (σ n) j - xsMag G j * U σ) := by
    intro σ
    simp only [xsCentered, xsInsert]
    ring
  have hU2 : Integrable (fun σ => xsMag G j * U σ) (replicas G).toMeasure :=
    hUi'.const_mul _
  have hcorr : Integrable
      (fun σ => (n : ℝ) * (U σ * feature (σ n) j - xsMag G j * U σ))
      (replicas G).toMeasure :=
    (hfr.sub hU2).const_mul _
  have hfresh' : ∫ σ, U σ * feature (σ n) j ∂(replicas G).toMeasure =
      (∫ σ, U σ ∂(replicas G).toMeasure) * xsMag G j := hfresh
  unfold xsMean
  simp only [hpt]
  rw [MeasureTheory.integral_add hIi' hcorr, MeasureTheory.integral_const_mul,
    MeasureTheory.integral_sub hfr hU2, MeasureTheory.integral_const_mul, hfresh']
  ring

end Parisi.ExchangeScore.Proofs
