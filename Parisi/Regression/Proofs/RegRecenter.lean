module
public import Parisi.Regression.Statements.Bounds

namespace Parisi.Regression.Proofs

open Parisi MeasureTheory Filter

public theorem RegRecenter : Parisi.RegRecenterStatement := by
  intro p C s n F ω M hprob hW hG
  obtain ⟨hWm, _, hWb⟩ := hW
  obtain ⟨hGm, _, hGb⟩ := hG
  have : IsProbabilityMeasure (regQ (regPlain p s)) := hprob

  have hWint : Integrable (fun x => regSpinWord p s n ω x.2) (regQ (regPlain p s)) :=
    Integrable.of_bound (hWm.comp measurable_snd).aestronglyMeasurable (2 * n)
      (ae_of_all _ fun x => hWb x.2)
  have hGμint : Integrable (fun x => regSpinGG p s F ω (regMu p s F) x.2)
      (regQ (regPlain p s)) :=
    Integrable.of_bound (hGm.comp measurable_snd).aestronglyMeasurable (4 * n * M)
      (ae_of_all _ fun x => hGb x.2)

  have hshift : ∀ m : ℝ, ∀ τ, regSpinGG p s F ω m τ =
      regSpinGG p s F ω (regMu p s F) τ +
        ((regMu p s F - m : ℝ) : ℂ) * regSpinWord p s n ω τ := by
    intro m τ
    simp only [regSpinGG]
    push_cast
    ring
  have hGlint : Integrable (fun x => regSpinGG p s F ω (regLambda p s F) x.2)
      (regQ (regPlain p s)) := by
    refine (hGμint.add (hWint.const_mul ((regMu p s F - regLambda p s F : ℝ) : ℂ))).congr
      (ae_of_all _ fun x => ?_)
    exact (hshift (regLambda p s F) x.2).symm

  have hdiff : ∀ τ, regSpinGG p s F ω (regMu p s F) τ - regSpinGG p s F ω (regLambda p s F) τ =
      ((regLambda p s F - regMu p s F : ℝ) : ℂ) * regSpinWord p s n ω τ := by
    intro τ
    rw [hshift (regLambda p s F) τ]
    push_cast
    ring

  have hnorm : ∀ τ, ‖((regLambda p s F - regMu p s F : ℝ) : ℂ) * regSpinWord p s n ω τ‖ ≤
      |regLambda p s F - regMu p s F| * (2 * n) := by
    intro τ
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hWb τ) (abs_nonneg _)

  have hint := norm_integral_le_of_norm_le_const (μ := regQ (regPlain p s))
    (f := fun x => ((regLambda p s F - regMu p s F : ℝ) : ℂ) * regSpinWord p s n ω x.2)
    (C := |regLambda p s F - regMu p s F| * (2 * n))
    (ae_of_all _ fun x => hnorm x.2)
  rw [probReal_univ, mul_one] at hint

  have key : regPlainGG p s F ω (regMu p s F) - regPlainGG p s F ω (regLambda p s F) =
      ∫ x, ((regLambda p s F - regMu p s F : ℝ) : ℂ) * regSpinWord p s n ω x.2
        ∂(regQ (regPlain p s)) := by
    have h1 : regPlainGG p s F ω (regMu p s F) - regPlainGG p s F ω (regLambda p s F) =
        ∫ x, (regSpinGG p s F ω (regMu p s F) x.2 - regSpinGG p s F ω (regLambda p s F) x.2)
          ∂(regQ (regPlain p s)) := by
      simp only [regPlainGG, regSpinMean]
      rw [integral_sub hGμint hGlint]
    rw [h1]
    exact integral_congr_ae (ae_of_all _ fun x => hdiff x.2)
  have hfinal : ‖regPlainGG p s F ω (regMu p s F) - regPlainGG p s F ω (regLambda p s F)‖ ≤
      |regLambda p s F - regMu p s F| * (2 * n) := by
    rw [key]
    exact hint
  rw [abs_sub_comm (regLambda p s F) (regMu p s F)] at hfinal
  exact hfinal.trans_eq (mul_comm _ _)

end Parisi.Regression.Proofs
