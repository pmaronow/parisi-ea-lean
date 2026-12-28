module
public import Parisi.Sensitivity.Statements.Path

namespace Parisi.Sensitivity.Proofs

open MeasureTheory ProbabilityTheory

private lemma abs_le_one_add_sq_aux (x : ℝ) : |x| ≤ 1 + x ^ 2 := by
  nlinarith [sq_abs x, sq_nonneg (|x| - 1 / 2)]

private lemma sqrt_le_one_add_aux (x : ℝ) (hx : 0 ≤ x) : Real.sqrt x ≤ 1 + x := by
  have h := Real.sq_sqrt hx
  nlinarith [sq_nonneg (Real.sqrt x - 1 / 2), Real.sqrt_nonneg x]

private lemma sqNorm_nonneg_aux {I : Type} [Fintype I] (z : I → ℝ) :
    0 ≤ Parisi.Local.sqNorm z :=
  Finset.sum_nonneg fun i _ => sq_nonneg (z i)

private lemma sqNorm_continuous_aux (I : Type) [Fintype I] :
    Continuous (fun z : I → ℝ => Parisi.Local.sqNorm z) := by
  unfold Parisi.Local.sqNorm
  fun_prop

private lemma sq_abs_bound_aux (x L s : ℝ) (hL : 0 ≤ L) (hs : 0 ≤ s)
    (h : |x| ≤ L * Real.sqrt s) : |x ^ 2| ≤ L ^ 2 * s := by
  have hb : 0 ≤ L * Real.sqrt s := mul_nonneg hL (Real.sqrt_nonneg _)
  have h2 : |x| * |x| ≤ (L * Real.sqrt s) * (L * Real.sqrt s) :=
    mul_le_mul h h (abs_nonneg _) hb
  have h3 : (L * Real.sqrt s) * (L * Real.sqrt s) = L ^ 2 * s := by
    have hsq := Real.mul_self_sqrt hs
    calc (L * Real.sqrt s) * (L * Real.sqrt s)
        = L ^ 2 * (Real.sqrt s * Real.sqrt s) := by ring
      _ = L ^ 2 * s := by rw [hsq]
  have h4 : |x ^ 2| = |x| * |x| := by
    rw [abs_pow, pow_two]
  rw [h4]
  exact h2.trans_eq h3

private lemma integrable_sqrt_sqNorm_aux {I : Type} [Fintype I] {L : ℝ} (hL : 0 ≤ L)
    (hI : Integrable (fun z : I → ℝ => Parisi.Local.sqNorm z) (Parisi.iid I).toMeasure) :
    Integrable (fun z : I → ℝ => L * Real.sqrt (Parisi.Local.sqNorm z)) (Parisi.iid I).toMeasure := by
  refine Integrable.mono' (((integrable_const (1 : ℝ)).add hI).const_mul L) ?_ ?_
  · exact (continuous_const.mul
      (Real.continuous_sqrt.comp (sqNorm_continuous_aux I))).aestronglyMeasurable
  · refine ae_of_all _ fun z => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hL (Real.sqrt_nonneg _))]
    exact mul_le_mul_of_nonneg_left
      (sqrt_le_one_add_aux _ (sqNorm_nonneg_aux z)) hL

public theorem SensGaugeMomentsStep : Parisi.SensGaugeMomentsStepStatement := by
  intro hTrunc hGauge hMom V _ _ a P hP L f hf hf2
  have hL : 0 ≤ L := hf.1
  have hcont : Continuous f := hf.2.1
  have hsq : Integrable (fun z : Parisi.Noise V => Parisi.Local.sqNorm z) (Parisi.sensNoise V) :=
    (hMom (Parisi.Features V)).2

  have hfP : Integrable f P.toMeasure := by
    refine Integrable.mono' ((integrable_const (1 : ℝ)).add hf2) hcont.aestronglyMeasurable ?_
    refine ae_of_all _ fun z => ?_
    rw [Real.norm_eq_abs]
    exact abs_le_one_add_sq_aux (f z)
  have hfm : Integrable f (Parisi.Local.marginalGauge a) := by
    rw [← hP]
    exact hfP
  have hsm : Integrable (fun z => f z ^ 2) (Parisi.Local.marginalGauge a) := by
    rw [← hP]
    exact hf2
  constructor
  · rw [hP]
    exact hTrunc V a f (fun z => L * Real.sqrt (Parisi.Local.sqNorm z)) hcont
      (integrable_sqrt_sqNorm_aux hL hsq)
      (fun σ z => hGauge V L f hf σ z) hfm
  · rw [hP]
    exact hTrunc V a (fun z => f z ^ 2) (fun z => L ^ 2 * Parisi.Local.sqNorm z)
      (hcont.pow 2) (hsq.const_mul (L ^ 2))
      (fun σ z => sq_abs_bound_aux _ L _ hL (sqNorm_nonneg_aux z)
        (hGauge V L f hf σ z)) hsm

end Parisi.Sensitivity.Proofs
