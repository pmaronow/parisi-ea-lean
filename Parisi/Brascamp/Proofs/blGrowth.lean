module

public import Parisi.Brascamp.Statements.Moments

namespace Parisi.Brascamp.Proofs

open MeasureTheory Parisi.Local

theorem blGrowth_sq_bound {I : Type} [Fintype I] (f : (I → ℝ) → ℝ) (L : ℝ)
    (hlip : lip L f) (x : I → ℝ) :
    f x ^ 2 ≤ 2 * (L ^ 2 * sqNorm x) + 2 * (f 0) ^ 2 := by
  have h : (f x - f 0) ^ 2 ≤ L ^ 2 * sqNorm x := by
    have h0 := hlip x 0
    rwa [sub_zero] at h0
  have h2 : f x ^ 2 ≤ 2 * (f x - f 0) ^ 2 + 2 * (f 0) ^ 2 := by
    nlinarith [sq_nonneg (f x - 2 * f 0)]
  linarith

public theorem blGrowth : Parisi.blGrowthStatement := by
  intro I _ P L f hsq hf hlip
  have hmeas : AEStronglyMeasurable (fun x => f x ^ 2) P.toMeasure :=
    (hf.pow 2).aestronglyMeasurable
  have hg : Integrable (fun x : I → ℝ => 2 * (L ^ 2 * sqNorm x) + 2 * (f 0) ^ 2)
      P.toMeasure :=
    ((hsq.const_mul (L ^ 2)).const_mul 2).add (integrable_const _)
  refine hg.mono' hmeas (ae_of_all _ fun x => ?_)
  show ‖f x ^ 2‖ ≤ 2 * (L ^ 2 * sqNorm x) + 2 * (f 0) ^ 2
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact blGrowth_sq_bound f L hlip x

end Parisi.Brascamp.Proofs
