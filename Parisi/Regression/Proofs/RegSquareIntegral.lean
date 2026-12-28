module
public import Parisi.Regression.Statements.Approximation

namespace Parisi.Regression.Proofs

open MeasureTheory Parisi

public theorem RegSquareIntegral : Parisi.RegSquareIntegralStatement := by
  intro p C s ω a hprob hF hmeas hbound
  have hF0 := hF 0
  have hFa := hF a
  obtain ⟨-, -, hJ0, hV0⟩ := hF0
  obtain ⟨-, -, hJa, hVa⟩ := hFa

  have hg : Integrable (fun x => 3 * (ω ^ 2 * (regM p s 0 x - regCenter p s) ^ 2 +
      4 * (regM p s a x - regCenter p s) ^ 2 +
        ((|regH ω| + 2 * |ω|) * regD p * C.val) ^ 2 * regB s)) (regLaw p s) := by
    refine Integrable.const_mul ?_ 3
    exact ((hJ0.const_mul (ω ^ 2)).add (hJa.const_mul 4)).add (integrable_const _)

  have hint : Integrable (fun x => regDiff p s ω a x ^ 2) (regLaw p s) := by
    refine Integrable.mono' hg (hmeas.pow_const 2).aestronglyMeasurable ?_
    refine Filter.Eventually.of_forall fun x => ?_
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hbound x

  have hmono := integral_mono hint hg (fun x => hbound x)
  refine ⟨hmeas, hint, ?_⟩
  refine le_trans hmono ?_
  rw [integral_const_mul, integral_add, integral_add, integral_const_mul,
    integral_const_mul, integral_const]
  · have hreg : regP p C ω * regB s =
        3 * (ω ^ 2 * (regD p * regB s) + 4 * (regD p * regB s) +
          ((|regH ω| + 2 * |ω|) * regD p * C.val) ^ 2 * regB s) := by
      unfold regP
      ring
    rw [hreg]
    simp only [probReal_univ, smul_eq_mul]
    nlinarith [mul_le_mul_of_nonneg_left hV0 (sq_nonneg ω), hVa]
  · exact hJ0.const_mul _
  · exact hJa.const_mul _
  · exact (hJ0.const_mul _).add (hJa.const_mul _)
  · exact integrable_const _

end Parisi.Regression.Proofs
