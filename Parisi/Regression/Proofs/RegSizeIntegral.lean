module
public import Parisi.Regression.Statements.Approximation

namespace Parisi.Regression.Proofs

open MeasureTheory

public theorem RegSizeIntegral : Parisi.RegSizeIntegralStatement := by
  intro p C s ω a hprob hm hmeas hb
  have hT : (0 : ℝ) ≤ Real.exp (4 * Parisi.regT p C) := (Real.exp_pos _).le
  have hreg : Integrable (fun x => Parisi.regTails (Parisi.regM p s a x)) (Parisi.regLaw p s) :=
    (hm.2 a).1
  have hregI : (∫ x, Parisi.regTails (Parisi.regM p s a x) ∂Parisi.regLaw p s)
      ≤ Parisi.regTailBound p C :=
    (hm.2 a).2

  have hg : Integrable
      (fun x => 2 * (Real.exp (4 * Parisi.regT p C) * Parisi.regTails (Parisi.regM p s a x)
        + Real.exp (2 * Parisi.regA p C ω))) (Parisi.regLaw p s) :=
    ((hreg.const_mul (Real.exp (4 * Parisi.regT p C))).add (integrable_const _)).const_mul 2

  have hsq : Integrable (fun x => Parisi.regSize p s ω a x ^ 2) (Parisi.regLaw p s) := by
    refine hg.mono' (hmeas.pow_const 2).aestronglyMeasurable ?_
    refine Filter.Eventually.of_forall (fun x => ?_)
    have h0 : 0 ≤ Parisi.regSize p s ω a x ^ 2 := sq_nonneg _
    show ‖Parisi.regSize p s ω a x ^ 2‖ ≤ _
    rw [Real.norm_of_nonneg h0]
    exact hb x

  have hint : (∫ x, Parisi.regSize p s ω a x ^ 2 ∂Parisi.regLaw p s) ≤
      ∫ x, 2 * (Real.exp (4 * Parisi.regT p C) * Parisi.regTails (Parisi.regM p s a x)
        + Real.exp (2 * Parisi.regA p C ω)) ∂Parisi.regLaw p s :=
    integral_mono hsq hg (fun x => hb x)

  have hcomp : (∫ x, 2 * (Real.exp (4 * Parisi.regT p C) * Parisi.regTails (Parisi.regM p s a x)
        + Real.exp (2 * Parisi.regA p C ω)) ∂Parisi.regLaw p s)
      = 2 * (Real.exp (4 * Parisi.regT p C)
          * (∫ x, Parisi.regTails (Parisi.regM p s a x) ∂Parisi.regLaw p s)
        + Real.exp (2 * Parisi.regA p C ω)) := by
    rw [integral_const_mul, integral_add (hreg.const_mul _) (integrable_const _),
      integral_const_mul, integral_const]
    simp

  have h1 : Real.exp (4 * Parisi.regT p C)
      * (∫ x, Parisi.regTails (Parisi.regM p s a x) ∂Parisi.regLaw p s)
      ≤ Real.exp (4 * Parisi.regT p C) * Parisi.regTailBound p C :=
    mul_le_mul_of_nonneg_left hregI hT
  have hS : Parisi.regS p C ω = 2 * (Real.exp (4 * Parisi.regT p C) * Parisi.regTailBound p C
      + Real.exp (2 * Parisi.regA p C ω)) := rfl
  refine ⟨hmeas, hsq, ?_⟩
  rw [hS]
  linarith [hint, hcomp, h1]

end Parisi.Regression.Proofs
