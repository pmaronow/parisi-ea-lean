module
public import Parisi.AuxPath.Statements.Smooth

namespace Parisi.AuxPath.Proofs

open scoped ContDiff
open MeasureTheory

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma continuous_iteratedFDeriv_of_contDiff {W : E → ℝ} (hW : ContDiff ℝ ∞ W)
    (n : ℕ) : Continuous (fun z => iteratedFDeriv ℝ n W z) :=
  ContDiff.continuous_iteratedFDeriv (by exact_mod_cast le_top) hW

private lemma aestronglyMeasurable_translate {I : Type} [Fintype I]
    {T : (I → ℝ) →L[ℝ] E} {F : E → ℝ} (hF : Continuous F) (x : E) :
    AEStronglyMeasurable (fun y : I → ℝ => F (x + T y)) (iid I).toMeasure :=
  (hF.comp (continuous_const.add T.continuous)).aestronglyMeasurable

private lemma aestronglyMeasurable_translate_iteratedFDeriv {I : Type} [Fintype I]
    {T : (I → ℝ) →L[ℝ] E} {W : E → ℝ} (hW : ContDiff ℝ ∞ W) (n : ℕ) (x : E) :
    AEStronglyMeasurable (fun y : I → ℝ => iteratedFDeriv ℝ n W (x + T y))
      (iid I).toMeasure :=
  ((continuous_iteratedFDeriv_of_contDiff hW n).comp
    (continuous_const.add T.continuous)).aestronglyMeasurable

public theorem auxPathSmTranslate : Parisi.auxPathSmTranslateStatement := by
  unfold Parisi.auxPathSmTranslateStatement
  intro E _ _ _ I _ T W hW hL
  unfold Parisi.auxPathSmRelative at hW
  unfold Parisi.auxPathSmLocal at hL
  unfold Parisi.auxPathSmIntegrals
  obtain ⟨hWs, hpos, hbd⟩ := hW
  refine ⟨?_, ?_⟩
  · intro x
    obtain ⟨B, hB, hle⟩ := hL x
    refine hB.mono' (aestronglyMeasurable_translate hWs.continuous x) (ae_of_all _ fun y => ?_)
    have h2 : W (x + T y) ≤ B y := hle x (Metric.mem_ball_self zero_lt_one) y
    rw [Real.norm_of_nonneg (hpos _).le]
    exact h2
  · intro n x
    obtain ⟨B, hB, hle⟩ := hL x
    obtain ⟨C, hC0, hC⟩ := hbd n
    refine (hB.const_mul C).mono' (aestronglyMeasurable_translate_iteratedFDeriv hWs n x)
      (ae_of_all _ fun y => ?_)
    have h2 : W (x + T y) ≤ B y := hle x (Metric.mem_ball_self zero_lt_one) y
    have h3 : C * W (x + T y) ≤ C * B y := mul_le_mul_of_nonneg_left h2 hC0
    exact (hC (x + T y)).trans h3

end Parisi.AuxPath.Proofs
