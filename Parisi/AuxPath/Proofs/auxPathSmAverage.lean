module
public import Parisi.AuxPath.Statements.Smooth

namespace Parisi.AuxPath.Proofs

open MeasureTheory

private lemma avg_pos_of_pos {I : Type} [Fintype I] (f : (I → ℝ) → ℝ)
    (hf : ∀ y, 0 < f y) (hi : Integrable f (Parisi.iid I).toMeasure) :
    0 < ∫ y, f y ∂(Parisi.iid I).toMeasure := by
  refine (integral_pos_iff_support_of_nonneg (fun y => le_of_lt (hf y)) hi).mpr ?_
  have hs : Function.support f = Set.univ :=
    Set.eq_univ_of_forall fun y => Function.mem_support.mpr (hf y).ne'
  rw [hs, measure_univ]
  exact zero_lt_one

private lemma norm_integral_le_of_bound {E I : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Fintype I] (G : (I → ℝ) → E) (w : (I → ℝ) → ℝ) (C : ℝ)
    (hG : Integrable G (Parisi.iid I).toMeasure) (hw : Integrable w (Parisi.iid I).toMeasure)
    (hb : ∀ y, ‖G y‖ ≤ C * w y) :
    ‖∫ y, G y ∂(Parisi.iid I).toMeasure‖ ≤ C * ∫ y, w y ∂(Parisi.iid I).toMeasure := by
  calc ‖∫ y, G y ∂(Parisi.iid I).toMeasure‖
      ≤ ∫ y, ‖G y‖ ∂(Parisi.iid I).toMeasure := norm_integral_le_integral_norm G
    _ ≤ ∫ y, C * w y ∂(Parisi.iid I).toMeasure :=
        integral_mono hG.norm (hw.const_mul C) (fun y => hb y)
    _ = C * ∫ y, w y ∂(Parisi.iid I).toMeasure := integral_const_mul C w

public theorem auxPathSmAverage : Parisi.auxPathSmAverageStatement := by
  unfold Parisi.auxPathSmAverageStatement
  intro E _ _ _ I _ T W hW hint hord
  unfold Parisi.auxPathSmRelative at hW
  unfold Parisi.auxPathSmIntegrals at hint
  unfold Parisi.auxPathSmOrders at hord
  obtain ⟨hWc, hWpos, hWd⟩ := hW
  obtain ⟨hIntW, hIntD⟩ := hint
  obtain ⟨hAc, hAder⟩ := hord
  unfold Parisi.auxPathSmRelative
  refine ⟨hAc, ?_, ?_⟩
  · intro x
    exact avg_pos_of_pos (fun y => W (x + T y)) (fun y => hWpos _) (hIntW x)
  · intro n
    obtain ⟨C, hC0, hCb⟩ := hWd n
    refine ⟨C, hC0, fun x => ?_⟩
    rw [hAder n x]
    exact norm_integral_le_of_bound (fun y => iteratedFDeriv ℝ n W (x + T y))
      (fun y => W (x + T y)) C (hIntD n x) (hIntW x) (fun y => hCb (x + T y))

end Parisi.AuxPath.Proofs
