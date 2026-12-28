module
public import Parisi.AuxPath.Statements.Smooth

namespace Parisi.AuxPath.Proofs

open Parisi Set MeasureTheory

private theorem convexOn_shift_translate {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (I : Type) [Fintype I] (T : (I → ℝ) →L[ℝ] E) (F : E → ℝ)
    (hF : ConvexOn ℝ univ F) (y : I → ℝ) :
    ConvexOn ℝ univ (fun x => F (x + T y)) := by
  have h := hF.translate_left (T y)
  rwa [Set.preimage_univ] at h

public theorem auxPathSmShiftConvex : Parisi.auxPathSmShiftConvexStatement := by
  unfold Parisi.auxPathSmShiftConvexStatement
  intro hConv E _ _ I _ T F m hm hF hint
  have hcv : ∀ y : I → ℝ, ConvexOn ℝ univ (fun x => F (x + T y)) :=
    fun y => convexOn_shift_translate I T F hF y
  have key := hConv E (I → ℝ) (iid I).toMeasure (fun y x => F (x + T y)) m hm hcv hint
  unfold Parisi.auxPathSmAvg
  exact key

end Parisi.AuxPath.Proofs
