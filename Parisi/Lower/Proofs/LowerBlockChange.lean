module
public import Parisi.Lower.Statements.Blocks

namespace Parisi.Lower.Proofs

open MeasureTheory Topology
open Parisi Parisi.Cascade Parisi.Local

private theorem lowerBlockAverage_comp_enclose {C : Radius} (p : Parameters) (n : ℕ) (h : ℝ)
    (hb : ∀ R : Arr, blockNormal p (enclose C R) n = blockNormal p R n) :
    (lowerBlockAverage (C := C.val) p n h) ∘ enclose C = lowerBlockAverage (C := 1) p n h := by
  funext R
  show ∫ y, lowerBlockLog n h y ∂blockNormal p (enclose C R) n =
    ∫ y, lowerBlockLog n h y ∂blockNormal p R n
  rw [hb R]

public theorem LowerBlockChange : Parisi.LowerBlockChangeStatement := by
  unfold LowerBlockChangeStatement
  intro p C P n h _hn hemb hb hpos
  have hcomp := lowerBlockAverage_comp_enclose (C := C) p n h hb
  have h1 : Integrable (lowerBlockAverage (C := 1) p n h) P.toMeasure :=
    MeasureTheory.Integrable.of_integral_ne_zero hpos.ne'
  have hmeas : MeasurableEmbedding (enclose C) := hemb.measurableEmbedding
  have h2 : Integrable (lowerBlockAverage (C := C.val) p n h) (P.map (enclose C)).toMeasure := by
    rw [ProbabilityMeasure.toMeasure_map, hmeas.integrable_map_iff, hcomp]
    exact h1
  have h3 : cavityN p (P.map (enclose C)) n h = cavityN p P n h := by
    show ∫ R, lowerBlockAverage (C := C.val) p n h R ∂(P.map (enclose C)).toMeasure =
      ∫ R, lowerBlockAverage (C := 1) p n h R ∂P.toMeasure
    rw [ProbabilityMeasure.toMeasure_map, hemb.integral_map (lowerBlockAverage (C := C.val) p n h)]
    exact congrArg (fun F : Arr → ℝ => ∫ x, F x ∂P.toMeasure) hcomp
  exact ⟨h1, h2, h3⟩

end Parisi.Lower.Proofs
