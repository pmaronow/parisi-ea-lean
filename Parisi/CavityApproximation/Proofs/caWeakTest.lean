module
public import Parisi.CavityApproximation.Statements.Continuity

namespace Parisi.CavityApproximation.Proofs

open MeasureTheory Filter Topology Set
open Parisi Parisi.Cascade

private theorem cavityN_eq_integral_caInside {C : ℝ} (p : Parameters) (P : Law (Overlaps C))
    (n : ℕ) (h : ℝ) :
    cavityN p P n h = ∫ R, caInside p n h R ∂P.toMeasure := by
  unfold cavityN caInside caF caRead
  rfl

private theorem integral_continuousMap_continuous {C : ℝ} (g : C(Overlaps C, ℝ)) :
    Continuous (fun P : Law (Overlaps C) => ∫ R, g R ∂P.toMeasure) :=
  ProbabilityMeasure.continuous_integral_continuousMap g

public theorem caWeakTest : Parisi.caWeakTestStatement := by
  intro C p n h g hg
  refine (integral_continuousMap_continuous g).continuousOn.congr ?_
  intro P hP
  have hGram : ∀ᵐ R ∂P.toMeasure, Gram R := hP.1
  show cavityN p P n h = ∫ R, g R ∂P.toMeasure
  rw [cavityN_eq_integral_caInside]
  exact integral_congr_ae (by
    filter_upwards [hGram] with R hR
    exact hg R hR)

end Parisi.CavityApproximation.Proofs
