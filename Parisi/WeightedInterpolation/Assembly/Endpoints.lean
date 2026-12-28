module
public import Parisi.WeightedInterpolation.Statements.Endpoints

@[expose] public section
noncomputable section
open MeasureTheory
namespace Parisi.WeightedInterpolation
open Parisi.Contracts

theorem paddedRealization_of_factors (realize : NormalRealizationStatement)
    (pad : PadFactorStatement) : PaddedRealizationStatement := by
  intro S _ _ A hA
  obtain ⟨B, _, hB⟩ := (realize S).1
  obtain ⟨U, hU⟩ := pad S (B A)
  exact ⟨U, Matrix.ext fun i j => (hU i j).trans (hB A hA i j)⟩

theorem factorLaw_of_realization (realize : NormalRealizationStatement) : FactorLawStatement := by
  intro S _ _ n U
  refine ⟨?_, ?_, ((realize S).2 (Fin (n+1)) (gram U) U (fun _ _ => rfl)).2⟩
  · unfold field Local.lin
    fun_prop
  · exact (PiLp.continuous_ofLp 2 (fun _ : S => ℝ)).measurable

theorem endpoints_of_transport (hc : ArcContinuityStatement) (hr : RegularStatement)
    (hlaw : FactorLawStatement) (hm : MarginalsStatement) (ht : ImageTransportStatement) :
    EndpointsStatement := by
  intro S _ _ w hw n U V
  have hi := (hc S w hw n U V).2
  obtain ⟨hU, hV, eU, eV⟩ := hm S w n U V (hi 1 ⟨zero_le_one, le_rfl⟩)
    (hi 0 ⟨le_rfl, zero_le_one⟩)
  have move (R : Factor S n) := ht S w (hr S w hw).1 n R
    (hlaw S n R).1 (hlaw S n R).2.1 (hlaw S n R).2.2
  exact ⟨eU.trans (move U hU).2, eV.trans (move V hV).2⟩

theorem weightedInterpolation_of_factors (hf : PaddedRealizationStatement)
    (he : EndpointsStatement) (hc : FactorComparisonStatement) :
    WeightedInterpolationStatement := by
  intro S _ _ w hw hw' A B hA hB ho D hD
  have valid : Weights w := ⟨hw, hw'⟩
  obtain ⟨U, rfl⟩ := hf S A hA
  obtain ⟨V, rfl⟩ := hf S B hB
  have h := hc S w valid _ U V D ho hD
  obtain ⟨h1, h0⟩ := he S w valid _ U V
  rwa [h1, h0] at h

end Parisi.WeightedInterpolation
