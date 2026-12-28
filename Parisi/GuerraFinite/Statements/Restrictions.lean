module
public import Parisi.GuerraFinite.Statements.Endpoints

@[expose] public section
noncomputable section
open MeasureTheory
namespace Parisi

def GFIpMomentsStatement : Prop :=
  ∀ (X Ω : Type) [MeasurableSpace X] [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (H : Ω → X → ℝ) (d : ℝ),
    GFHasMarginals μ H d → GFExpMoments μ H d

def GFIpLimitStatement : Prop :=
  ∀ (X Ω : Type) [MeasurableSpace X] [MeasurableSingletonClass X] [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (H : Ω → X → ℝ) (d : ℝ),
    GFHasMarginals μ H d → GFCutLimit μ H

end Parisi
