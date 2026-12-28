module
public import Parisi.PinSeries.Statements.Heat

public section
open MeasureTheory Set
namespace Parisi
open Local Contracts

theorem psHeatComparison_of_bounds (heat : HeatStatement)
    (pos : PsZPositiveStatement) (raw : PsRawDerivStatement)
    (logRule : PsLogRuleStatement) (smooth : PsSmoothStatement)
    (line : PsLineRuleStatement) (rule : PsBlockRuleStatement)
    (variance : PsVarianceStatement) (moments : PsSumVarianceStatement)
    (grad : PsGradientBoundStatement) (trace : PsTraceStatement)
    (logSize : PsLogSizeStatement) (size : PsBlockSizeStatement)
    (dom : PsDominationStatement) (gronwall : PsGronwallStatement)
    (contract : PsBlockTraceStatement) : PsHeatComparisonStatement := by
  intro I S _ _ _ P M T D hv hb
  have eqn := rule (logRule pos raw) line pos smooth
  have mom := moments pos variance
  have h₀ : ∀ j, 0 ≤ psStart M j := by
    intro j
    unfold psStart
    split <;> first | exact le_rfl | exact zero_le_one
  have h₁ : ∀ j : I, (0 : ℝ) ≤ (1 : I → ℝ) j := fun _ => zero_le_one
  have hp := (heat I (psStart M) 1 P.f h₀ h₁ (smooth pos I S P hv)
    (dom pos logSize mom size eqn I S P hv)).2
  have ht := contract eqn mom grad I S P M T D hv hb
  have hg := gronwall _ _ (10*T^2*D) (fun s hs => (hp s hs).2.2)
    (fun s hs => trace I P.f M _ ht s hs (hp s hs).1 (hp s hs).2.1)
  have endpt : ∀ z, heatPoint (psStart M) 1 1 z = z := by
    intro z
    funext j
    simp [heatPoint]
  have hstart : (0:ℝ) ∈ Icc 0 1 := ⟨le_rfl, zero_le_one⟩
  have hend : (1:ℝ) ∈ Icc 0 1 := ⟨zero_le_one, le_rfl⟩
  refine ⟨?_, (hp 0 hstart).1, ?_⟩
  · simpa only [endpt] using (hp 1 hend).1
  · simpa only [heatMean, endpt] using hg

end Parisi
