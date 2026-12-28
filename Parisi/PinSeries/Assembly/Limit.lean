module
public import Parisi.PinSeries.Statements.Limit

public section
open MeasureTheory
namespace Parisi
open Spatial Contracts

theorem psFull_of_boxes (spin : SpinKernelStatement) (aux : AuxKernelStatement)
    (basic : PsBasicsStatement) (boxes : PsBoxComparisonStatement)
    (exhaust : PsExhaustStatement) (norm : PsNormalizeStatement)
    (mark : PsMarkDotStatement) (dot : PsRowDotStatement) (ham : PsHamiltonianRuleStatement)
    (atoms : PsSpinLimitStatement) (cond : PsConditionalLimitStatement)
    (eval : PsEvalLimitStatement) (fatou : PsFatouStatement)
    (mean : PsMeanLimitStatement) (pass : PsPassRuleStatement) : PsFullStatement := by
  intro p d L K hv hr i B n U hU hn
  let : IsProbabilityMeasure (ambient d L) := (basic.2.2.2.2 d L).1
  have hp := ((aux p d L).2.2.2.2.2.1 K (amp d L i ∅) B).2
  refine pass basic.2.2.1 basic.2.1 cond eval fatou mean _ (ambient d L)
    d L (psTrunc p K i) (psFull p K i) _ B n U hU hn hp ?_ (boxes p d L K hv hr i B n U hU hn)
  exact (ham aux exhaust norm mark dot p d L K i).mono fun ω hω =>
    atoms spin d L _ _ hω

theorem psComparison_of_full (profile : PsProfileStatement) (torus : TorusProfileStatement)
    (basic : PsBasicsStatement) (full : PsFullStatement) : PsComparisonStatement := by
  intro p
  have hc : 1 ≤ psC p := le_add_of_nonneg_left
    (mul_nonneg (by norm_num) (add_nonneg (add_nonneg p.ht.le p.hγ.le) zero_le_one))
  have hbase : ∀ (d : Dim) (L : Side) (i : System) (x s : Torus d L) (θ : ℝ) (U : Test d L),
      along p i ∅ x s U θ =
        ∫ ω, psEval (psFull p (swappedProfile x s θ) i ω) U ∂ambient d L := by
    intro d L i x s θ U
    unfold along markedAverage SpinKernel.conditionPlus psEval psFull
    simp only [(basic.2.2.2.2 d L).2.1]
  refine ⟨psC p, hc, ?_, ?_⟩
  · intro d L i B n U _ hnU x s _ θ ht hpos q hq
    obtain ⟨hv, hr⟩ := profile torus p d L x s θ ht
    rw [hbase]
    exact (full p d L _ hv hr i B n U hnU hpos).2.2.1 q hq
  · intro d L i B n U _ hnU x s _ θ ht he
    obtain ⟨hv, hr⟩ := profile torus p d L x s θ ht
    rw [hbase]
    exact (full p d L _ hv hr i B n U hnU he.2.1).2.2.2 he

end Parisi
