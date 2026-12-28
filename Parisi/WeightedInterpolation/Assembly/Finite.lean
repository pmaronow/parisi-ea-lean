module
public import Parisi.WeightedInterpolation.Statements.Finite
public import Parisi.Vendor.IP.OAI.Probability.IsingPerceptron.GaussianIntegration

@[expose] public section
noncomputable section
namespace Parisi.WeightedInterpolation
open OAI.IsingPerceptron

theorem toReference {S : Type} [Fintype S] {w : S → ℝ} (hw : Weights w) :
    GibbsReference w := by
  refine ⟨hw.1, ?_⟩
  by_contra h
  exact hw.2.not_ge (Finset.sum_nonpos fun i _ =>
    le_of_not_gt fun hi => h ⟨i, hi⟩)

theorem gibbsFacts : GibbsFactsStatement := by
  intro S _ w hw x
  have h := toReference hw
  have hs : ∑ i, mass w x i = 1 := finiteGibbs_sum h x
  exact ⟨finitePartition_pos h x, ⟨finiteGibbs_nonneg h x, hs.symm ▸ zero_lt_one⟩, hs,
    fun v _ hv => finiteGibbs_average_bound h x v hv,
    fun y _ hy => log_finitePartition_lipschitz h (H := x) (J := y) hy⟩

theorem regular_of_facts (facts : GibbsFactsStatement) : RegularStatement := by
  intro S _ w hw
  have hd : Continuous (denom w) := by unfold denom; fun_prop
  have hn : ∀ x, denom w x ≠ 0 := fun x => (facts S w hw x).1.ne'
  refine ⟨hd.log hn, continuous_pi fun i => ?_⟩
  unfold mass
  exact Continuous.div (by fun_prop) hd hn

theorem logDerivative : LogDerivativeStatement := by
  intro S _ w hw x v u hx
  exact hasDerivAt_log_finitePartition (toReference hw) (H := x) (dH := v) hx

theorem gibbsCost_of_bounds (facts : GibbsFactsStatement)
    (bound : CostBoundStatement) (order : CostOrderStatement) : GibbsCostStatement := by
  intro S _ w hw x
  obtain ⟨_, hr, hs, _⟩ := facts S w hw x
  exact ⟨bound S _ hr.1 hs, order S _ hr.1 hs⟩

end Parisi.WeightedInterpolation
