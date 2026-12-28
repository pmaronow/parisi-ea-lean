module
public import Parisi.UniformLimits.Statements.Selection

public section
open Filter Topology
namespace Parisi

theorem uniformLimitsFailure_of_detection
    (detect : uniformLimitsDetectionStatement) : uniformLimitsFailureStatement := by
  intro I r b hI hu
  unfold UniformLimit at hu
  obtain ⟨ε, he⟩ := Classical.not_forall.mp hu
  obtain ⟨hε, hbad⟩ := Classical.not_imp.mp he
  obtain ⟨y, hy, hd⟩ := detect I r b ε hε
  refine ⟨y, hI.mono hy, fun ht => hbad ?_⟩
  refine (Metric.tendsto_nhds.mp ht ε hε).mono fun d hdist => ?_
  rw [Real.dist_eq] at hdist
  exact hd d hdist.le

theorem uniformLimitsSelection_of_along_failure
    (along : uniformLimitsAlongStatement)
    (failure : uniformLimitsFailureStatement) : uniformLimitsSelectionStatement := by
  intro I r b hI
  refine ⟨along I r b, ?_⟩
  intro h
  by_contra hu
  obtain ⟨y, hy, hny⟩ := failure I r b hI hu
  exact hny (h y hy)

end Parisi
