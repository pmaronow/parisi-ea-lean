module
public import Parisi.Replicas.Statements.Continuity
import Mathlib.Topology.UniformSpace.UniformApproximation

public section
open MeasureTheory Filter
namespace Parisi

theorem repApprox_of_cutoff (closed : RepBadClosedStatement) (cut : RepCutoffStatement)
    (pad : RepPadStatement) : RepApproxStatement := by
  intro V h
  refine Metric.tendstoUniformly_iff.mpr ?_
  intro ε hε
  obtain ⟨N, hN⟩ := cut V h ε hε (closed V h ε)
  filter_upwards [eventually_ge_atTop N] with n hn σ
  rw [Real.dist_eq]
  exact hN σ (repTruncate n σ) (fun i hi => (pad V n).2.2 σ i (hi.trans_le hn))

theorem repUniform_of_bound (pad : RepPadStatement) (approx : RepApproxStatement)
    (bound : RepMeanBoundStatement) : RepUniformStatement := by
  intro V _ h
  refine Metric.tendstoUniformly_iff.mpr ?_
  intro ε hε
  filter_upwards [Metric.tendstoUniformly_iff.mp (approx V h) (ε / 2) (half_pos hε)] with n hn G
  rw [Real.dist_eq]
  have he (σ : ℕ → Spin V) : |h σ - h (repTruncate n σ)| ≤ ε / 2 := by
    rw [← Real.dist_eq]
    exact (hn σ).le
  exact lt_of_le_of_lt (bound V _ _ h.continuous
    (h.continuous.comp (pad V n).2.1) _ he G).2.2 (half_lt_self hε)

theorem repContinuous_of_uniform (pad : RepPadStatement) (hpre : RepPrefixStatement)
    (hu : RepUniformStatement) : RepContinuousStatement := by
  intro V _
  refine ProbabilityMeasure.continuous_iff_forall_continuousMap_continuous_integral.mpr ?_
  intro h
  apply (hu V h).continuous
  exact (Eventually.of_forall (fun n => hpre V n (fun s => h (repPad n s))
    (h.continuous.comp (pad V n).1))).frequently

theorem repContinuous_of_parts (closed : RepBadClosedStatement) (cut : RepCutoffStatement)
    (pad : RepPadStatement) (bound : RepMeanBoundStatement) (hpre : RepPrefixStatement) :
    RepContinuousStatement :=
  repContinuous_of_uniform pad hpre
    (repUniform_of_bound pad (repApprox_of_cutoff closed cut pad) bound)

end Parisi
