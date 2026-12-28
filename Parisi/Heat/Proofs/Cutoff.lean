module
public import Parisi.Heat.Statements.Scalar
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Calculus.Deriv.Support
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Normed.Group.Bounded

namespace Parisi.Heat.Proofs

private def cutoffBump : ContDiffBump (0 : ℝ) where
  rIn := 1
  rOut := 2
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

private lemma cutoffBump_one (x : ℝ) (hx : |x| ≤ 1) : cutoffBump x = 1 := by
  apply cutoffBump.one_of_mem_closedBall
  rw [Metric.mem_closedBall, Real.dist_eq, sub_zero]
  exact hx

private lemma cutoffCore_contDiff (g : ℝ → ℝ) (hg : ContDiff ℝ 2 g) :
    ContDiff ℝ 2 (fun x => cutoffBump x * g x) :=
  cutoffBump.contDiff.mul hg

private lemma cutoffCore_compact (g : ℝ → ℝ) :
    HasCompactSupport (fun x => cutoffBump x * g x) :=
  cutoffBump.hasCompactSupport.mul_right

private lemma bounded_of_continuous_compact {f : ℝ → ℝ} (hc : Continuous f)
    (hs : HasCompactSupport f) : ∃ C : ℝ, ∀ x, |f x| ≤ C := by
  obtain ⟨C, hC⟩ := hc.bounded_above_of_compact_support hs
  exact ⟨C, fun x => by simpa [Real.norm_eq_abs] using hC x⟩

public theorem Cutoff : Parisi.Heat.CutoffStatement := by
  intro g hg
  have hC2 : ContDiff ℝ 2 (fun x => cutoffBump x * g x) := cutoffCore_contDiff g hg
  have hcs : HasCompactSupport (fun x => cutoffBump x * g x) := cutoffCore_compact g
  have h11 : ContDiff ℝ (1 + 1) (fun x => cutoffBump x * g x) := by
    rw [one_add_one_eq_two]
    exact hC2
  have hd1 : ContDiff ℝ 1 (deriv (fun x => cutoffBump x * g x)) := h11.deriv'
  have hdc : Continuous (deriv (fun x => cutoffBump x * g x)) :=
    hC2.continuous_deriv (by norm_num)
  have hddc : Continuous (deriv (deriv (fun x => cutoffBump x * g x))) :=
    hd1.continuous_deriv_one
  have hdcs : HasCompactSupport (deriv (fun x => cutoffBump x * g x)) := hcs.deriv
  have hddcs : HasCompactSupport (deriv (deriv (fun x => cutoffBump x * g x))) := hdcs.deriv
  obtain ⟨K0, h0⟩ := bounded_of_continuous_compact hC2.continuous hcs
  obtain ⟨K1, h1⟩ := bounded_of_continuous_compact hdc hdcs
  obtain ⟨K2, h2⟩ := bounded_of_continuous_compact hddc hddcs
  have hK0 : K0 ≤ max 1 (max K0 (max K1 K2)) :=
    le_max_of_le_right (le_max_left _ _)
  have hK1 : K1 ≤ max 1 (max K0 (max K1 K2)) :=
    le_max_of_le_right (le_max_of_le_right (le_max_left _ _))
  have hK2 : K2 ≤ max 1 (max K0 (max K1 K2)) :=
    le_max_of_le_right (le_max_of_le_right (le_max_right _ _))
  refine ⟨fun x => cutoffBump x * g x, hC2, ?_, max 1 (max K0 (max K1 K2)),
    lt_of_lt_of_le zero_lt_one (le_max_left _ _), ?_⟩
  · intro x hx
    show cutoffBump x * g x = g x
    rw [cutoffBump_one x hx, one_mul]
  · intro x
    exact ⟨(h0 x).trans hK0, (h1 x).trans hK1, (h2 x).trans hK2⟩

end Parisi.Heat.Proofs
