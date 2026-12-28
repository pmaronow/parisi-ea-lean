module
public import Parisi.CorrelationAlgebra.Statements.Bounds
public import Parisi.CorrelationAlgebra.Statements.Expectations
public import Parisi.Main.Interface

public section
namespace Parisi
open MeasureTheory Parisi.Contracts

theorem corrAlgUnit_of_covariance (hcs : corrAlgCovarianceStatement)
    (hv : corrAlgSpinVarianceStatement) : corrAlgUnitStatement := by
  intro V G x y
  obtain ⟨hx, hxv⟩ := hv V G x
  obtain ⟨hy, hyv⟩ := hv V G y
  have h := hcs _ G _ _ hx hy
  rw [ProbabilityTheory.covariance_eq_sub hx hy] at h
  refine h.trans ?_
  have vx := hxv.le.trans (sub_le_self _ (sq_nonneg _))
  have vy := hyv.le.trans (sub_le_self _ (sq_nonneg _))
  exact (mul_le_mul vx vy (ProbabilityTheory.variance_nonneg _ _) zero_le_one).trans_eq
    (one_mul _)

theorem corrAlgBound_of_unit (hu : corrAlgUnitStatement) : corrAlgBoundStatement := by
  intro V P x y hi
  unfold corrSq
  refine ⟨integral_nonneg (fun _ => sq_nonneg _), ?_⟩
  have h := integral_mono hi (integrable_const (1 : ℝ)) (fun G => hu V G x y)
  simpa only [integral_const, probReal_univ, one_smul] using h

theorem corrAlg_of_averaged_bound (ha : corrAlgAveragedStatement)
    (hb : corrAlgBoundStatement) : CorrelationAlgebraStatement := by
  intro V _ P x y
  obtain ⟨_, ht, hsame, hconn⟩ := ha V P x y
  exact ⟨hsame, hconn, hb V P x y ht⟩

end Parisi
