module
public import Parisi.AuxPath.Statements.Moments

public section
namespace Parisi
open Spatial AuxPath

theorem auxPathMoments_of_leaves
    (curve : auxPathSpinCurveStatement) (ctrl : auxPathSpinControlStatement)
    (mean : auxPathSpinMeanStatement) (law : auxPathSpinLawStatement)
    (pos : auxPathSpinVarianceStatement) (term : auxPathSpinTerminalStatement)
    (fam : auxPathSpinFamilyStatement) (combine : auxPathRateSumStatement)
    (diff : auxPathSpinStepStatement) (mono : auxPathStepMonoStatement)
    (lift : auxPathVarianceStepStatement)
    (norm : auxPathNormalizeStatement) (bounds : auxPathTiltBoundsStatement)
    (tilt : auxPathTiltStatement) (reg : auxPathStepStatement)
    (meas : auxPathDerivMeasStatement) (spin : auxPathSpinJetStatement)
    (walk : auxPathWalkStatement) (flat : auxPathFlatStatement) :
    auxPathMomentsStatement := by
  intro d L ha
  have hc := ctrl walk curve meas d L ha
  have hm := mean walk curve d L ha
  have hl := fun H j hj x => law flat d L ha H j hj x (fun B => hm H B j hj x)
  have ht := term spin d L
  have hs : ∀ (H B : Cube d L → ℝ) (j : ℕ), j < depth d → ∀ x, updateRate H B j x :=
    fun H B j hj x => diff tilt bounds combine d L H B j x
      (fam walk curve meas norm reg d L ha H B j hj x)
  refine ⟨hc, hm, hl, ht, hs, ?_⟩
  intro H B j hj
  induction j with
  | zero =>
    intro x
    have hr : (levels d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
    refine ⟨pos d L H 0 x (hl H 0 hj x) B, ?_⟩
    rw [ht, m, Nat.cast_zero, sub_zero, div_self hr, one_mul]
  | succ j ih =>
    intro x
    exact ⟨pos d L H (j+1) x (hl H (j+1) hj x) B,
      lift norm reg bounds mono d L ha hc H B j hj (ih (Nat.le_of_succ_le hj)) x
        (hs H B j hj x) (hs H (sqTest B) j hj x)⟩

end Parisi
