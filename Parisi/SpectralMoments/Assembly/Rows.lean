module
public import Parisi.SpectralMoments.Statements.Rows
import Mathlib.Tactic.NormNum

public section
namespace Parisi
open Spatial

theorem smRow_of_adjoint (hadj : SmAdjointStatement) (hshift : SmShiftSquaresStatement) :
    SmRowStatement := by
  intro d L hs hdist s
  obtain ⟨_, _, _, _, _, _, _, _, hK, _, hP, _⟩ := hs
  have hk : ∀ x y, torusK d L x y = torusK d L y x := by
    intro x y
    unfold torusK
    rw [hdist x y]
  refine ⟨mul_nonneg (by norm_num) hP.1, ?_⟩
  intro x
  rw [hadj d L (high d L) (torusK d L) hk s x]
  have h := hK.2 (fun z => high d L x z - high d L x (z - s))
  rw [one_pow, one_mul] at h
  refine h.trans ((hshift d L (high d L x) s).trans ?_)
  rw [mul_pow, show (2 : ℝ) ^ 2 = 4 by norm_num]
  exact mul_le_mul_of_nonneg_left (hP.2 x) (by norm_num)

end Parisi
