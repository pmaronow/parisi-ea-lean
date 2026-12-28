module
public import Parisi.SwapRemainder.Statements.Signed

namespace Parisi.SwapRemainder.Proofs

open Parisi Parisi.Spatial

variable {d : Dim} {L : Side}

private noncomputable def srSign (x : ℝ) : ℝ := if 0 ≤ x then 1 else -1

private theorem srSign_mul_eq_abs (x : ℝ) : x * srSign x = |x| := by
  unfold srSign
  split_ifs with h
  · rw [abs_of_nonneg h, mul_one]
  · rw [abs_of_neg (lt_of_not_ge h), mul_neg, mul_one]

private theorem srSign_abs_le (x : ℝ) : |srSign x| ≤ 1 := by
  unfold srSign
  split_ifs <;> simp

private noncomputable def srTest (n : ℕ) (E : Test d L → ℝ) : Test d L :=
  fun σ => srSign (sRMass n E (fun j : Fin n => σ j.val))

private theorem srTest_first (n : ℕ) (E : Test d L → ℝ) : First n (srTest n E) := by
  intro σ τ h
  have hs : (fun j : Fin n => σ j.val) = (fun j : Fin n => τ j.val) :=
    funext fun j => h j.val j.isLt
  simp only [srTest, hs]

private theorem srTest_unit (n : ℕ) (E : Test d L → ℝ) : UnitTest (srTest n E) := by
  intro σ
  exact srSign_abs_le _

private theorem srTest_fill (n : ℕ) (E : Test d L → ℝ) (z : SRTuple d L n) :
    srTest n E (sRFill z) = srSign (sRMass n E z) := by
  have hz : (fun j : Fin n => (sRFill z) j.val) = z :=
    funext fun j => by simp [sRFill, Spatial.fill, j.isLt]
  simp only [srTest, hz]

public theorem SRSigns : Parisi.SRSignsStatement := by
  unfold Parisi.SRSignsStatement
  intro d L n E hE
  refine ⟨srTest n E, srTest_first n E, srTest_unit n E, ?_⟩
  rw [hE (srTest n E) (srTest_first n E)]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [srTest_fill, srSign_mul_eq_abs]

end Parisi.SwapRemainder.Proofs
