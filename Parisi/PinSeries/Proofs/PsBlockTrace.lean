module
public import Parisi.PinSeries.Statements.Heat

namespace Parisi.PinSeries.Proofs

open Parisi Local

private theorem abs_sum_sq_add_le_aux {I : Type} [Fintype I] (M : Finset I)
    (g h : I → ℝ) :
    |∑ j ∈ M, (g j ^ 2 + h j)| ≤ ∑ j ∈ M, g j ^ 2 + ∑ j ∈ M, |h j| := by
  calc |∑ j ∈ M, (g j ^ 2 + h j)|
      ≤ ∑ j ∈ M, |g j ^ 2 + h j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j ∈ M, (g j ^ 2 + |h j|) := by
          apply Finset.sum_le_sum
          intro j _
          have hj := abs_add_le (g j ^ 2) (h j)
          rwa [abs_of_nonneg (sq_nonneg (g j))] at hj
    _ = ∑ j ∈ M, g j ^ 2 + ∑ j ∈ M, |h j| := Finset.sum_add_distrib

private theorem psBlockTrace_aux {I S : Type} [Fintype I] [DecidableEq I] [Fintype S]
    (P : PsBlock I S) (M : Finset I) (T D : ℝ) (z : I → ℝ)
    (hfor : ∀ j, secondDir P.f z (Pi.single j 1) = P.f z * (P.g z j ^ 2 + P.h z j))
    (hgrad : psEnergy M (P.g z) + (∑ j ∈ M, |P.h z j|) ≤ 20 * T ^ 2 * D) :
    |∑ j ∈ M, secondDir P.f z (Pi.single j 1)| ≤ 2 * (10 * T ^ 2 * D) * P.f z := by
  have hf0 : 0 ≤ P.f z := by
    unfold PsBlock.f
    exact Real.exp_nonneg _
  have hsum : ∑ j ∈ M, secondDir P.f z (Pi.single j 1)
      = P.f z * ∑ j ∈ M, (P.g z j ^ 2 + P.h z j) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun j _ => hfor j)
  have hS := abs_sum_sq_add_le_aux M (P.g z) (P.h z)
  have key : |∑ j ∈ M, (P.g z j ^ 2 + P.h z j)| ≤ 20 * T ^ 2 * D := by
    unfold psEnergy at hgrad
    linarith
  rw [hsum, abs_mul, abs_of_nonneg hf0]
  calc P.f z * |∑ j ∈ M, (P.g z j ^ 2 + P.h z j)|
      ≤ P.f z * (20 * T ^ 2 * D) := mul_le_mul_of_nonneg_left key hf0
    _ = 2 * (10 * T ^ 2 * D) * P.f z := by ring

public theorem PsBlockTrace : Parisi.PsBlockTraceStatement := by
  unfold Parisi.PsBlockTraceStatement
  intro hF hM hG I S _ _ _ P M T D hV hC z
  have hfor : ∀ j, secondDir P.f z (Pi.single j 1)
      = P.f z * (P.g z j ^ 2 + P.h z j) := fun j => (hF I S P hV z j).2
  have hgrad := hG hM I S P M T D hV hC z
  exact psBlockTrace_aux P M T D z hfor hgrad

end Parisi.PinSeries.Proofs
