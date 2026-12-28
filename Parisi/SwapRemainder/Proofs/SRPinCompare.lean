module
public import Parisi.SwapRemainder.Statements.PinSum

namespace Parisi.SwapRemainder.Proofs

open Parisi.Spatial

private lemma srpc_budget_nonneg (d : Dim) (C : ℝ) (m : ℕ) : 0 ≤ budget d C m := by
  unfold budget
  exact Real.rpow_nonneg (Nat.cast_nonneg _) _

private lemma srpc_budget_mul (d : Dim) (C G : ℝ) (m : ℕ) :
    budget d C m * budget d G m = budget d (C + G) m := by
  have hd : (0:ℝ) < (d.val:ℝ) := by exact_mod_cast d.pos
  unfold budget
  rw [add_div]
  exact (Real.rpow_add hd _ _).symm

public theorem SRPinCompare : Parisi.SRPinCompareStatement := by
  unfold Parisi.SRPinCompareStatement
  intro d m D G H f g hH hf hg hsum hle
  have hX : 0 ≤ budget d G m * H := mul_nonneg (srpc_budget_nonneg d G m) hH
  have hgX : Summable (fun k => g k * (budget d G m * H)) := hg.mul_right _
  have hfs : Summable f := Summable.of_nonneg_of_le hf hle hgX
  refine ⟨hfs, ?_⟩
  calc ∑' k, f k ≤ ∑' k, g k * (budget d G m * H) :=
        Summable.tsum_le_tsum hle hfs hgX
    _ = (∑' k, g k) * (budget d G m * H) := tsum_mul_right
    _ ≤ budget d D m * (budget d G m * H) :=
        mul_le_mul_of_nonneg_right hsum hX
    _ = budget d (D + G) m * H := by
        rw [← mul_assoc, srpc_budget_mul]

end Parisi.SwapRemainder.Proofs
