module
public import Parisi.PinSeries.Statements.Growth
import Mathlib.Analysis.PSeries

namespace Parisi.PinSeries.Proofs

theorem summable_recip_sq_shift :
    Summable (fun k : ℕ => 1 / (1 + (k:ℝ))^2) := by
  have h : Summable (fun n : ℕ => 1 / ((n + 1 : ℕ) : ℝ)^2) :=
    (summable_nat_add_iff (f := fun n : ℕ => 1 / (n:ℝ)^2) 1).mpr
      ((Real.summable_one_div_nat_pow (p := 2)).mpr (by norm_num))
  refine h.congr (fun n => ?_)
  push_cast
  ring

public theorem PsGSquare : Parisi.PsGSquareStatement := by
  intro f x hf
  have hg : Summable (fun k : ℕ => Real.exp x * (1 / (1 + (k:ℝ))^2)) :=
    summable_recip_sq_shift.mul_left _
  have hfs : Summable f :=
    Summable.of_nonneg_of_le (fun k => (hf k).1) (fun k => (hf k).2) hg
  refine ⟨hfs, ?_⟩
  calc ∑' k, f k ≤ ∑' k : ℕ, Real.exp x * (1 / (1 + (k:ℝ))^2) :=
        Summable.tsum_le_tsum (fun k => (hf k).2) hfs hg
    _ = Real.exp x * ∑' k : ℕ, 1 / (1 + (k:ℝ))^2 :=
        summable_recip_sq_shift.tsum_mul_left _

end Parisi.PinSeries.Proofs
