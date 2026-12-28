module
public import Parisi.PinCoefficients.Statements.Selector

namespace Parisi.PinCoefficients.Proofs

open scoped Classical
open Parisi.PC

private theorem diff_mono_eq_sum {ι : Type} [Fintype ι] (α β : ι → ℕ) :
    diff α (mono β) =
      ∑ ν ∈ Fintype.piFinset (fun x => Finset.range (α x + 1)),
        ∏ x, (weight (α x) (ν x) * (1 + (ν x : ℝ)) ^ (β x)) := by
  unfold diff grid
  apply Finset.sum_congr rfl
  intro ν _
  unfold mono point
  rw [Finset.prod_mul_distrib]

public theorem PCTensor : Parisi.PCTensorStatement := by
  intro ι _ α β
  rw [diff_mono_eq_sum, Finset.prod_univ_sum]

end Parisi.PinCoefficients.Proofs
