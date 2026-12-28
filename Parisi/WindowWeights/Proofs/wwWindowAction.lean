module
public import Parisi.WindowWeights.Statements.Weights

namespace Parisi.WindowWeights.Proofs

private theorem wwWindowAction_aux {V : Type} [Fintype V] [DecidableEq V]
    (A : Window V) (f : V → ℝ) :
    (∑ y, wwUniform A y * f y) = (∑ y ∈ A.val, f y) / (A.val.card : ℝ) := by
  have hterm : ∀ y : V,
      wwUniform A y * f y
        = if y ∈ A.val then ((A.val.card : ℝ)⁻¹ * f y) else 0 := by
    intro y
    unfold wwUniform
    split_ifs <;> simp
  rw [Finset.sum_congr rfl (fun y _ => hterm y), Finset.sum_ite_mem,
    Finset.univ_inter, ← Finset.mul_sum, div_eq_mul_inv]
  ring

public theorem wwWindowAction : Parisi.wwWindowActionStatement := by
  intro V _ _ A f
  exact wwWindowAction_aux A f

end Parisi.WindowWeights.Proofs
