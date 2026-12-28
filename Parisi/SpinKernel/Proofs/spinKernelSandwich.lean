module
public import Parisi.SpinKernel.Statements.Profile

namespace Parisi.SpinKernel.Proofs

private theorem spinKernel_exp_bounds {V : Type} [Fintype V] [DecidableEq V]
    (H : Parisi.Spin V → ℝ) (D : ℝ) (hH : ∀ σ, |H σ| ≤ D) (σ : Parisi.Spin V) :
    Real.exp (-D) ≤ Real.exp (H σ) ∧ Real.exp (H σ) ≤ Real.exp D := by
  have h := abs_le.mp (hH σ)
  exact ⟨Real.exp_le_exp.mpr h.1, Real.exp_le_exp.mpr h.2⟩

private theorem spinKernel_sum_const (V : Type) [Fintype V] [DecidableEq V] (c : ℝ) :
    ∑ _σ : Parisi.Spin V, c = (Fintype.card (Parisi.Spin V) : ℝ) * c := by
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

public theorem spinKernelSandwich : Parisi.spinKernelSandwichStatement := by
  unfold Parisi.spinKernelSandwichStatement
  intro V instF instD H D hH
  unfold Parisi.partition
  constructor
  · rw [← spinKernel_sum_const V (Real.exp (-D))]
    exact Finset.sum_le_sum fun σ _ => (spinKernel_exp_bounds H D hH σ).1
  · rw [← spinKernel_sum_const V (Real.exp D)]
    exact Finset.sum_le_sum fun σ _ => (spinKernel_exp_bounds H D hH σ).2

end Parisi.SpinKernel.Proofs
