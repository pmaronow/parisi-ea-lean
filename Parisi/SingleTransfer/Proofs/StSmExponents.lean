module
public import Parisi.SingleTransfer.Statements.Smoothing

namespace Parisi.SingleTransfer.Proofs

theorem stSmExp_linear_split {I : Type} [Fintype I] (a v y : I → ℝ) :
    ∑ i, ((a i : ℂ) + (v i : ℂ) * Complex.I) * (y i : ℂ) =
      ((Parisi.Local.lin a y : ℝ) : ℂ) + ((Parisi.Local.lin v y : ℝ) : ℂ) * Complex.I := by
  unfold Parisi.Local.lin
  rw [Complex.ofReal_sum, Complex.ofReal_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  simp only [Complex.ofReal_mul]
  ring

theorem stSmExp_density {I : Type} [Fintype I] (a v y : I → ℝ) :
    ((Parisi.ST.Sm.density a y : ℝ) : ℂ) *
        Complex.exp (((Parisi.Local.lin v y : ℝ) : ℂ) * Complex.I) =
      Complex.exp (-((Parisi.Local.sqNorm a : ℝ) : ℂ) / 2) *
        Complex.exp (∑ i, ((a i : ℂ) + (v i : ℂ) * Complex.I) * (y i : ℂ)) := by
  rw [stSmExp_linear_split a v y]
  unfold Parisi.ST.Sm.density
  rw [Complex.ofReal_exp, ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem stSmExp_sq_expand {I : Type} [Fintype I] (a v : I → ℝ) :
    ∑ i, ((a i : ℂ) + (v i : ℂ) * Complex.I) ^ 2 =
      ((Parisi.Local.sqNorm a : ℝ) : ℂ) + 2 * ((Parisi.Local.lin v a : ℝ) : ℂ) * Complex.I +
        ∑ i, ((0 : ℂ) + (v i : ℂ) * Complex.I) ^ 2 := by
  have hA : ((Parisi.Local.sqNorm a : ℝ) : ℂ) = ∑ i, (a i : ℂ) ^ 2 := by
    unfold Parisi.Local.sqNorm
    rw [Complex.ofReal_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    simp only [Complex.ofReal_pow]
  have hB : ((Parisi.Local.lin v a : ℝ) : ℂ) = ∑ i, (a i : ℂ) * (v i : ℂ) := by
    unfold Parisi.Local.lin
    rw [Complex.ofReal_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    simp only [Complex.ofReal_mul]
    ring
  have h : ∀ i, ((a i : ℂ) + (v i : ℂ) * Complex.I) ^ 2 =
      ((a i : ℂ) ^ 2 + (2 * ((a i : ℂ) * (v i : ℂ))) * Complex.I) +
        ((0 : ℂ) + (v i : ℂ) * Complex.I) ^ 2 := by
    intro i
    ring
  rw [hA, hB, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_congr rfl (fun i _ => h i), Finset.sum_add_distrib, Finset.sum_add_distrib]

theorem stSmExp_tail {I : Type} [Fintype I] (a v : I → ℝ) :
    Complex.exp (-((Parisi.Local.sqNorm a : ℝ) : ℂ) / 2) *
        Complex.exp ((∑ i, ((a i : ℂ) + (v i : ℂ) * Complex.I) ^ 2) / 2) =
      Complex.exp (((Parisi.Local.lin v a : ℝ) : ℂ) * Complex.I) *
        Complex.exp ((∑ i, ((0 : ℂ) + (v i : ℂ) * Complex.I) ^ 2) / 2) := by
  rw [← Complex.exp_add, ← Complex.exp_add, stSmExp_sq_expand a v]
  congr 1
  ring

public theorem StSmExponents : Parisi.StSmExponentsStatement := by
  unfold Parisi.StSmExponentsStatement
  intro I _ a v
  unfold Parisi.ST.Sm.Exponents
  exact ⟨fun y => stSmExp_density a v y, stSmExp_tail a v⟩

end Parisi.SingleTransfer.Proofs
