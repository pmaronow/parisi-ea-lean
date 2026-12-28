module
public import Parisi.Factor.Statements.Covariance

namespace Parisi.Factor.Proofs

open MeasureTheory

private lemma faLinCenter_integral_lin {V : Type} [Fintype V] [DecidableEq V]
    (P : Law (Noise V)) (W : Noise V → V → ℝ) (hW : Parisi.faRegular P W) (a : V → ℝ) :
    ∫ z, Parisi.Local.lin a (W z) ∂P.toMeasure = ∑ i, a i * ∫ z, W z i ∂P.toMeasure := by
  simp only [Parisi.Local.lin]
  rw [integral_finsetSum]
  · exact Finset.sum_congr rfl fun i _ => integral_const_mul _ _
  · intro i _
    exact (hW i).2.const_mul (a i)

public theorem faLinCenter : Parisi.faLinCenterStatement := by
  intro V _ _ P W hW a x
  rw [faLinCenter_integral_lin P W hW a]
  simp only [Parisi.Local.lin, mul_sub, Finset.sum_sub_distrib]

end Parisi.Factor.Proofs
