module
public import Parisi.Regression.Statements.Residual

namespace Parisi.Regression.Proofs

open Parisi Parisi.Local

private theorem regSlope_inr {C : Radius} (p : Parameters) (s : RegSite C)
    (e : Parisi.Edge s.U) : regSlope p s (Sum.inr e) = 0 := rfl

private theorem regJ_apply {C : Radius} (p : Parameters) (s : RegSite C)
    (hslope : ∀ j, regV p s j / (p.γ + regV p s j) * Real.sqrt (p.γ + regV p s j) =
      regSlope p s (Sum.inl j))
    (x : Noise s.U) (z : s.U → ℝ) (j : s.U) :
    regJ p s x z j = regSlope p s (Sum.inl j) * x (Sum.inl j) + regSD p s j * z j := by
  rw [← hslope j]
  simp only [regJ, regressedPair, regSD, Sum.elim_inl, Sum.elim_inr]
  ring

private theorem regM_eq {C : Radius} (p : Parameters) (s : RegSite C) (a : ℕ)
    (x : RegObs s.U) :
    regM p s a x = ∑ j, regSlope p s (Sum.inl j) * (sign (x.2 a j) * x.1 (Sum.inl j)) := by
  unfold regM lin
  rw [Fintype.sum_sum_type]
  simp only [regSlope_inr, zero_mul, Finset.sum_const_zero, add_zero]
  apply Finset.sum_congr rfl
  intro j _
  rfl

public theorem RegDecompose : Parisi.RegDecomposeStatement := by
  intro p C s hslope x z a
  rw [regM_eq]
  unfold regY
  simp only [regJ_apply p s hslope x.1 z]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  ring

end Parisi.Regression.Proofs
