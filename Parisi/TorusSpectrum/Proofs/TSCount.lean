module
public import Parisi.TorusSpectrum.Statements.Rank

namespace Parisi.TorusSpectrum.Proofs

open Parisi Spatial

private lemma tail_pointwise (hM : Parisi.TSMarkovStatement) (d : Dim) (L : Side) (u : ℝ)
    (hu : 0 ≤ u) (k : Torus d L) :
    (if u < |lam k| then (1 : ℝ) else 0) ≤
      Real.exp (-((d.val : ℝ) * u ^ 2)) *
        (Real.exp (u * ((d.val : ℝ) * lam k)) + Real.exp (-u * ((d.val : ℝ) * lam k))) :=
  hM (d.val : ℝ) u (lam k) (Nat.cast_nonneg _) hu

public theorem TSCount : Parisi.TSCountStatement := by
  intro hM d L u hu
  have hsum : ∑ k : Torus d L, (if u < |lam k| then (1 : ℝ) else 0) ≤
      ∑ k : Torus d L, Real.exp (-((d.val : ℝ) * u ^ 2)) *
        (Real.exp (u * ((d.val : ℝ) * lam k)) + Real.exp (-u * ((d.val : ℝ) * lam k))) :=
    Finset.sum_le_sum fun k _ => tail_pointwise hM d L u hu k
  rw [Finset.sum_boole, ← Finset.mul_sum, Finset.sum_add_distrib] at hsum
  exact hsum

end Parisi.TorusSpectrum.Proofs
