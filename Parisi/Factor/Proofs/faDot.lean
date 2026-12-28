module
public import Parisi.Factor.Statements.Comparison

namespace Parisi.Factor.Proofs

open Parisi Parisi.Local

private theorem faDot_lin_sub {V : Type} [Fintype V] (a u v : V → ℝ) :
    lin a u - lin a v = lin a (u - v) := by
  unfold lin
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Pi.sub_apply, mul_sub]

private theorem faDot_lin_sq_le {V : Type} [Fintype V] (a z : V → ℝ) :
    (lin a z) ^ 2 ≤ sqNorm a * sqNorm z := by
  unfold lin sqNorm
  exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ a z

private theorem faDot_sqNorm_nonneg {V : Type} [Fintype V] (a : V → ℝ) : 0 ≤ sqNorm a := by
  unfold sqNorm
  exact Finset.sum_nonneg fun i _ => sq_nonneg (a i)

public theorem faDot : Parisi.faDotStatement := by
  unfold Parisi.faDotStatement
  intro V _ _ s W hW a x y
  have h2 : (lin a (W x) - lin a (W y)) ^ 2 ≤ sqNorm a * sqNorm (W x - W y) := by
    rw [faDot_lin_sub a (W x) (W y)]
    exact faDot_lin_sq_le a _
  have h3 : sqNorm a * sqNorm (W x - W y) ≤ sqNorm a * (s ^ 2 * sqNorm (x - y)) :=
    mul_le_mul_of_nonneg_left (hW x y) (faDot_sqNorm_nonneg a)
  calc (lin a (W x) - lin a (W y)) ^ 2
      ≤ sqNorm a * sqNorm (W x - W y) := h2
    _ ≤ sqNorm a * (s ^ 2 * sqNorm (x - y)) := h3
    _ = (s ^ 2 * sqNorm a) * sqNorm (x - y) := by ring

end Parisi.Factor.Proofs
