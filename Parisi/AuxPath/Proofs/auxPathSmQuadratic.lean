module
public import Parisi.AuxPath.Statements.Smooth

namespace Parisi.AuxPath.Proofs

open Finset

private lemma coord_hasDerivAt {I : Type} [Fintype I] (z v : I → ℝ) (i : I) (t : ℝ) :
    HasDerivAt (fun s : ℝ => (z + s • v) i) (v i) t := by
  have h : HasDerivAt (fun s : ℝ => z i + s * v i) (v i) t := by
    simpa using ((hasDerivAt_id' t).mul_const (v i)).const_add (z i)
  simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using h

private lemma halfSq_hasDerivAt {I : Type} [Fintype I] (z v : I → ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => (∑ i, ((z + s • v) i) ^ 2) / 2)
      (∑ i, ((z + t • v) i) * v i) t := by
  have h2 : HasDerivAt (fun s : ℝ => ∑ i, ((z + s • v) i) ^ 2)
      (∑ i, ((2 : ℕ) : ℝ) * ((z + t • v) i) ^ (2 - 1) * v i) t :=
    HasDerivAt.fun_sum (fun i _ => (coord_hasDerivAt z v i t).pow 2)
  convert h2.div_const 2 using 1
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  norm_num
  ring

private lemma firstDeriv_hasDerivAt {I : Type} [Fintype I] (z v : I → ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => ∑ i, ((z + s • v) i) * v i) (∑ i, v i ^ 2) t := by
  have h : HasDerivAt (fun s : ℝ => ∑ i, ((z + s • v) i) * v i)
      (∑ i, v i * v i) t :=
    HasDerivAt.fun_sum (fun i _ => (coord_hasDerivAt z v i t).mul_const (v i))
  convert h using 1
  exact Finset.sum_congr rfl fun i _ => (sq (v i))

public theorem auxPathSmQuadratic : Parisi.auxPathSmQuadraticStatement := by
  unfold Parisi.auxPathSmQuadraticStatement
  intro I _ z v
  have hfun : deriv (fun t : ℝ => (∑ i, ((z + t • v) i) ^ 2) / 2) =
      fun t => ∑ i, ((z + t • v) i) * v i :=
    funext fun t => (halfSq_hasDerivAt z v t).deriv
  rw [hfun]
  exact (firstDeriv_hasDerivAt z v 0).deriv

end Parisi.AuxPath.Proofs
