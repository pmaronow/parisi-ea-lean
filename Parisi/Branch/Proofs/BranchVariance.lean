module
public import Parisi.Branch.Statements.Moment

namespace Parisi.Branch.Proofs

open Parisi Parisi.Local

private lemma sign_sq_one_bv (s : Bool) : Parisi.sign s ^ 2 = 1 := by
  cases s <;> norm_num [Parisi.sign]

private lemma sum_outside_eq_bv {V : Type} [Fintype V] [DecidableEq V] (i : V) (f : V → ℝ)
    (h0 : f i = 0) :
    ∑ j : {j : V // j ≠ i}, f j.val = ∑ j, f j := by
  rw [Fintype.sum_eq_add_sum_subtype_ne f i, h0, zero_add]

private noncomputable def branchVec {n : ℕ} (x : Parisi.Branch.Site n) (τ : x.X) : x.G :=
  fun j => Real.sqrt (x.d.p.t * x.D.K x.i j.val) * Parisi.sign (τ j)

public theorem BranchVariance : Parisi.BranchVarianceStatement := by
  unfold Parisi.BranchVarianceStatement
  intro n x τ
  refine ⟨branchVec x τ, fun g => ?_, ?_⟩
  · show Parisi.Local.incident x.d.p x.D.K x.i g τ = Parisi.Local.lin (branchVec x τ) g
    simp only [Parisi.Local.incident, Parisi.Local.lin, branchVec]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  · have hK := x.D.valid
    have hsq : ∀ j : {j : x.D.V // j ≠ x.i},
        (branchVec x τ j) ^ 2 = x.d.p.t * x.D.K x.i j.val := by
      intro j
      show (Real.sqrt (x.d.p.t * x.D.K x.i j.val) * Parisi.sign (τ j)) ^ 2
        = x.d.p.t * x.D.K x.i j.val
      rw [mul_pow, Real.sq_sqrt (mul_nonneg (le_of_lt x.d.p.ht) (hK.2.1 x.i j.val)),
        sign_sq_one_bv, mul_one]
    have hs : ∑ j : {j : x.D.V // j ≠ x.i}, x.d.p.t * x.D.K x.i j.val
        = ∑ j, x.d.p.t * x.D.K x.i j :=
      sum_outside_eq_bv x.i (fun j => x.d.p.t * x.D.K x.i j) (by simp [hK.2.2 x.i])
    show ∑ j : {j : x.D.V // j ≠ x.i}, (branchVec x τ j) ^ 2 = x.d.p.t * Parisi.Local.row x.D.K x.i
    simp only [hsq]
    rw [hs, ← Finset.mul_sum]
    rfl

end Parisi.Branch.Proofs
