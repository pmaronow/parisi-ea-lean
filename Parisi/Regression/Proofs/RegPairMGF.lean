module
public import Parisi.Regression.Statements.Moments

namespace Parisi.Regression.Proofs

open Parisi Parisi.Local

private theorem sign_combo_sq_le (q : ℝ) (σ τ : Bool) :
    ((1 + q) * Parisi.sign σ - Parisi.sign τ) ^ 2 ≤ (|q| + 2) ^ 2 := by
  have hq : q ≤ |q| := le_abs_self q
  have hq2 : q ^ 2 = |q| ^ 2 := (sq_abs q).symm
  have h0 : 0 ≤ |q| := abs_nonneg q
  cases σ <;> cases τ <;> norm_num [Parisi.sign] <;> nlinarith

private theorem pair_eq_exp_lin (p : Parameters) (C : Radius) (s : RegSite C)
    (q : ℝ) (σ τ : Spin s.U) :
    regDouble p s q σ τ = fun g => Real.exp (lin
      (fun j => Real.sqrt (regV p s j) * ((1 + q) * Parisi.sign (σ j) - Parisi.sign (τ j))) g) := by
  funext g
  unfold regDouble Parisi.Local.incident Parisi.Local.lin regV regK
  congr 1
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun j _ => by ring

private theorem sqNorm_coeff_le (p : Parameters) (C : Radius) (s : RegSite C)
    (hrow : regRowFacts p s) (q : ℝ) (σ τ : Spin s.U) :
    Parisi.Local.sqNorm (fun j : s.U =>
      Real.sqrt (regV p s j) * ((1 + q) * Parisi.sign (σ j) - Parisi.sign (τ j)))
      ≤ (|q| + 2) ^ 2 * (p.t * C.val) := by
  obtain ⟨hV, hsum, -, -, -, -, hC⟩ := hrow
  unfold Parisi.Local.sqNorm
  calc ∑ j : s.U, (Real.sqrt (regV p s j) * ((1 + q) * Parisi.sign (σ j) - Parisi.sign (τ j))) ^ 2
      = ∑ j : s.U, regV p s j * ((1 + q) * Parisi.sign (σ j) - Parisi.sign (τ j)) ^ 2 := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [mul_pow, Real.sq_sqrt (hV j)]
    _ ≤ ∑ j : s.U, regV p s j * (|q| + 2) ^ 2 :=
        Finset.sum_le_sum fun j _ =>
          mul_le_mul_of_nonneg_left (sign_combo_sq_le q (σ j) (τ j)) (hV j)
    _ = (∑ j : s.U, regV p s j) * (|q| + 2) ^ 2 := by rw [Finset.sum_mul]
    _ = p.t * regRow s * (|q| + 2) ^ 2 := by rw [hsum]
    _ ≤ p.t * C.val * (|q| + 2) ^ 2 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hC p.ht.le) (sq_nonneg _)
    _ = (|q| + 2) ^ 2 * (p.t * C.val) := by ring

public theorem RegPairMGF : Parisi.RegPairMGFStatement := by
  intro p C s hrow hmgf q σ τ
  unfold regMGF at hmgf
  have hm := hmgf (fun j => Real.sqrt (regV p s j) * ((1 + q) * Parisi.sign (σ j) - Parisi.sign (τ j)))
  rw [pair_eq_exp_lin p C s q σ τ]
  refine ⟨hm.1, hm.2.trans_le ?_⟩
  unfold regCost
  apply Real.exp_le_exp.mpr
  have hs := sqNorm_coeff_le p C s hrow q σ τ
  unfold regT
  linarith

end Parisi.Regression.Proofs
