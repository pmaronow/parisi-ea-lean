module
public import Parisi.Branch.Statements.Field

namespace Parisi.Branch.Proofs

private theorem bs_errorFactor_nonneg (n : ℕ) : 0 ≤ Parisi.Branch.errorFactor n := by
  unfold Parisi.Branch.errorFactor
  positivity

private theorem bs_arg_nonneg {ε : ℝ} (hε : 0 < ε) (h : ℝ) :
    0 ≤ Parisi.Branch.arg ε h := by
  unfold Parisi.Branch.arg
  exact mul_nonneg hε.le (Real.exp_pos _).le

private theorem bs_real_bound (c m M s : ℝ) (hc : 0 ≤ c) (hm : m ^ 2 ≤ M) :
    c * (s * m) ^ 2 ≤ c * M * s ^ 2 := by
  have h1 : (s * m) ^ 2 = s ^ 2 * m ^ 2 := by ring
  have h2 : s ^ 2 * m ^ 2 ≤ s ^ 2 * M := mul_le_mul_of_nonneg_left hm (sq_nonneg s)
  have h3 : c * (s * m) ^ 2 ≤ c * (s ^ 2 * M) := by
    rw [h1]
    exact mul_le_mul_of_nonneg_left h2 hc
  calc c * (s * m) ^ 2 ≤ c * (s ^ 2 * M) := h3
    _ = c * M * s ^ 2 := by ring

private theorem bs_site_bound {n : ℕ} (x : Parisi.Branch.Site n)
    (hbd : x.bounds) (hmom : x.moments) (hfin : x.finiteData)
    {ε : ℝ} (hε : 0 < ε) (h : ℝ) (a : x.A) (g : x.G) :
    ‖x.Q a g (Parisi.Branch.arg ε h) - x.c a g false -
        (Parisi.Branch.arg ε h : ℂ) * x.c a g true‖ ≤
      (x.d.B * Parisi.Branch.errorFactor n * x.major a g) * Parisi.Branch.arg ε h ^ 2 := by
  have hB : 0 ≤ x.d.B := hbd.1
  have hs : 0 ≤ Parisi.Branch.arg ε h := bs_arg_nonneg hε h
  have hT : ∀ s : ℝ, 0 ≤ s →
      ‖Parisi.Branch.response (x.w a g) (x.M g) (x.E g) s - Parisi.Branch.coeff (x.w a g) (x.M g) (x.E g) false -
          (s : ℂ) * Parisi.Branch.coeff (x.w a g) (x.M g) (x.E g) true‖ ≤
        x.d.B * Parisi.Branch.errorFactor n * (s * Parisi.Branch.avg (x.w a g) (x.M g)) ^ 2 :=
    fun s hs' => ((hfin a g).2 s hs').2
  have ht := hT (Parisi.Branch.arg ε h) hs
  have hc : 0 ≤ x.d.B * Parisi.Branch.errorFactor n :=
    mul_nonneg hB (bs_errorFactor_nonneg n)
  have key := bs_real_bound (x.d.B * Parisi.Branch.errorFactor n)
    (Parisi.Branch.avg (x.w a g) (x.M g)) (x.major a g) (Parisi.Branch.arg ε h) hc
    ((hmom.1 a g).2.2)
  exact le_trans ht key

public theorem BranchScaleError : Parisi.BranchScaleErrorStatement := by
  unfold Parisi.BranchScaleErrorStatement
  intro n x hbd hmom hfin ε hε a g h
  exact bs_site_bound x hbd hmom hfin hε h a g

end Parisi.Branch.Proofs
