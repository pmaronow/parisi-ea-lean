module
public import Parisi.AuxPath.Statements.Smooth

namespace Parisi.AuxPath.Proofs

open scoped ContDiff

section Aux

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma le_pow_of_one_le' {D : ℝ} {i : ℕ} (hD : 1 ≤ D) (hi : 1 ≤ i) : D ≤ D ^ i :=
  calc D = D ^ 1 := (pow_one D).symm
    _ ≤ D ^ i := pow_le_pow_right₀ hD hi

private lemma contDiffAt_nat {f : E → ℝ} (hf : ContDiff ℝ ∞ f) (x : E) (n : ℕ) :
    ContDiffAt ℝ n f x :=
  (hf.of_le (by exact_mod_cast le_top)).contDiffAt

private lemma ratio_deriv_bound {W : E → ℝ} (hpos : ∀ x, 0 < W x) (x : E) {i : ℕ} {c : ℝ}
    (hs : ContDiffAt ℝ i W x) (hc : ‖iteratedFDeriv ℝ i W x‖ ≤ c * W x) :
    ‖iteratedFDeriv ℝ i (fun u => (W x)⁻¹ • W u) x‖ ≤ c := by
  have hw : 0 < W x := hpos x
  rw [iteratedFDeriv_const_smul_apply' hs, norm_smul,
    Real.norm_of_nonneg (inv_nonneg.2 hw.le)]
  calc (W x)⁻¹ * ‖iteratedFDeriv ℝ i W x‖
      ≤ (W x)⁻¹ * (c * W x) := mul_le_mul_of_nonneg_left hc (inv_nonneg.2 hw.le)
    _ = c := by rw [mul_comm c, ← mul_assoc, inv_mul_cancel₀ hw.ne', one_mul]

private lemma log_iteratedFDeriv_eq {W : E → ℝ} (hpos : ∀ x, 0 < W x)
    (hG : ContDiff ℝ ∞ (fun u => Real.log (W u))) (x : E) {n : ℕ} (hn : n ≠ 0) :
    iteratedFDeriv ℝ n (fun u => Real.log (W u)) x =
      iteratedFDeriv ℝ n (fun u => Real.log ((W x)⁻¹ • W u)) x := by
  have hfun : (fun u => Real.log ((W x)⁻¹ • W u)) =
      (fun u => Real.log (W u)) - (fun _ : E => Real.log (W x)) := by
    funext u
    simp only [Pi.sub_apply, smul_eq_mul]
    rw [Real.log_mul (inv_ne_zero (hpos x).ne') (hpos u).ne', Real.log_inv]
    ring
  rw [hfun, iteratedFDeriv_sub_apply (contDiffAt_nat hG x n) contDiffAt_const,
    iteratedFDeriv_const_of_ne hn]
  simp

private lemma log_iteratedFDeriv_bound (h : Parisi.auxPathSmRatioStatement)
    {W : E → ℝ} (hW : Parisi.auxPathSmRelative W) (n : ℕ) (hn : 1 ≤ n) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖iteratedFDeriv ℝ n (fun u => Real.log (W u)) x‖ ≤ C := by
  obtain ⟨hs, hpos, hb⟩ := hW
  have hG : ContDiff ℝ ∞ (fun u => Real.log (W u)) :=
    hs.log (fun u => (hpos u).ne')
  choose c hc0 hc using hb
  set D : ℝ := 1 + ∑ i ∈ Finset.range (n + 1), c i with hDdef
  have hcD : ∀ i, i ≤ n → c i ≤ D := by
    intro i hi
    have hle : c i ≤ ∑ j ∈ Finset.range (n + 1), c j :=
      Finset.single_le_sum (fun j _ => hc0 j) (Finset.mem_range.2 (Nat.lt_succ_of_le hi))
    have : 0 ≤ (1 : ℝ) := zero_le_one
    linarith
  have hD1 : 1 ≤ D := by
    have : 0 ≤ ∑ i ∈ Finset.range (n + 1), c i :=
      Finset.sum_nonneg (fun j _ => hc0 j)
    linarith
  unfold Parisi.auxPathSmRatioStatement at h
  obtain ⟨C, hC0, hCR⟩ := h E n D hD1
  refine ⟨C, hC0, fun x => ?_⟩
  rw [log_iteratedFDeriv_eq hpos hG x (by omega)]
  refine hCR (fun u => (W x)⁻¹ • W u) x ?_ ?_ ?_ ?_
  · exact hs.const_smul _
  · intro u
    exact smul_pos (inv_pos.2 (hpos x)) (hpos u)
  · simp only [smul_eq_mul]
    exact inv_mul_cancel₀ (hpos x).ne'
  · intro i hi1 hin
    have hsi : ContDiffAt ℝ i W x := contDiffAt_nat hs x i
    calc ‖iteratedFDeriv ℝ i (fun u => (W x)⁻¹ • W u) x‖
        ≤ c i := ratio_deriv_bound hpos x hsi (hc i x)
      _ ≤ D := hcD i hin
      _ ≤ D ^ i := le_pow_of_one_le' hD1 hi1

end Aux

public theorem auxPathSmLog : Parisi.auxPathSmLogStatement := by
  unfold Parisi.auxPathSmLogStatement
  intro h E _ _ W m hm hW
  have hG : ContDiff ℝ ∞ (fun u => Real.log (W u)) :=
    hW.1.log (fun u => (hW.2.1 u).ne')
  unfold Parisi.auxPathSmBounded
  refine ⟨hG.div_const m, ?_⟩
  intro n hn
  obtain ⟨C, hC0, hC⟩ := log_iteratedFDeriv_bound h hW n hn
  refine ⟨‖m⁻¹‖ * C, mul_nonneg (norm_nonneg _) hC0, fun x => ?_⟩
  have hfun : (fun x => Real.log (W x) / m) = fun x => m⁻¹ • Real.log (W x) := by
    funext x
    rw [smul_eq_mul, div_eq_inv_mul]
  rw [hfun, iteratedFDeriv_const_smul_apply' (contDiffAt_nat hG x n), norm_smul]
  exact mul_le_mul_of_nonneg_left (hC x) (norm_nonneg _)

end Parisi.AuxPath.Proofs
