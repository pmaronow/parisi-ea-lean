module
public import Parisi.AuxLevel.Statements.Regularity

namespace Parisi.AuxLevel.Proofs

open Parisi Parisi.Spatial

private noncomputable def alIntercept (d : Dim) (L : Side) : ℝ :=
  ∑ n ∈ Finset.range (levels d), |backward (0 : ALTable d L) 1 n 0|

private theorem intercept_nonneg (d : Dim) (L : Side) : 0 ≤ alIntercept d L :=
  Finset.sum_nonneg (fun _n _ => abs_nonneg _)

private theorem intercept_le (d : Dim) (L : Side) (k : ℕ) (hk : k ∈ Finset.range (levels d)) :
    |backward (0 : ALTable d L) 1 (depth d - k) 0| ≤ alIntercept d L := by
  have hlt : depth d - k < levels d := by
    have h1 := Finset.mem_range.mp hk
    have hlev : levels d = depth d + 1 := rfl
    omega
  exact Finset.single_le_sum (f := fun n => |backward (0 : ALTable d L) 1 n 0|)
    (fun _n _ => abs_nonneg _) (Finset.mem_range.mpr hlt)

private theorem level_bound (d : Dim) (L : Side) (n : ℕ) (hn : alLip n d L) (E : ALTable d L)
    (v : Vec d L) :
    |backward E 1 n v| ≤ |backward (0 : ALTable d L) 1 n 0| + (‖E‖ + alN d L * ‖v‖) := by
  have h := hn E 0 v 0
  simp only [sub_zero] at h
  have key := abs_add_le (backward E 1 n v - backward (0 : ALTable d L) 1 n 0)
    (backward (0 : ALTable d L) 1 n 0)
  rw [sub_add_cancel] at key
  linarith

private theorem abs_avg_le (n : ℕ) (f : ℕ → ℝ) (c : ℝ) (hn : (0 : ℝ) < (n : ℝ))
    (h : ∀ k ∈ Finset.range n, |f k| ≤ c) :
    |(∑ k ∈ Finset.range n, f k) / (n : ℝ)| ≤ c := by
  rw [abs_div, abs_of_pos hn, div_le_iff₀ hn]
  calc |∑ k ∈ Finset.range n, f k| ≤ ∑ k ∈ Finset.range n, |f k| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k ∈ Finset.range n, c := Finset.sum_le_sum h
    _ = c * (n : ℝ) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_comm]

public theorem ALPathGrowth : Parisi.ALPathGrowthStatement := by
  unfold Parisi.ALPathGrowthStatement
  intro p d L hbound hlip σ
  unfold alInputBounds at hbound
  obtain ⟨C, hC, hb⟩ := hbound
  have hN : 0 ≤ alN d L := by unfold alN; positivity
  have hI : 0 ≤ alIntercept d L := intercept_nonneg d L
  have hlev : (0 : ℝ) < (levels d : ℝ) := by unfold levels; positivity
  refine ⟨(3 + alN d L) * C + alIntercept d L + 1, ?_, ?_⟩
  · have := mul_nonneg (by linarith : (0 : ℝ) ≤ 3 + alN d L) hC.le
    linarith
  intro z
  obtain ⟨hE, hX, hT⟩ := hb z
  have hz0 : 0 ≤ ‖z‖ := norm_nonneg z
  have hIz : 0 ≤ alIntercept d L * ‖z‖ := mul_nonneg hI hz0
  have hNC : 0 ≤ alN d L * C := mul_nonneg hN hC.le
  set E := profileEnergy p (torusK d L) (noisePart z) with hEdef
  set x := pathAt (pathPart z) with hxdef

  have hterm : ∀ k ∈ Finset.range (levels d),
      |backward E 1 (depth d - k) (fun a => 1 * x k a)|
        ≤ alIntercept d L + (1 + alN d L) * (C * ‖z‖) := by
    intro k hk
    have hv : (fun a => (1 : ℝ) * x k a) = x k := funext fun a => one_mul _
    rw [hv]
    have h1 := level_bound d L (depth d - k) (hlip (depth d - k) (Nat.sub_le _ _)) E (x k)
    have h2 : alN d L * ‖x k‖ ≤ alN d L * (C * ‖z‖) :=
      mul_le_mul_of_nonneg_left (hX k) hN
    have h3 := intercept_le d L k hk
    linarith
  have hsum : |(∑ k ∈ Finset.range (levels d), backward E 1 (depth d - k) (fun a => 1 * x k a))
      / (levels d : ℝ)| ≤ alIntercept d L + (1 + alN d L) * (C * ‖z‖) :=
    abs_avg_le (levels d) (fun k => backward E 1 (depth d - k) (fun a => 1 * x k a))
      (alIntercept d L + (1 + alN d L) * (C * ‖z‖)) hlev hterm

  have hdecomp : pathLog p 1 z σ = E σ + twist (fun _ => 1) (x (depth d)) σ
      - (∑ k ∈ Finset.range (levels d), backward E 1 (depth d - k) (fun a => 1 * x k a))
        / (levels d : ℝ) := rfl
  have hEσ : |E σ| ≤ C * ‖z‖ := by
    have h := norm_le_pi_norm E σ
    rw [Real.norm_eq_abs] at h
    linarith
  have hTσ : |twist (fun _ => 1) (x (depth d)) σ| ≤ C * ‖z‖ := hT σ
  rw [hdecomp, abs_le]
  have hEb := abs_le.mp hEσ
  have hTb := abs_le.mp hTσ
  have hSb := abs_le.mp hsum
  constructor
  · linarith [hEb.1, hEb.2, hTb.1, hTb.2, hSb.1, hSb.2]
  · linarith [hEb.1, hEb.2, hTb.1, hTb.2, hSb.1, hSb.2]

end Parisi.AuxLevel.Proofs
