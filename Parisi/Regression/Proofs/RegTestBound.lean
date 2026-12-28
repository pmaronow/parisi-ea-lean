module
public import Parisi.Regression.Statements.Tests
public import Mathlib.Algebra.Order.Ring.Abs
public import Mathlib.Analysis.Normed.Group.Bounded
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.MetricSpace.Lipschitz
public import Mathlib.Topology.MetricSpace.Pseudo.Pi

namespace Parisi.Regression.Proofs

private lemma sqNorm_sub_le_card_mul_dist {n : ℕ} (x y : Parisi.Local.Pairs n → ℝ) :
    Parisi.Local.sqNorm (x - y) ≤ (Fintype.card (Parisi.Local.Pairs n) : ℝ) * dist x y ^ 2 := by
  unfold Parisi.Local.sqNorm
  have hterm : ∀ j : Parisi.Local.Pairs n, (x - y) j ^ 2 ≤ dist x y ^ 2 := by
    intro j
    have h1 : dist (x j) (y j) ≤ dist x y := dist_le_pi_dist x y j
    rw [Real.dist_eq] at h1
    have h0 : 0 ≤ dist x y := dist_nonneg
    have h2 : (x - y) j ^ 2 = |x j - y j| ^ 2 := by
      rw [Pi.sub_apply, sq_abs]
    rw [h2]
    exact pow_le_pow_left₀ (abs_nonneg _) h1 2
  calc ∑ j, (x - y) j ^ 2 ≤ ∑ _j : Parisi.Local.Pairs n, dist x y ^ 2 :=
        Finset.sum_le_sum fun j _ => hterm j
    _ = (Fintype.card (Parisi.Local.Pairs n) : ℝ) * dist x y ^ 2 := by
        simp [Finset.sum_const, nsmul_eq_mul]

private lemma lip_dist_le {n : ℕ} {L : ℝ} (hL : 0 ≤ L) {F : Parisi.Local.Test n}
    (hF : Parisi.Local.lip L F) (x y : Parisi.Local.Pairs n → ℝ) :
    dist (F x) (F y) ≤ L * ((Fintype.card (Parisi.Local.Pairs n) : ℝ) + 1) * dist x y := by
  have hd : 0 ≤ dist x y := dist_nonneg
  have hN : (0 : ℝ) ≤ (Fintype.card (Parisi.Local.Pairs n) : ℝ) := Nat.cast_nonneg _
  have h1 : (F x - F y) ^ 2 ≤ L ^ 2 * Parisi.Local.sqNorm (x - y) := hF x y
  have h2 := sqNorm_sub_le_card_mul_dist x y
  have hNN : (Fintype.card (Parisi.Local.Pairs n) : ℝ)
      ≤ ((Fintype.card (Parisi.Local.Pairs n) : ℝ) + 1) ^ 2 := by
    nlinarith
  have hb : 0 ≤ L * ((Fintype.card (Parisi.Local.Pairs n) : ℝ) + 1) * dist x y := by
    have : 0 ≤ (Fintype.card (Parisi.Local.Pairs n) : ℝ) + 1 := by linarith
    positivity
  rw [Real.dist_eq]
  apply abs_le_of_sq_le_sq _ hb
  calc (F x - F y) ^ 2
      ≤ L ^ 2 * Parisi.Local.sqNorm (x - y) := h1
    _ ≤ L ^ 2 * ((Fintype.card (Parisi.Local.Pairs n) : ℝ) * dist x y ^ 2) :=
        mul_le_mul_of_nonneg_left h2 (sq_nonneg L)
    _ ≤ L ^ 2 * (((Fintype.card (Parisi.Local.Pairs n) : ℝ) + 1) ^ 2 * dist x y ^ 2) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hNN (sq_nonneg _)) (sq_nonneg L)
    _ = (L * ((Fintype.card (Parisi.Local.Pairs n) : ℝ) + 1) * dist x y) ^ 2 := by ring

private lemma lip_continuous {n : ℕ} {L : ℝ} (hL : 0 ≤ L) {F : Parisi.Local.Test n}
    (hF : Parisi.Local.lip L F) : Continuous F :=
  LipschitzWith.continuous
    (LipschitzWith.of_dist_le' (fun x y => lip_dist_le hL hF x y))

public theorem RegTestBound : Parisi.RegTestBoundStatement := by
  unfold Parisi.RegTestBoundStatement
  intro C n F L hL hF
  have hc : Continuous F := lip_continuous hL hF
  have hcompact : IsCompact
      (Set.univ.pi fun _ : Parisi.Local.Pairs n => Set.Icc (-C.val) C.val) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  obtain ⟨B, hB⟩ := hcompact.exists_bound_of_continuousOn hc.continuousOn
  unfold Parisi.regTestBound
  refine ⟨max B 0, hc, le_max_right _ _, fun u hu => ?_⟩
  have hmem : u ∈ Set.univ.pi fun _ : Parisi.Local.Pairs n => Set.Icc (-C.val) C.val :=
    Set.mem_univ_pi.mpr fun j => abs_le.mp (hu j)
  have hbound := hB u hmem
  rw [Real.norm_eq_abs] at hbound
  exact hbound.trans (le_max_left _ _)

end Parisi.Regression.Proofs
