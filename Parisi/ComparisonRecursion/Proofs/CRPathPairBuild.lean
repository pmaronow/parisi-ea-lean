module
public import Parisi.ComparisonRecursion.Statements.Path

namespace Parisi.ComparisonRecursion.Proofs

open Parisi Parisi.Spatial Parisi.Contracts

private theorem row_eq_of_u_eq {d : Dim} {L : Side} (s : Torus d L) (a b : ℕ)
    (σ τ : Config d L) (h : Parisi.u σ a b = Parisi.u τ a b) :
    row s a b σ = row s a b τ := by
  funext x
  simp only [row, raw, phiDiff, h]

private theorem crPower_first {d : Dim} {L : Side} (b s : Torus d L) (m k : ℕ)
    (z : ℕ × ℕ) (h1 : z.1 < k) (h2 : z.2 < k) : First k (crPower b s m z) := by
  intro σ τ hστ
  have hu : Parisi.u σ z.2 z.1 = Parisi.u τ z.2 z.1 := by
    funext x
    unfold Parisi.u
    rw [hστ z.2 h2, hστ z.1 h1]
  show |row s z.2 z.1 σ b| ^ (2 * m) = |row s z.2 z.1 τ b| ^ (2 * m)
  rw [row_eq_of_u_eq s z.2 z.1 σ τ hu]

private theorem lt_of_mem_crPairs {k : ℕ} {z : ℕ × ℕ} (hz : z ∈ crPairs k) :
    z.1 < k ∧ z.2 < k ∧ z.2 < z.1 := by
  unfold crPairs at hz
  obtain ⟨hp, hlt⟩ := Finset.mem_filter.mp hz
  obtain ⟨h1, h2⟩ := Finset.mem_product.mp hp
  exact ⟨Finset.mem_range.mp h1, Finset.mem_range.mp h2, hlt⟩

public theorem CRPathPairBuild : Parisi.CRPathPairBuildStatement := by
  intro hMarg hTrans hMom hPin p d L B c A K m n v R hcase b s hmove i θ hθ z hz
  obtain ⟨hz1, hz2, hzlt⟩ := lt_of_mem_crPairs hz
  obtain ⟨C, hC0, hCK, hS⟩ := hcase.data.scoreB
  have hConst : C ≤ budget d K m := le_trans hCK hcase.num.constant
  have hF2 : First 2 (crPower b s m (1, 0)) :=
    crPower_first b s m 2 (1, 0) (by norm_num) (by norm_num)
  have hNonneg : ∀ σ, 0 ≤ crPower b s m (1, 0) σ := fun σ =>
    pow_nonneg (abs_nonneg _) _
  have hAlong : along p i B b s (crPower b s m (1, 0)) θ ≤
      C * expect p i B (crPower b s m (1, 0)) :=
    (hS i B b s hmove.ne).2 (crPower b s m (1, 0)) hF2 hNonneg θ hθ
  have hPinT : expect p i B (crPower b s m (1, 0)) ≤
      budget d K m ^ 3 * Real.rpow d.val (-(m : ℝ)) :=
    hPin hTrans hMom p d L B c A K m n v R hcase b s hmove i
  have hMargAlong : along p i B b s (crPower b s m z) θ =
      along p i B b s (crPower b s m (1, 0)) θ := by
    unfold along markedAverage
    congr 1
    funext ω
    exact hMarg d L b s m z hzlt _
  have hB : 0 ≤ budget d K m := by
    unfold budget
    exact Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hR : 0 ≤ Real.rpow d.val (-(m : ℝ)) :=
    Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hX : 0 ≤ budget d K m ^ 3 * Real.rpow d.val (-(m : ℝ)) :=
    mul_nonneg (pow_nonneg hB 3) hR
  have h1 : C * expect p i B (crPower b s m (1, 0)) ≤
      C * (budget d K m ^ 3 * Real.rpow d.val (-(m : ℝ))) :=
    mul_le_mul_of_nonneg_left hPinT hC0.le
  have h2 : C * (budget d K m ^ 3 * Real.rpow d.val (-(m : ℝ))) ≤
      budget d K m * (budget d K m ^ 3 * Real.rpow d.val (-(m : ℝ))) :=
    mul_le_mul_of_nonneg_right hConst hX
  have h3 : budget d K m * (budget d K m ^ 3 * Real.rpow d.val (-(m : ℝ))) =
      budget d K m ^ 4 * Real.rpow d.val (-(m : ℝ)) := by ring
  refine ⟨crPower_first b s m (n + 4 * m) z hz1 hz2, ?_⟩
  rw [hMargAlong]
  exact hAlong.trans (h1.trans (h2.trans h3.le))

end Parisi.ComparisonRecursion.Proofs
