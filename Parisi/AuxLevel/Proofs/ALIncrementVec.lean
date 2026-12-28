module
public import Parisi.AuxLevel.Statements.Observables

namespace Parisi.AuxLevel.Proofs

private theorem measurable_increment {d : Parisi.Dim} {L : Parisi.Side} (k : ℕ)
    (x : Parisi.Torus d L) :
    Measurable (fun z : Parisi.Spatial.Inputs d L → ℝ =>
      Parisi.Spatial.increment (Parisi.Spatial.pathPart z) k x) := by
  unfold Parisi.Spatial.increment Parisi.Spatial.pathPart
  refine Finset.measurable_sum _ (fun i _ => ?_)
  by_cases h : i.val + 1 = k
  · simp only [h, ↓reduceIte]
    exact measurable_pi_apply _
  · simp only [h, ↓reduceIte]
    exact measurable_const

private theorem measurable_projectedDifference {d : Parisi.Dim} {L : Parisi.Side} (k : ℕ)
    (σ : Parisi.Spin (Parisi.Torus d L)) (i : Parisi.Torus d L) :
    Measurable (fun z : Parisi.Spatial.Inputs d L → ℝ =>
      Parisi.Spatial.projectedDifference k z σ i) := by
  unfold Parisi.Spatial.projectedDifference Parisi.Spatial.act Parisi.Spatial.signedVec
  refine Finset.measurable_sum _ (fun y _ => ?_)
  refine measurable_const.mul (measurable_const.mul ?_)
  exact (measurable_increment k y).sub (measurable_increment (k+1) y)

private theorem sign_sq_le (b : Bool) : Parisi.sign b ^ 2 ≤ 1 := by
  cases b <;> norm_num [Parisi.sign]

private theorem abs_increment_le {d : Parisi.Dim} {L : Parisi.Side} (k : ℕ)
    (x : Parisi.Torus d L) (z : Parisi.Spatial.Inputs d L → ℝ) :
    |Parisi.Spatial.increment (Parisi.Spatial.pathPart z) k x| ≤
      (Parisi.Spatial.depth d : ℝ) * ‖z‖ := by
  unfold Parisi.Spatial.increment Parisi.Spatial.pathPart
  calc |∑ i : Fin (Parisi.Spatial.depth d),
        if i.val + 1 = k then z (Sum.inr (i, x)) else 0|
      ≤ ∑ i : Fin (Parisi.Spatial.depth d),
          |if i.val + 1 = k then z (Sum.inr (i, x)) else 0| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin (Parisi.Spatial.depth d), ‖z‖ := by
        refine Finset.sum_le_sum (fun i _ => ?_)
        by_cases h : i.val + 1 = k
        · simp only [h, ↓reduceIte]
          rw [← Real.norm_eq_abs]
          exact norm_le_pi_norm z _
        · simp only [h, ↓reduceIte, abs_zero]
          exact norm_nonneg _
    _ = (Parisi.Spatial.depth d : ℝ) * ‖z‖ := by
        simp [Finset.sum_const, Finset.card_univ]

private theorem sizeSq_projectedDifference_le {d : Parisi.Dim} {L : Parisi.Side}
    (hSF : Parisi.Spatial.SpectrumFacts d L) (k : ℕ) (σ : Parisi.Spin (Parisi.Torus d L))
    (z : Parisi.Spatial.Inputs d L → ℝ) :
    Parisi.Spatial.sizeSq (Parisi.Spatial.projectedDifference k z σ) ≤
      4 * (Fintype.card (Parisi.Torus d L) : ℝ) * (Parisi.Spatial.depth d : ℝ) ^ 2 * ‖z‖ ^ 2 := by
  have hD : Parisi.Spatial.IsProjection (Parisi.Spatial.centered d L) := by
    unfold Parisi.Spatial.SpectrumFacts at hSF
    exact hSF.2.2.2.2.2.1
  have hOp := hD.2.2.1.2
  unfold Parisi.Spatial.projectedDifference
  have h1 := hOp (Parisi.Spatial.signedVec σ
    (Parisi.Spatial.increment (Parisi.Spatial.pathPart z) k -
      Parisi.Spatial.increment (Parisi.Spatial.pathPart z) (k+1)))
  rw [one_pow, one_mul] at h1
  refine le_trans h1 ?_
  have key : ∀ x : Parisi.Torus d L,
      (Parisi.sign (σ x) * (Parisi.Spatial.increment (Parisi.Spatial.pathPart z) k x -
        Parisi.Spatial.increment (Parisi.Spatial.pathPart z) (k+1) x)) ^ 2 ≤
        4 * (Parisi.Spatial.depth d : ℝ) ^ 2 * ‖z‖ ^ 2 := by
    intro x
    have hk := abs_le.mp (abs_increment_le (d := d) (L := L) k x z)
    have hk1 := abs_le.mp (abs_increment_le (d := d) (L := L) (k+1) x z)
    have hB : -(2 * (Parisi.Spatial.depth d : ℝ) * ‖z‖) ≤
        Parisi.Spatial.increment (Parisi.Spatial.pathPart z) k x -
          Parisi.Spatial.increment (Parisi.Spatial.pathPart z) (k+1) x ∧
        Parisi.Spatial.increment (Parisi.Spatial.pathPart z) k x -
          Parisi.Spatial.increment (Parisi.Spatial.pathPart z) (k+1) x ≤
          2 * (Parisi.Spatial.depth d : ℝ) * ‖z‖ :=
      ⟨by linarith [hk.1, hk.2, hk1.1, hk1.2], by linarith [hk.1, hk.2, hk1.1, hk1.2]⟩
    have hsq := sq_le_sq' hB.1 hB.2
    rw [mul_pow]
    have hs : Parisi.sign (σ x) ^ 2 ≤ 1 := sign_sq_le (σ x)
    calc Parisi.sign (σ x) ^ 2 * (Parisi.Spatial.increment (Parisi.Spatial.pathPart z) k x -
          Parisi.Spatial.increment (Parisi.Spatial.pathPart z) (k+1) x) ^ 2
        ≤ 1 * (Parisi.Spatial.increment (Parisi.Spatial.pathPart z) k x -
          Parisi.Spatial.increment (Parisi.Spatial.pathPart z) (k+1) x) ^ 2 :=
          mul_le_mul_of_nonneg_right hs (sq_nonneg _)
      _ ≤ (2 * (Parisi.Spatial.depth d : ℝ) * ‖z‖) ^ 2 := by rw [one_mul]; exact hsq
      _ = 4 * (Parisi.Spatial.depth d : ℝ) ^ 2 * ‖z‖ ^ 2 := by ring
  calc Parisi.Spatial.sizeSq (Parisi.Spatial.signedVec σ
          (Parisi.Spatial.increment (Parisi.Spatial.pathPart z) k -
            Parisi.Spatial.increment (Parisi.Spatial.pathPart z) (k+1)))
      = ∑ x : Parisi.Torus d L, (Parisi.sign (σ x) *
          (Parisi.Spatial.increment (Parisi.Spatial.pathPart z) k x -
            Parisi.Spatial.increment (Parisi.Spatial.pathPart z) (k+1) x)) ^ 2 := rfl
    _ ≤ ∑ _x : Parisi.Torus d L, 4 * (Parisi.Spatial.depth d : ℝ) ^ 2 * ‖z‖ ^ 2 :=
        Finset.sum_le_sum (fun x _ => key x)
    _ = (Fintype.card (Parisi.Torus d L) : ℝ) * (4 * (Parisi.Spatial.depth d : ℝ) ^ 2 * ‖z‖ ^ 2) := by
        simp [Finset.sum_const, Finset.card_univ]
    _ = 4 * (Fintype.card (Parisi.Torus d L) : ℝ) * (Parisi.Spatial.depth d : ℝ) ^ 2 * ‖z‖ ^ 2 := by
        ring

public theorem ALIncrementVec : Parisi.ALIncrementVecStatement := by
  unfold Parisi.ALIncrementVecStatement
  intro d L hSF k σ
  unfold Parisi.alVecBound
  refine ⟨fun i => measurable_projectedDifference k σ i, ?_⟩
  have hN : (0 : ℝ) < (Fintype.card (Parisi.Torus d L) : ℝ) := by
    exact_mod_cast Fintype.card_pos_iff.mpr ⟨0⟩
  refine ⟨4 * (Fintype.card (Parisi.Torus d L) : ℝ) * ((Parisi.Spatial.depth d : ℝ) + 1) ^ 2,
    mul_pos (mul_pos (by norm_num) hN) (by positivity), ?_⟩
  intro z
  have hD0 : (0 : ℝ) ≤ (Parisi.Spatial.depth d : ℝ) := Nat.cast_nonneg _
  have hn : (0 : ℝ) ≤ ‖z‖ := norm_nonneg z
  have hDsq : (Parisi.Spatial.depth d : ℝ) ^ 2 ≤ ((Parisi.Spatial.depth d : ℝ) + 1) ^ 2 := by
    nlinarith
  have hnsq : ‖z‖ ^ 2 ≤ (1 + ‖z‖) ^ 2 := by nlinarith
  calc Parisi.Spatial.sizeSq (Parisi.Spatial.projectedDifference k z σ)
      ≤ 4 * (Fintype.card (Parisi.Torus d L) : ℝ) * (Parisi.Spatial.depth d : ℝ) ^ 2 * ‖z‖ ^ 2 :=
        sizeSq_projectedDifference_le hSF k σ z
    _ = (4 * (Fintype.card (Parisi.Torus d L) : ℝ)) *
          ((Parisi.Spatial.depth d : ℝ) ^ 2 * ‖z‖ ^ 2) := by ring
    _ ≤ (4 * (Fintype.card (Parisi.Torus d L) : ℝ)) *
          (((Parisi.Spatial.depth d : ℝ) + 1) ^ 2 * (1 + ‖z‖) ^ 2) :=
        mul_le_mul_of_nonneg_left (mul_le_mul hDsq hnsq (sq_nonneg _) (sq_nonneg _))
          (by positivity)
    _ = 4 * (Fintype.card (Parisi.Torus d L) : ℝ) * ((Parisi.Spatial.depth d : ℝ) + 1) ^ 2 *
          (1 + ‖z‖) ^ 2 := by ring

end Parisi.AuxLevel.Proofs
