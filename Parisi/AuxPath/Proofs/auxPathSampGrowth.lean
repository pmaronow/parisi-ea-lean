module
public import Parisi.AuxPath.Statements.Sampling

namespace Parisi.AuxPath.Proofs

private theorem abs_sign_le_one (b : Bool) : |Parisi.sign b| ≤ 1 := by
  cases b <;> simp [Parisi.sign]

private theorem posAt_zero_full {d : Dim} {L : Side} (s : ℝ) (w : Fin (Spatial.depth d) → Spatial.Vec d L)
    (a : Torus d L) :
    posAt s 0 w (Spatial.depth d) a = s * Real.sqrt (Spatial.delta d) * ∑ i, w i a := by
  simp [posAt, Fin.is_lt]

private theorem twist_bound_aux {ι V : Type} [Fintype ι] [Fintype V] (c : ℝ) (w : ι → V → ℝ)
    (g : V → ℝ) (hg : ∀ y, |g y| ≤ 1) :
    |∑ y, (c * ∑ i, w i y) * g y| ≤ |c| * ∑ i, ∑ y, |w i y| := by
  have step : ∀ y, |(c * ∑ i, w i y) * g y| ≤ |c| * ∑ i, |w i y| := by
    intro y
    rw [abs_mul, abs_mul]
    have h1 : |∑ i, w i y| ≤ ∑ i, |w i y| := Finset.abs_sum_le_sum_abs _ _
    have h0 : 0 ≤ |c| * |∑ i, w i y| := by positivity
    have h2 : |c| * |∑ i, w i y| * |g y| ≤ |c| * |∑ i, w i y| :=
      mul_le_of_le_one_right h0 (hg y)
    have h3 : |c| * |∑ i, w i y| ≤ |c| * ∑ i, |w i y| :=
      mul_le_mul_of_nonneg_left h1 (abs_nonneg c)
    linarith
  calc |∑ y, (c * ∑ i, w i y) * g y|
      ≤ ∑ y, |(c * ∑ i, w i y) * g y| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ y, |c| * ∑ i, |w i y| := Finset.sum_le_sum fun y _ => step y
    _ = |c| * ∑ i, ∑ y, |w i y| := by
        simp only [Finset.mul_sum]
        exact Finset.sum_comm

private theorem budget_aux {ι V : Type} [Fintype ι] [Fintype V] (k : ℝ) (w : ι → V → ℝ) :
    |k| * ∑ i, ∑ y, |w i y| ≤ ∑ i, |k| * (1 + ∑ y, |w i y|) := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg k)
  linarith

public theorem auxPathSampGrowth : Parisi.auxPathSampGrowthStatement := by
  unfold Parisi.auxPathSampGrowthStatement
  intro d L H s F hF t
  obtain ⟨_, _, hFb⟩ := hF
  refine ⟨∑ ρ, |H ρ| + |t|, fun w σ => ?_⟩
  have hHb : |H σ| ≤ ∑ ρ, |H ρ| :=
    Finset.single_le_sum (f := fun ρ => |H ρ|) (fun _ _ => abs_nonneg _) (Finset.mem_univ σ)
  have htF : |t * F w σ| ≤ |t| := by
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg t) (hFb w σ)
  have hTw : |∑ y, (s * Real.sqrt (Spatial.delta d) * ∑ i, w i y) * Parisi.sign (σ y)|
      ≤ |s * Real.sqrt (Spatial.delta d)| * ∑ i, ∑ y, |w i y| :=
    twist_bound_aux _ w (fun y => Parisi.sign (σ y)) (fun y => abs_sign_le_one (σ y))
  have hB : |s * Real.sqrt (Spatial.delta d)| * ∑ i, ∑ y, |w i y|
      ≤ ∑ i, |s * Real.sqrt (Spatial.delta d)| * (1 + ∑ y, |w i y|) :=
    budget_aux _ w
  have hE : endEnergy H (posAt s 0 w (Spatial.depth d)) σ
      = H σ + ∑ y, (s * Real.sqrt (Spatial.delta d) * ∑ i, w i y) * Parisi.sign (σ y) := by
    simp only [endEnergy, Spatial.twist, posAt_zero_full, one_mul]
  have hbudget : ∑ i, sampBudget d L s (w i)
      = ∑ i, |s * Real.sqrt (Spatial.delta d)| * (1 + ∑ y, |w i y|) := rfl
  rw [hE, hbudget]
  refine (abs_add_three _ _ _).trans ?_
  linarith

end Parisi.AuxPath.Proofs
