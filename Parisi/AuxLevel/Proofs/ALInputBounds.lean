module
public import Parisi.AuxLevel.Statements.Regularity

namespace Parisi.AuxLevel.Proofs

open Parisi Parisi.Spatial

variable {d : Dim} {L : Side}

private theorem abs_sign_le' (s : Bool) : |sign s| ≤ 1 := by
  unfold sign
  split_ifs <;> norm_num

private theorem abs_edgeSign_le' {V : Type} (σ : Spin V) (e : Edge V) :
    |edgeSign σ e| ≤ 1 := by
  rcases e with ⟨e, -⟩
  induction e using Sym2.ind with
  | h i j =>
    simp only [edgeSign, Sym2.lift_mk]
    rw [abs_mul]
    have h1 := abs_sign_le' (σ i)
    have h2 := abs_sign_le' (σ j)
    nlinarith [abs_nonneg (sign (σ i)), abs_nonneg (sign (σ j))]

private theorem abs_feature_le' {V : Type} (σ : Spin V) (e : Features V) :
    |feature σ e| ≤ 1 := by
  rcases e with i | e
  · exact abs_sign_le' (σ i)
  · exact abs_edgeSign_le' σ e

private theorem abs_pathPart_le' (z : Inputs d L → ℝ) (i : Fin (depth d)) (x : Torus d L) :
    |pathPart z i x| ≤ ‖z‖ := by
  rw [← Real.norm_eq_abs]
  exact norm_le_pi_norm z (Sum.inr (i, x))

private theorem abs_ite_pathPart_le' (z : Inputs d L → ℝ) (k : ℕ) (i : Fin (depth d))
    (x : Torus d L) :
    |if i.val < k then pathPart z i x else 0| ≤ ‖z‖ := by
  split_ifs
  · exact abs_pathPart_le' z i x
  · rw [abs_zero]
    exact norm_nonneg z

private theorem abs_pathAt_le' (z : Inputs d L → ℝ) (k : ℕ) (x : Torus d L) :
    |pathAt (pathPart z) k x| ≤ Real.sqrt (delta d) * (depth d : ℝ) * ‖z‖ := by
  unfold pathAt
  rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
  have hs : |∑ i : Fin (depth d), (if i.val < k then pathPart z i x else 0)|
      ≤ ∑ _i : Fin (depth d), ‖z‖ :=
    (Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun i _ => abs_ite_pathPart_le' z k i x)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
  exact (mul_le_mul_of_nonneg_left hs (Real.sqrt_nonneg _)).trans_eq (by ring)

private theorem norm_pathAt_le' (z : Inputs d L → ℝ) (k : ℕ) :
    ‖pathAt (pathPart z) k‖ ≤ Real.sqrt (delta d) * (depth d : ℝ) * ‖z‖ := by
  refine (pi_norm_le_iff_of_nonneg ?_).2 fun x => ?_
  · exact mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Nat.cast_nonneg _)) (norm_nonneg _)
  · rw [Real.norm_eq_abs]
    exact abs_pathAt_le' z k x

private theorem abs_twist_le' (z : Inputs d L → ℝ) (σ : Spin (Torus d L)) :
    |twist (fun _ => 1) (pathAt (pathPart z) (depth d)) σ| ≤
      (Fintype.card (Torus d L) : ℝ) * (Real.sqrt (delta d) * (depth d : ℝ)) * ‖z‖ := by
  unfold twist
  calc |∑ x, (fun _ => (1 : ℝ)) x * pathAt (pathPart z) (depth d) x * sign (σ x)|
      ≤ ∑ x, |(fun _ => (1 : ℝ)) x * pathAt (pathPart z) (depth d) x * sign (σ x)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _x : Torus d L, Real.sqrt (delta d) * (depth d : ℝ) * ‖z‖ := by
        refine Finset.sum_le_sum fun x _ => ?_
        simp only [one_mul, abs_mul]
        exact (mul_le_of_le_one_right (abs_nonneg _) (abs_sign_le' (σ x))).trans
          (abs_pathAt_le' z (depth d) x)
    _ = (Fintype.card (Torus d L) : ℝ) * (Real.sqrt (delta d) * (depth d : ℝ)) * ‖z‖ := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        ring

private theorem abs_profileEnergy_le' (p : Parameters) (z : Inputs d L → ℝ)
    (σ : Spin (Torus d L)) :
    |profileEnergy p (torusK d L) (noisePart z) σ| ≤
      (∑ e : Features (Torus d L), |amplitudes p (torusK d L) e|) * ‖z‖ := by
  unfold profileEnergy amplitudeEnergy
  calc |∑ e, amplitudes p (torusK d L) e * noisePart z e * feature σ e|
      ≤ ∑ e, |amplitudes p (torusK d L) e * noisePart z e * feature σ e| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ e, |amplitudes p (torusK d L) e| * ‖z‖ := by
        refine Finset.sum_le_sum fun e _ => ?_
        have h1 : |noisePart z e| ≤ ‖z‖ := by
          rw [← Real.norm_eq_abs]
          exact norm_le_pi_norm z (Sum.inl e)
        have h2 := abs_feature_le' σ e
        rw [abs_mul, abs_mul]
        calc |amplitudes p (torusK d L) e| * |noisePart z e| * |feature σ e|
            ≤ |amplitudes p (torusK d L) e| * ‖z‖ * 1 :=
              mul_le_mul (mul_le_mul_of_nonneg_left h1 (abs_nonneg _)) h2
                (abs_nonneg _) (mul_nonneg (abs_nonneg _) (norm_nonneg _))
          _ = |amplitudes p (torusK d L) e| * ‖z‖ := mul_one _
    _ = (∑ e : Features (Torus d L), |amplitudes p (torusK d L) e|) * ‖z‖ := by
        rw [Finset.sum_mul]

private theorem norm_profileEnergy_le' (p : Parameters) (z : Inputs d L → ℝ) :
    ‖profileEnergy p (torusK d L) (noisePart z)‖ ≤
      (∑ e : Features (Torus d L), |amplitudes p (torusK d L) e|) * ‖z‖ := by
  refine (pi_norm_le_iff_of_nonneg ?_).2 fun σ => ?_
  · exact mul_nonneg (Finset.sum_nonneg fun e _ => abs_nonneg _) (norm_nonneg _)
  · rw [Real.norm_eq_abs]
    exact abs_profileEnergy_le' p z σ

public theorem ALInputBounds : Parisi.ALInputBoundsStatement := by
  unfold Parisi.ALInputBoundsStatement Parisi.alInputBounds
  intro p d L
  have hK1 : 0 ≤ ∑ e : Features (Torus d L), |amplitudes p (torusK d L) e| :=
    Finset.sum_nonneg fun e _ => abs_nonneg _
  have hK2 : 0 ≤ Real.sqrt (delta d) * (depth d : ℝ) := by positivity
  have hK3 : 0 ≤ (Fintype.card (Torus d L) : ℝ) * (Real.sqrt (delta d) * (depth d : ℝ)) := by
    positivity
  refine ⟨1 + (∑ e : Features (Torus d L), |amplitudes p (torusK d L) e|) +
      Real.sqrt (delta d) * (depth d : ℝ) +
      (Fintype.card (Torus d L) : ℝ) * (Real.sqrt (delta d) * (depth d : ℝ)),
    by linarith, fun z => ⟨?_, fun k => ?_, fun σ => ?_⟩⟩
  · exact (norm_profileEnergy_le' p z).trans
      (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg z))
  · exact (norm_pathAt_le' z k).trans
      (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg z))
  · exact (abs_twist_le' z σ).trans
      (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg z))

end Parisi.AuxLevel.Proofs
