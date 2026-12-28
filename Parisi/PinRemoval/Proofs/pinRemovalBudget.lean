module
public import Parisi.PinRemoval.Statements.Marks

namespace Parisi.PinRemoval.Proofs

theorem abs_sign_bool (s : Bool) : |Parisi.sign s| = 1 := by
  cases s <;> simp [Parisi.sign]

theorem abs_sign_mul_bool_le (s t : Bool) : |Parisi.sign s * Parisi.sign t| ≤ 1 :=
  le_of_eq (by rw [abs_mul, abs_sign_bool, abs_sign_bool, one_mul])

theorem abs_signed_sum_le {ι : Type} (B : Finset ι) (f g : ι → Bool) :
    |∑ x ∈ B, Parisi.sign (f x) * Parisi.sign (g x)| ≤ (B.card : ℝ) := by
  calc |∑ x ∈ B, Parisi.sign (f x) * Parisi.sign (g x)|
      ≤ ∑ x ∈ B, |Parisi.sign (f x) * Parisi.sign (g x)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _x ∈ B, (1 : ℝ) := Finset.sum_le_sum fun x _ => abs_sign_mul_bool_le _ _
    _ = (B.card : ℝ) := by simp

public theorem pinRemovalBudget : Parisi.pinRemovalBudgetStatement := by
  unfold Parisi.pinRemovalBudgetStatement
  intro d L S hδ hdk B u v
  unfold Parisi.PinRemoval.pairing
  have hδ' : 0 ≤ Parisi.Spatial.delta d := hδ.le
  have hcard : (0 : ℝ) ≤ (B.card : ℝ) := Nat.cast_nonneg _
  have key : ∀ i : Fin (Parisi.Spatial.depth d),
      |(if Parisi.Cascade.child u.2.val i = Parisi.Cascade.child v.2.val i then
          Parisi.Spatial.delta d * (∑ x ∈ B, Parisi.sign (u.1 x) * Parisi.sign (v.1 x))
        else 0)| ≤ Parisi.Spatial.delta d * (B.card : ℝ) := by
    intro i
    split_ifs
    · rw [abs_mul, abs_of_nonneg hδ']
      exact mul_le_mul_of_nonneg_left (abs_signed_sum_le B u.1 v.1) hδ'
    · rw [abs_zero]
      exact mul_nonneg hδ' hcard
  have hmul : ((Parisi.Spatial.depth d : ℕ) : ℝ) * Parisi.Spatial.delta d * (B.card : ℝ)
      ≤ Parisi.Spatial.kappa d * (B.card : ℝ) :=
    mul_le_mul_of_nonneg_right hdk.le hcard
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum fun i _ => key i).trans ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have e1 : (B.card : ℝ) * Parisi.Spatial.kappa d = Parisi.Spatial.kappa d * (B.card : ℝ) :=
    mul_comm _ _
  have e2 : ((Parisi.Spatial.depth d : ℕ) : ℝ) * (Parisi.Spatial.delta d * (B.card : ℝ))
      = ((Parisi.Spatial.depth d : ℕ) : ℝ) * Parisi.Spatial.delta d * (B.card : ℝ) :=
    by ring
  rw [e1, e2]
  exact hmul

end Parisi.PinRemoval.Proofs
