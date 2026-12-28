module
public import Parisi.PinCoefficients.Statements.Expansion

namespace Parisi.PinCoefficients.Proofs

open Parisi Parisi.PC Finset

private theorem pcExpMax_key {α : Type} (B : Finset α) (h : Finset α → ℝ)
    (h0 : h ∅ = 1) (hnn : ∀ S, 0 ≤ h S) (q j : ℕ) (A : Finset α) (hA : A ⊆ B)
    (hs : j ≤ q ∨ (j = q+1 ∧ A = ∅)) (D : Fin j → Finset α) (hD : ∀ l, D l ⊆ B) :
    h A * (∏ l, h (D l)) ≤ ∑ S ∈ B.powerset, h S ^ (q+1) := by
  obtain ⟨T, hT, hmax⟩ :=
    Finset.exists_max_image B.powerset h ⟨∅, Finset.empty_mem_powerset B⟩
  have hM1 : 1 ≤ h T := by
    have := hmax ∅ (Finset.empty_mem_powerset B)
    rw [h0] at this
    exact this
  have hMnn : 0 ≤ h T := le_trans zero_le_one hM1
  have hA' : h A ≤ h T := hmax A (Finset.mem_powerset.2 hA)
  have hD' : ∀ l, h (D l) ≤ h T := fun l => hmax _ (Finset.mem_powerset.2 (hD l))
  have hprod : ∏ l, h (D l) ≤ ∏ _l : Fin j, h T :=
    Finset.prod_le_prod₀ (fun l _ => hnn (D l)) (fun l _ => hD' l)
  have hconst : ∏ _l : Fin j, h T = h T ^ j := by
    simp [Finset.prod_const, Fintype.card_fin]
  have hsum : h T ^ (q+1) ≤ ∑ S ∈ B.powerset, h S ^ (q+1) :=
    Finset.single_le_sum (f := fun S => h S ^ (q+1))
      (fun S _ => pow_nonneg (hnn S) _) hT
  rcases hs with hj | ⟨hj, hA0⟩
  · have hnonneg : 0 ≤ ∏ l, h (D l) := Finset.prod_nonneg (fun l _ => hnn _)
    calc h A * (∏ l, h (D l)) ≤ h T * h T ^ j := by
          rw [← hconst]
          exact mul_le_mul hA' hprod hnonneg hMnn
      _ = h T ^ (j+1) := by ring
      _ ≤ h T ^ (q+1) := pow_le_pow_right₀ hM1 (by omega)
      _ ≤ _ := hsum
  · subst hA0
    subst hj
    rw [h0, one_mul]
    calc ∏ l, h (D l) ≤ ∏ _l : Fin (q+1), h T := hprod
      _ = h T ^ (q+1) := by simp [Finset.prod_const, Fintype.card_fin]
      _ ≤ _ := hsum

public theorem PCExpMax : Parisi.PCExpMaxStatement := by
  intro d L B h h0 hnn q j A hA hs D
  exact pcExpMax_key B h h0 hnn q j A hA hs (fun l => (D l).val)
    (fun l => (D l).property.1)

end Parisi.PinCoefficients.Proofs
