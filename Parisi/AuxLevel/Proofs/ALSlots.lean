module
public import Parisi.AuxLevel.Statements.Derivatives

namespace Parisi.AuxLevel.Proofs

open Parisi Parisi.Spatial

variable {d : Dim} {L : Side}

theorem increment_slot_aux (z : Inputs d L → ℝ) (i0 : Fin (depth d)) (x : Torus d L) :
    increment (pathPart z) (i0.val + 1) x = z (Sum.inr (i0, x)) := by
  simp only [increment, pathPart]
  rw [Finset.sum_eq_single i0]
  · simp
  · intro i _ hi
    have hne : ¬ (i.val + 1 = i0.val + 1) := by
      intro h
      exact hi (Fin.ext (by omega))
    simp only [hne, ↓reduceIte]
  · intro h
    exact absurd (Finset.mem_univ i0) h

theorem increment_zero_aux (z : Inputs d L → ℝ) (b : ℕ) (hb : depth d < b) (x : Torus d L) :
    increment (pathPart z) b x = 0 := by
  simp only [increment, pathPart]
  apply Finset.sum_eq_zero
  intro i _
  have hi := i.isLt
  have hne : ¬ (i.val + 1 = b) := by omega
  simp only [hne, ↓reduceIte]

theorem levelSum_zero_aux (p : Parameters) (z : Inputs d L → ℝ) (b : ℕ)
    (hb : depth d < b) (x : Torus d L) :
    ∑ m ∈ Finset.range (levels d), (if b ≤ m then levelGradient p z m x else 0) = 0 := by
  apply Finset.sum_eq_zero
  intro m hm
  have hm' : m < levels d := Finset.mem_range.mp hm
  have hl : levels d = depth d + 1 := rfl
  have hne : ¬ (b ≤ m) := by omega
  simp only [hne, ↓reduceIte]

theorem alScore_zero_aux (p : Parameters) (b : ℕ) (σ : ALSpin d L) (x : Torus d L)
    (z : ALInput d L) (hb : depth d < b) : alScore p b σ x z = 0 := by
  unfold alScore
  have hne : ¬ (b ≤ depth d) := by omega
  simp only [hne, ↓reduceIte]
  rw [levelSum_zero_aux p z b hb x]
  simp

theorem alMultiplier_zero_aux (p : Parameters) (j b : ℕ) (hj : j ≤ depth d)
    (hb : depth d < b) (σ : ALSpin d L) (x : Torus d L) (z : ALInput d L) :
    alMultiplier p j b σ x z = 0 := by
  unfold alMultiplier alFDer
  have hne : ¬ (b ≤ j) := by omega
  rw [alScore_zero_aux p b σ x z hb]
  simp only [hne, ↓reduceIte]
  simp

public theorem ALSlots : Parisi.ALSlotsStatement := by
  unfold Parisi.ALSlotsStatement
  intro p d L h
  unfold Parisi.alSlots
  intro j hj b hb σ x
  by_cases hbd : b ≤ depth d
  · obtain ⟨i0, hi0⟩ : ∃ i0 : Fin (depth d), i0.val + 1 = b :=
      ⟨⟨b - 1, by omega⟩, by show b - 1 + 1 = b; omega⟩
    subst hi0
    have hfun : alResidual p j (i0.val + 1) σ x =
        fun z => Real.exp (alLog p σ z) * (alF p j σ x z * z (Sum.inr (i0, x)) -
          alMultiplier p j (i0.val + 1) σ x z) := by
      funext z
      unfold alResidual
      rw [increment_slot_aux z i0 x]
    rw [hfun]
    exact h j hj i0 σ x
  · have hbd' : depth d < b := by omega
    have hfun : alResidual p j b σ x = fun _ => 0 := by
      funext z
      unfold alResidual
      rw [increment_zero_aux z b hbd' x, alMultiplier_zero_aux p j b hj hbd' σ x z]
      simp
    rw [hfun]
    unfold alVanish
    simp

end Parisi.AuxLevel.Proofs
