module
public import Parisi.PinProducts.Statements.Numerator

namespace Parisi.PinProducts.Proofs

open Parisi
open Spatial

private lemma restricted_sum_shift {d : Dim} {L : Side} (B : Finset (Torus d L))
    (H K : Spin (Torus d L) → ℝ) (c : ℝ)
    (hneg : ∀ σ, PP.negatives B σ = ∅ ↔ σ ∈ pinEvent B)
    (hc : ∀ σ ∈ pinEvent B, H σ = K σ + c) :
    (∑ ρ, if PP.negatives B ρ = ∅ then Real.exp (H ρ) else 0) =
      Real.exp c * ∑ ρ, if PP.negatives B ρ = ∅ then Real.exp (K ρ) else 0 := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun ρ _ => ?_
  by_cases h : PP.negatives B ρ = ∅
  · have hρ : ρ ∈ pinEvent B := (hneg ρ).1 h
    simp [h, hc ρ hρ, Real.exp_add, mul_comm]
  · simp [h]

private lemma atom_shift {d : Dim} {L : Side} (B : Finset (Torus d L))
    (H K : Spin (Torus d L) → ℝ) (c : ℝ)
    (hneg : ∀ σ, PP.negatives B σ = ∅ ↔ σ ∈ pinEvent B)
    (hc : ∀ σ ∈ pinEvent B, H σ = K σ + c) (σ : Spin (Torus d L)) :
    PP.atom B H σ = PP.atom B K σ := by
  unfold PP.atom
  by_cases hσ : σ ∈ pinEvent B
  · have hsum := restricted_sum_shift B H K c hneg hc
    have hH : H σ = K σ + c := hc σ hσ
    simp only [hσ, hsum, hH, Real.exp_add, ↓reduceIte]
    rw [mul_comm (Real.exp c)]
    exact mul_div_mul_right _ _ (Real.exp_pos c).ne'
  · simp [hσ]

public theorem PPNAtomShift : Parisi.PPNAtomShiftStatement := by
  unfold Parisi.PPNAtomShiftStatement
  intro d L B H K hneg hshift σ
  obtain ⟨c, hc⟩ := hshift
  exact atom_shift B H K c hneg hc σ

end Parisi.PinProducts.Proofs
