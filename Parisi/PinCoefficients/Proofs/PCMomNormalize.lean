module
public import Parisi.PinCoefficients.Statements.Moment

namespace Parisi.PinCoefficients.Proofs

open scoped Classical

private lemma plus_sum_shift {V : Type} [Fintype V] [DecidableEq V] (B : Finset V)
    (H Z : Parisi.Spin V → ℝ) (c : ℝ)
    (hHZ : ∀ σ, Parisi.PC.Mom.negSet B σ = ∅ → H σ = Z σ + c) :
    (∑ ρ, if Parisi.PC.Mom.negSet B ρ = ∅ then Real.exp (H ρ) else 0) =
      (∑ ρ, if Parisi.PC.Mom.negSet B ρ = ∅ then Real.exp (Z ρ) else 0) * Real.exp c := by
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun ρ _ => ?_
  split_ifs with h
  · rw [hHZ ρ h, Real.exp_add]
  · rw [zero_mul]

private lemma weight_shift {V : Type} [Fintype V] [DecidableEq V] (B : Finset V)
    (H Z : Parisi.Spin V → ℝ) (c : ℝ)
    (hHZ : ∀ σ, Parisi.PC.Mom.negSet B σ = ∅ → H σ = Z σ + c) (σ : Parisi.Spin V) :
    Parisi.PC.Mom.weight B H σ = Parisi.PC.Mom.weight B Z σ := by
  unfold Parisi.PC.Mom.weight
  rw [plus_sum_shift B H Z c hHZ]
  by_cases h : Parisi.PC.Mom.negSet B σ = ∅
  · simp only [h, ↓reduceIte]
    rw [hHZ σ h, Real.exp_add, mul_div_mul_right _ _ (Real.exp_pos c).ne']
  · simp only [h, ↓reduceIte, zero_div]

private lemma weight_singleton {V : Type} [Fintype V] [DecidableEq V] (B : Finset V)
    (Z : Parisi.Spin V → ℝ) (σ : Parisi.Spin V) :
    Parisi.PC.Mom.weight B Z σ =
      (∑ ρ, if Parisi.PC.Mom.negSet B ρ = ∅ then
          (if ρ = σ then (1 : ℝ) else 0) * Real.exp (Z ρ) else 0) /
        ∑ ρ, if Parisi.PC.Mom.negSet B ρ = ∅ then Real.exp (Z ρ) else 0 := by
  unfold Parisi.PC.Mom.weight
  congr 1
  rw [Finset.sum_eq_single σ]
  · by_cases h : Parisi.PC.Mom.negSet B σ = ∅
    · simp [h]
    · simp [h]
  · intro ρ _ hρ
    split_ifs <;> simp_all
  · intro h
    exact absurd (Finset.mem_univ σ) h

public theorem PCMomNormalize : Parisi.PCMomNormalizeStatement := by
  intro V _ _ B H Z hHZ σ
  obtain ⟨c, hc⟩ := hHZ
  exact ⟨weight_shift B H Z c hc σ, weight_singleton B Z σ⟩

end Parisi.PinCoefficients.Proofs
