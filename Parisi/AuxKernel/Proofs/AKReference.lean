module
public import Parisi.AuxKernel.Statements.Moments

namespace Parisi.AuxKernel.Proofs

open scoped Classical

private theorem allTrue_mem_allowed {d : Parisi.Dim} {L : Parisi.Side}
    (B : Finset (Parisi.Torus d L)) :
    (fun _ => true) ∈ Parisi.akAllowed B := by
  unfold Parisi.akAllowed
  refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
  simp [Parisi.pinEvent]

private theorem sum_allowed_eq {d : Parisi.Dim} {L : Parisi.Side}
    (B : Finset (Parisi.Torus d L)) (f : Parisi.Spin (Parisi.Torus d L) → ℝ) :
    ∑ σ ∈ Parisi.akAllowed B, f σ = ∑ σ, if σ ∈ Parisi.pinEvent B then f σ else 0 := by
  unfold Parisi.akAllowed
  rw [Finset.sum_filter]

private theorem card_eq_sum {d : Parisi.Dim} {L : Parisi.Side}
    (B : Finset (Parisi.Torus d L)) :
    ((Parisi.akAllowed B).card : ℝ) =
      ∑ σ, if σ ∈ Parisi.pinEvent B then (1 : ℝ) else 0 := by
  unfold Parisi.akAllowed
  rw [Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl (fun σ _ => ?_)
  split_ifs <;> simp

public theorem AKReference : Parisi.AKReferenceStatement := by
  intro d L B hyp
  have hmem := allTrue_mem_allowed B
  have hpos : 0 < (Parisi.akAllowed B).card := Finset.card_pos.2 ⟨_, hmem⟩
  have hc : ((Parisi.akAllowed B).card : ℝ) ≠ 0 := by
    exact_mod_cast hpos.ne'
  have hZ : (∑ s : Parisi.Spin (Parisi.Torus d L),
      if s ∈ Parisi.pinEvent B then Real.exp 0 else 0) =
        ((Parisi.akAllowed B).card : ℝ) := by
    rw [card_eq_sum]
    simp only [Real.exp_zero]
  refine ⟨hpos, fun H => ⟨?_, ?_⟩⟩
  · exact Finset.single_le_sum (f := fun σ => Real.exp (H σ))
      (fun σ _ => (Real.exp_pos _).le) hmem
  · have key : ∀ σ : Parisi.Spin (Parisi.Torus d L),
        (Parisi.akRef B).toMeasure.real {σ} * Real.exp (H σ) =
          (if σ ∈ Parisi.pinEvent B then Real.exp (H σ) else 0) /
            ((Parisi.akAllowed B).card : ℝ) := by
      intro σ
      rw [hyp σ, hZ]
      by_cases h : σ ∈ Parisi.pinEvent B
      · simp only [h, ↓reduceIte, Real.exp_zero]
        ring
      · simp only [h, ↓reduceIte]
        ring
    rw [sum_allowed_eq B (fun σ => Real.exp (H σ)), Finset.mul_sum]
    refine Finset.sum_congr rfl (fun σ _ => ?_)
    rw [key σ]
    field_simp

end Parisi.AuxKernel.Proofs
