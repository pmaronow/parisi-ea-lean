module
public import Parisi.PinCoefficients.Statements.Moment

namespace Parisi.PinCoefficients.Proofs

open Parisi

private theorem mem_negSet_iff {V : Type} [DecidableEq V] (B : Finset V)
    (σ : Spin V) (x : V) :
    x ∈ Parisi.PC.Mom.negSet B σ ↔ x ∈ B ∧ σ x = false := by
  unfold Parisi.PC.Mom.negSet
  exact Finset.mem_filter

private theorem flip_apply_eq {V : Type} [DecidableEq V] (A : Finset V)
    (σ : Spin V) (x : V) :
    Parisi.PC.Mom.flip A σ x = if x ∈ A then !(σ x) else σ x := rfl

private theorem flip_involutive_aux {V : Type} [DecidableEq V] (A : Finset V) :
    Function.Involutive (Parisi.PC.Mom.flip A) := by
  intro σ
  funext x
  by_cases h : x ∈ A
  · simp [flip_apply_eq, h]
  · simp [flip_apply_eq, h]

private theorem negSet_flip_iff {V : Type} [DecidableEq V] (B A : Finset V)
    (hAB : A ⊆ B) (σ : Spin V) :
    Parisi.PC.Mom.negSet B (Parisi.PC.Mom.flip A σ) = A ↔
      Parisi.PC.Mom.negSet B σ = ∅ := by
  constructor
  · intro h
    rw [Finset.eq_empty_iff_forall_notMem]
    intro x hx
    rw [mem_negSet_iff] at hx
    obtain ⟨hxB, hσx⟩ := hx
    by_cases hxA : x ∈ A
    · have hmem : x ∈ Parisi.PC.Mom.negSet B (Parisi.PC.Mom.flip A σ) := by
        rw [h]
        exact hxA
      rw [mem_negSet_iff, flip_apply_eq] at hmem
      simp [hxA, hσx] at hmem
    · have hmem : x ∈ Parisi.PC.Mom.negSet B (Parisi.PC.Mom.flip A σ) := by
        rw [mem_negSet_iff, flip_apply_eq]
        simp [hxA, hσx, hxB]
      rw [h] at hmem
      exact hxA hmem
  · intro h
    have hT : ∀ x ∈ B, σ x = true := by
      intro x hxB
      by_contra hne
      have hf : σ x = false := by simpa using hne
      have hmem : x ∈ Parisi.PC.Mom.negSet B σ := (mem_negSet_iff B σ x).2 ⟨hxB, hf⟩
      rw [h] at hmem
      simp at hmem
    ext x
    rw [mem_negSet_iff]
    constructor
    · rintro ⟨hxB, hf⟩
      by_contra hxA
      rw [flip_apply_eq] at hf
      simp [hxA, hT x hxB] at hf
    · intro hxA
      refine ⟨hAB hxA, ?_⟩
      simp [flip_apply_eq, hxA, hT x (hAB hxA)]

public theorem PCMomFlip : Parisi.PCMomFlipStatement := by
  unfold Parisi.PCMomFlipStatement
  intro V inst B A hAB
  exact ⟨flip_involutive_aux A, fun σ => negSet_flip_iff B A hAB σ⟩

end Parisi.PinCoefficients.Proofs
