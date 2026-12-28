module
public import Parisi.PinProducts.Statements.Numerator

namespace Parisi.PinProducts.Proofs

open Parisi
open scoped Classical

variable {d : Dim} {L : Side}

private theorem negatives_empty_iff (B : Finset (Torus d L)) (σ : Spin (Torus d L)) :
    PP.negatives B σ = ∅ ↔ σ ∈ pinEvent B := by
  unfold PP.negatives pinEvent
  rw [Finset.filter_eq_empty_iff]
  simp

private theorem negatives_force (B A : Finset (Torus d L)) (hA : A ⊆ B)
    (σ : Spin (Torus d L)) :
    PP.negatives B (PP.force B A σ) = A := by
  ext x
  simp only [PP.negatives, PP.force]
  by_cases hx : x ∈ B
  · by_cases hxA : x ∈ A
    · simp [hx, hxA]
    · simp [hx, hxA]
  · have hxA : x ∉ A := fun h => hx (hA h)
    simp [hx, hxA]

private theorem force_empty_mem (B : Finset (Torus d L)) (τ : Spin (Torus d L)) :
    PP.force B ∅ τ ∈ pinEvent B := by
  show ∀ x ∈ B, PP.force B ∅ τ x = true
  intro x hx
  simp [PP.force, hx]

private theorem force_empty_force (B A : Finset (Torus d L)) (τ : Spin (Torus d L))
    (hτ : PP.negatives B τ = A) :
    PP.force B A (PP.force B ∅ τ) = τ := by
  funext x
  by_cases hx : x ∈ B
  · have key : x ∈ A ↔ τ x = false := by
      rw [← hτ]
      simp [PP.negatives, hx]
    by_cases hxA : x ∈ A
    · have hτx : τ x = false := key.mp hxA
      simp [PP.force, hx, hxA, hτx]
    · have hτx : τ x ≠ false := fun h => hxA (key.mpr h)
      have hτx' : τ x = true := by simpa using hτx
      simp [PP.force, hx, hxA, hτx']
  · simp [PP.force, hx]

private theorem force_force_empty (B A : Finset (Torus d L)) (σ : Spin (Torus d L))
    (hσ : σ ∈ pinEvent B) :
    PP.force B ∅ (PP.force B A σ) = σ := by
  have hσ' : ∀ x ∈ B, σ x = true := hσ
  funext x
  by_cases hx : x ∈ B
  · have h1 : σ x = true := hσ' x hx
    simp [PP.force, hx, h1]
  · simp [PP.force, hx]

public theorem PPNPattern : Parisi.PPNPatternStatement := by
  unfold Parisi.PPNPatternStatement
  intro d L B
  refine ⟨fun σ => negatives_empty_iff B σ, ?_⟩
  intro A hA F
  rw [← Finset.sum_filter, ← Finset.sum_filter]
  refine Finset.sum_nbij' (PP.force B ∅) (PP.force B A) ?_ ?_ ?_ ?_ ?_
  · intro a _
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, force_empty_mem B a⟩
  · intro a ha
    rw [Finset.mem_filter] at ha
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, by rw [negatives_force B A hA a]⟩
  · intro a ha
    rw [Finset.mem_filter] at ha
    exact force_empty_force B A a ha.2
  · intro a ha
    rw [Finset.mem_filter] at ha
    exact force_force_empty B A a ha.2
  · intro a ha
    rw [Finset.mem_filter] at ha
    show F a = F (PP.force B A (PP.force B ∅ a))
    rw [force_empty_force B A a ha.2]

end Parisi.PinProducts.Proofs
