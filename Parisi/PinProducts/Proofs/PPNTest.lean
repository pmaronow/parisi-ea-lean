module
public import Parisi.PinProducts.Statements.Numerator

namespace Parisi.PinProducts.Proofs

open Parisi Parisi.Spatial
open scoped Classical

variable {d : Dim} {L : Side}

private lemma negatives_eq_empty_of_mem {B : Finset (Torus d L)} {σ : Spin (Torus d L)}
    (h : σ ∈ pinEvent B) : PP.negatives B σ = ∅ := by
  have h' : ∀ x ∈ B, σ x = true := h
  unfold PP.negatives
  rw [Finset.filter_eq_empty_iff]
  intro x hx
  simp [h' x hx]

public theorem PPNTest : Parisi.PPNTestStatement := by
  intro p i d L B env h1 h2 last A
  have hnum : Spatial.numerator p i B (PP.test B last) env A =
      (∑ σ, if PP.negatives B σ = A then PP.test B last σ * Real.exp (PP.zeroH p i B env σ)
        else 0) /
      (∑ σ, if PP.negatives B σ = ∅ then Real.exp (PP.zeroH p i B env σ) else 0) := rfl
  have hav : PP.avg (PP.G p i B env) last =
      ∑ σ, (if σ ∈ pinEvent B then
        Real.exp (PP.zeroH p i B env σ) /
          (∑ ρ, if PP.negatives B ρ = ∅ then Real.exp (PP.zeroH p i B env ρ) else 0)
        else 0) * character last σ := by
    unfold PP.avg
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [h2 σ]
    rfl
  by_cases hA : A = ∅
  · subst hA
    simp only [↓reduceIte]
    rw [hnum, hav, Finset.sum_div]
    refine Finset.sum_congr rfl fun σ _ => ?_
    by_cases hm : σ ∈ pinEvent B
    · have hn : PP.negatives B σ = ∅ := (h1 σ).mpr hm
      simp only [hn, hm, ↓reduceIte]
      unfold PP.test
      simp only [hm, ↓reduceIte]
      ring
    · have hn : ¬ PP.negatives B σ = ∅ := fun h => hm ((h1 σ).mp h)
      simp only [hn, hm, ↓reduceIte]
      simp
  · simp only [hA, ↓reduceIte]
    rw [hnum]
    refine div_eq_zero_iff.mpr (Or.inl ?_)
    refine Finset.sum_eq_zero fun σ _ => ?_
    by_cases hneg : PP.negatives B σ = A
    · have hnot : σ ∉ pinEvent B := fun hm => hA (hneg.symm.trans (negatives_eq_empty_of_mem hm))
      simp only [hneg, ↓reduceIte]
      unfold PP.test
      simp only [hnot, ↓reduceIte, zero_mul]
    · simp only [hneg, ↓reduceIte]

end Parisi.PinProducts.Proofs
