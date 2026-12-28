module
public import Parisi.RetentionIdentity.Statements.Endpoints

namespace Parisi.RetentionIdentity.Proofs

open Parisi.Local

private theorem riD_eq_card_mul_pressure {W : Type} [Fintype W] [DecidableEq W]
    (htot : Parisi.riTotalStatement) (p : Parameters) (K : Profile W) :
    riD p K = (Fintype.card W : ℝ) * pressure p K :=
  (htot W p K).symm

private theorem term_eq {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
    (htot : Parisi.riTotalStatement) (p : Parameters) (K : Profile V) (a : ℝ)
    (ha : 0 < a) (s : Finset V) :
    bernoulliMass a s *
        (∫ z, Real.log (partition (profileEnergy p (retained K a s) z))
          ∂(iid (Features s)).toMeasure) / (Fintype.card V : ℝ)
      = a * (if s.Nonempty then
          bernoulliMass a s * s.card / (a * Fintype.card V) * pressure p (retained K a s)
        else 0) := by
  have hD : (∫ z, Real.log (partition (profileEnergy p (retained K a s) z))
      ∂(iid (Features s)).toMeasure) = (s.card : ℝ) * pressure p (retained K a s) := by
    have h := riD_eq_card_mul_pressure htot p (retained K a s)
    rw [Fintype.card_coe] at h
    exact h
  rw [hD]
  by_cases hs : s.Nonempty
  · simp only [hs, ↓reduceIte]
    have hN : (Fintype.card V : ℝ) ≠ 0 := by
      exact_mod_cast Fintype.card_ne_zero
    have ha' : a ≠ 0 := ha.ne'
    field_simp
  · simp only [hs, ↓reduceIte]
    have hs0 : s.card = 0 := Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hs)
    rw [hs0]
    simp

public theorem riScaledMeanStep : Parisi.riScaledMeanStepStatement := by
  unfold Parisi.riScaledMeanStepStatement Parisi.riScaledMeanStatement
  intro htot p V _ _ _ K a ha
  unfold scaledPressure distinguished
  rw [Finset.mul_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun s _ => ?_
  exact term_eq htot p K a ha s

end Parisi.RetentionIdentity.Proofs
