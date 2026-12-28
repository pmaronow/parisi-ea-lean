module
public import Parisi.PinSeries.Statements.Heat

@[expose] public section
noncomputable section
open MeasureTheory Set
namespace Parisi.PinSeries.Proofs
open Parisi Parisi.Local

private lemma heatRate_eq {I : Type} [Fintype I] [DecidableEq I] (M : Finset I)
    (f : (I → ℝ) → ℝ) (s : ℝ) :
    heatRate (psStart M) 1 f s =
      (1 / 2 : ℝ) * ∑ i ∈ M, ∫ z, secondDir f (heatPoint (psStart M) 1 s z) (Pi.single i 1)
        ∂(Parisi.iid I).toMeasure := by
  unfold heatRate
  rw [Finset.mul_sum]
  have key : ∀ i : I, ((1 : I → ℝ) i - psStart M i) / 2 *
      ∫ z, secondDir f (heatPoint (psStart M) 1 s z) (Pi.single i 1) ∂(Parisi.iid I).toMeasure
      = if i ∈ M then (1 / 2 : ℝ) *
        ∫ z, secondDir f (heatPoint (psStart M) 1 s z) (Pi.single i 1)
          ∂(Parisi.iid I).toMeasure else 0 := by
    intro i
    by_cases h : i ∈ M <;> simp [psStart, h]
  rw [Finset.sum_congr rfl (fun i _ => key i), Finset.sum_ite_mem, Finset.univ_inter]

public theorem PsTrace : Parisi.PsTraceStatement := by
  intro I _ _ f M c hc s _ hf hD
  have hsum : ∫ z, ∑ j ∈ M, secondDir f (heatPoint (psStart M) 1 s z) (Pi.single j 1)
        ∂(Parisi.iid I).toMeasure
      = ∑ j ∈ M, ∫ z, secondDir f (heatPoint (psStart M) 1 s z) (Pi.single j 1)
        ∂(Parisi.iid I).toMeasure :=
    integral_finsetSum M (fun j _ => hD j)
  have hbd := norm_integral_le_of_norm_le (hf.const_mul (2 * c))
    (ae_of_all _ fun z => by
      rw [Real.norm_eq_abs]
      exact hc (heatPoint (psStart M) 1 s z))
  rw [integral_const_mul, Real.norm_eq_abs] at hbd
  rw [heatRate_eq, ← hsum]
  unfold heatMean
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  linarith

end Parisi.PinSeries.Proofs
