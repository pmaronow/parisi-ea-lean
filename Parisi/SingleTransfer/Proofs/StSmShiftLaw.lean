module
public import Parisi.SingleTransfer.Statements.Smoothing
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.Function.L1Space.HasFiniteIntegral

namespace Parisi.SingleTransfer.Proofs

open MeasureTheory

private lemma strongDual_eq_lin {I : Type} [Fintype I] (L : StrongDual ℝ (I → ℝ)) :
    ∃ v : I → ℝ, ∀ y : I → ℝ, L y = Parisi.Local.lin v y := by
  classical
  refine ⟨fun i => L (Pi.single i 1), fun y => ?_⟩
  have hy : y = ∑ i, Pi.single i (y i) := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  have hsingle : ∀ i, Pi.single i (y i) = y i • (Pi.single i (1 : ℝ) : I → ℝ) := by
    intro i
    ext j
    by_cases h : j = i
    · subst h
      simp
    · simp [h]
  conv_lhs => rw [hy]
  rw [map_sum, Parisi.Local.lin]
  refine Finset.sum_congr rfl fun i _ => ?_
  show L (Pi.single i (y i)) = L (Pi.single i 1) * y i
  rw [hsingle i, map_smul, smul_eq_mul, mul_comm]

private lemma charFunDual_map_shift {I : Type} [Fintype I] (a : I → ℝ)
    (L : StrongDual ℝ (I → ℝ)) :
    charFunDual ((Parisi.iid I).toMeasure.map (fun y => a + y)) L =
      ∫ y, Complex.exp ((L (a + y) : ℂ) * Complex.I) ∂(Parisi.iid I).toMeasure := by
  rw [charFunDual_apply, integral_map]
  · fun_prop
  · exact (by fun_prop : Continuous fun x : I → ℝ => Complex.exp ((L x : ℂ) * Complex.I))
      |>.aestronglyMeasurable

public theorem StSmShiftLaw : Parisi.StSmShiftLawStatement := by
  classical
  unfold Parisi.StSmShiftLawStatement
  intro I _ a hchar
  obtain ⟨hint, hid⟩ := hchar
  unfold Parisi.ST.Sm.ShiftLaw
  have hdens_nonneg : ∀ y : I → ℝ, 0 ≤ Parisi.ST.Sm.density a y :=
    fun y => Real.exp_nonneg _
  have hdens_cont : Continuous (Parisi.ST.Sm.density a) := by
    unfold Parisi.ST.Sm.density Parisi.Local.lin Parisi.Local.sqNorm
    fun_prop
  have : IsFiniteMeasure ((Parisi.iid I).toMeasure.withDensity
      fun y => ENNReal.ofReal (Parisi.ST.Sm.density a y)) :=
    isFiniteMeasure_withDensity_ofReal hint.2
  apply Measure.ext_of_charFunDual
  funext L
  obtain ⟨v, hv⟩ := strongDual_eq_lin L
  rw [charFunDual_map_shift, charFunDual_apply,
    integral_withDensity_eq_integral_toReal_smul hdens_cont.measurable.ennreal_ofReal
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  have hsmul : ∀ y : I → ℝ,
      (ENNReal.ofReal (Parisi.ST.Sm.density a y)).toReal •
          Complex.exp ((L y : ℂ) * Complex.I) =
        (Parisi.ST.Sm.density a y : ℂ) *
          Complex.exp ((Parisi.Local.lin v y : ℂ) * Complex.I) := by
    intro y
    rw [ENNReal.toReal_ofReal (hdens_nonneg y), Complex.real_smul, hv y]
  simp only [hsmul]
  simp only [hv]
  exact (hid v).symm

end Parisi.SingleTransfer.Proofs
