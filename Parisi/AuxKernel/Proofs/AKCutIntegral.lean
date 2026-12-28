module
public import Parisi.AuxKernel.Statements.Cuts

namespace Parisi.AuxKernel.Proofs

open MeasureTheory ProbabilityTheory Filter Set Topology

private lemma akBox_measurableSet (r n : ℕ) : MeasurableSet (Parisi.akBox r n) :=
  (Set.to_countable (Parisi.akBox r n)).measurableSet

private lemma akCut_toMeasure_eq_cond {r : ℕ} (w : Parisi.Law (Parisi.Cascade.Branches r))
    (n : ℕ) (h : w.toMeasure (Parisi.akBox r n) ≠ 0) :
    (Parisi.akCut w n).toMeasure =
      ProbabilityTheory.cond w.toMeasure (Parisi.akBox r n) := by
  have h2 : Parisi.akCut w n =
      ⟨ProbabilityTheory.cond w.toMeasure (Parisi.akBox r n),
        ProbabilityTheory.cond_isProbabilityMeasure h⟩ := by
    unfold Parisi.akCut
    exact dite_eq_right h
  exact congrArg ProbabilityMeasure.toMeasure h2

private lemma integral_akCut_eq_ratio {r : ℕ} (w : Parisi.Law (Parisi.Cascade.Branches r))
    (n : ℕ) (h : w.toMeasure (Parisi.akBox r n) ≠ 0) (f : Parisi.Cascade.Branches r → ℝ) :
    ∫ α, f α ∂(Parisi.akCut w n).toMeasure =
      (∫ α in Parisi.akBox r n, f α ∂w.toMeasure) / w.toMeasure.real (Parisi.akBox r n) := by
  rw [akCut_toMeasure_eq_cond w n h, ProbabilityTheory.cond, integral_smul_measure,
    measureReal_def, ENNReal.toReal_inv, smul_eq_mul, div_eq_inv_mul]

public theorem AKCutIntegral : Parisi.AKCutIntegralStatement := by
  unfold Parisi.AKCutIntegralStatement
  intro r w hmono hcover hmass hne f hf
  have hint : IntegrableOn f (⋃ n, Parisi.akBox r n) w.toMeasure := by
    rw [hcover]
    exact hf.integrableOn
  have hI : Tendsto (fun n => ∫ α in Parisi.akBox r n, f α ∂w.toMeasure) atTop
      (𝓝 (∫ α in ⋃ n, Parisi.akBox r n, f α ∂w.toMeasure)) :=
    tendsto_setIntegral_of_monotone (fun n => akBox_measurableSet r n) hmono hint
  rw [hcover, setIntegral_univ] at hI
  have hdiv : Tendsto
      (fun n => (∫ α in Parisi.akBox r n, f α ∂w.toMeasure) /
        w.toMeasure.real (Parisi.akBox r n)) atTop
      (𝓝 ((∫ α, f α ∂w.toMeasure) / 1)) :=
    hI.div hmass one_ne_zero
  rw [div_one] at hdiv
  refine Tendsto.congr' ?_ hdiv
  filter_upwards [hne] with n hn
  exact (integral_akCut_eq_ratio w n hn f).symm

end Parisi.AuxKernel.Proofs
