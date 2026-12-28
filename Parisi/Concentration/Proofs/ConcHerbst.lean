module
public import Parisi.Concentration.Statements.Entropy
public import Parisi.Vendor.Herbst.Causalean.Stat.Concentration.EntropyMethod.Herbst

namespace Parisi.Concentration.Proofs

open MeasureTheory

public theorem ConcHerbst : Parisi.ConcHerbstStatement := by
  unfold Parisi.ConcHerbstStatement
  intro n Q Z L _hcont _hbdd hint hent
  unfold Parisi.concMGF
  intro a ha
  show Integrable (fun ω => Real.exp (a * (Z ω - ∫ x, Z x ∂Q.toMeasure))) Q.toMeasure ∧
      (∫ ω, Real.exp (a * (Z ω - ∫ x, Z x ∂Q.toMeasure)) ∂Q.toMeasure) ≤
        Real.exp (a ^ 2 * L ^ 2 / 2)
  have hExp : ∀ t : ℝ, Integrable (fun ω => Real.exp (t * Z ω)) Q.toMeasure :=
    fun t => hint t
  have hEnt : ∀ t : ℝ, 0 < t →
      Causalean.Stat.Concentration.EntropyMethod.entropy Q.toMeasure
          (fun ω => Real.exp (t * Z ω)) ≤
        t ^ 2 * L ^ 2 / 2 * ∫ ω, Real.exp (t * Z ω) ∂Q.toMeasure :=
    fun t ht => hent t ht
  have hmgf : ProbabilityTheory.mgf (fun ω => Z ω - ∫ x, Z x ∂Q.toMeasure) Q.toMeasure a ≤
      Real.exp (a ^ 2 * L ^ 2 / 2) :=
    Causalean.Stat.Concentration.EntropyMethod.herbst_mgf_centered_le (v := L ^ 2) hExp hEnt ha
  have hI : Integrable (fun ω => Real.exp (a * (Z ω - ∫ x, Z x ∂Q.toMeasure)))
      Q.toMeasure := by
    refine ((hExp a).mul_const (Real.exp (-(a * ∫ x, Z x ∂Q.toMeasure)))).congr
      (ae_of_all _ fun ω => ?_)
    show Real.exp (a * Z ω) * Real.exp (-(a * ∫ x, Z x ∂Q.toMeasure)) =
      Real.exp (a * (Z ω - ∫ x, Z x ∂Q.toMeasure))
    rw [← Real.exp_add]
    congr 1
    ring
  exact ⟨hI, hmgf⟩

end Parisi.Concentration.Proofs
