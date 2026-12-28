module
public import Parisi.Regression.Statements.Moments

namespace Parisi.Regression.Proofs

open MeasureTheory

private theorem boltzmann_real_singleton {X : Type} [Fintype X] [Nonempty X]
    [MeasurableSpace X] [MeasurableSingletonClass X] (H : X → ℝ) (x : X) :
    (Parisi.boltzmann H).toMeasure.real {x} = Real.exp (H x) / ∑ y, Real.exp (H y) := by
  have hS : 0 < ∑ y, Real.exp (H y) :=
    Finset.sum_pos (fun y _ => Real.exp_pos _) Finset.univ_nonempty
  have hnn : 0 ≤ Real.exp (H x) / ∑ y, Real.exp (H y) :=
    (div_pos (Real.exp_pos _) hS).le
  rw [measureReal_def]
  show ((PMF.ofFintype (fun y => ENNReal.ofReal (Real.exp (H y) / ∑ z, Real.exp (H z))) _).toMeasure
    {x}).toReal = _
  rw [PMF.toMeasure_apply_singleton _ x (measurableSet_singleton x), PMF.ofFintype_apply,
    ENNReal.toReal_ofReal hnn]

private theorem tilt_alg {X : Type} [Fintype X] [Nonempty X] (H E : X → ℝ) :
    (∑ x, Real.exp (H x) / ∑ y, Real.exp (H y)) = 1 ∧
    0 < ∑ x, Real.exp (H x) / (∑ y, Real.exp (H y)) * Real.exp (E x) ∧
    ∀ x, Real.exp (H x + E x) / (∑ y, Real.exp (H y + E y)) =
      Real.exp (H x) / (∑ y, Real.exp (H y)) * Real.exp (E x) /
        ∑ y, Real.exp (H y) / (∑ z, Real.exp (H z)) * Real.exp (E y) := by
  have hS : 0 < ∑ y, Real.exp (H y) :=
    Finset.sum_pos (fun y _ => Real.exp_pos _) Finset.univ_nonempty
  have hS2 : 0 < ∑ y, Real.exp (H y + E y) :=
    Finset.sum_pos (fun y _ => Real.exp_pos _) Finset.univ_nonempty
  have hS' : (∑ y, Real.exp (H y)) ≠ 0 := hS.ne'
  have hS2' : (∑ y, Real.exp (H y + E y)) ≠ 0 := hS2.ne'
  have hsum : (∑ x, Real.exp (H x) / ∑ y, Real.exp (H y)) = 1 := by
    rw [← Finset.sum_div, div_self hS']
  have hpos : 0 < ∑ x, Real.exp (H x) / (∑ y, Real.exp (H y)) * Real.exp (E x) :=
    Finset.sum_pos (fun x _ => mul_pos (div_pos (Real.exp_pos _) hS) (Real.exp_pos _))
      Finset.univ_nonempty
  have hT : (∑ y, Real.exp (H y) / (∑ z, Real.exp (H z)) * Real.exp (E y)) =
      (∑ y, Real.exp (H y + E y)) / (∑ z, Real.exp (H z)) := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Real.exp_add]
    ring
  refine ⟨hsum, hpos, fun x => ?_⟩
  rw [hT, Real.exp_add, div_div_eq_mul_div]
  field_simp

public theorem RegTiltRatio : Parisi.RegTiltRatioStatement := by
  intro p C s z g
  have hW : ∀ σ, Parisi.regW p s z σ =
      Real.exp (Parisi.amplitudeEnergy (Parisi.regPlain p s) z σ) /
        ∑ τ, Real.exp (Parisi.amplitudeEnergy (Parisi.regPlain p s) z τ) :=
    fun σ => boltzmann_real_singleton _ σ
  have hT : ∀ σ, (Parisi.regTilt p s (z, g)).toMeasure.real {σ} =
      Real.exp (Parisi.amplitudeEnergy (Parisi.regPlain p s) z σ +
          Parisi.Local.incident p s.D.K s.i g σ) /
        ∑ τ, Real.exp (Parisi.amplitudeEnergy (Parisi.regPlain p s) z τ +
          Parisi.Local.incident p s.D.K s.i g τ) :=
    fun σ => boltzmann_real_singleton _ σ
  obtain ⟨h1, h2, h3⟩ := tilt_alg (Parisi.amplitudeEnergy (Parisi.regPlain p s) z)
    (Parisi.Local.incident p s.D.K s.i g)
  have hD : Parisi.regDenom p s z g =
      ∑ y, Real.exp (Parisi.amplitudeEnergy (Parisi.regPlain p s) z y) /
          (∑ τ, Real.exp (Parisi.amplitudeEnergy (Parisi.regPlain p s) z τ)) *
        Real.exp (Parisi.Local.incident p s.D.K s.i g y) := by
    simp only [Parisi.regDenom, hW]
  refine ⟨?_, ?_, fun σ => ?_⟩
  · simp only [hW]
    exact h1
  · rw [hD]
    exact h2
  · rw [hT σ, hW σ, hD]
    exact h3 σ

end Parisi.Regression.Proofs
