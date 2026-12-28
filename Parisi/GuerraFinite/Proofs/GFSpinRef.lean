module
public import Parisi.GuerraFinite.Statements.Sections
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.Probability.ProbabilityMassFunction.Basic

namespace Parisi.GuerraFinite.Proofs

open MeasureTheory Parisi

private theorem boltzmann_real_singleton {V : Type} [Fintype V] [DecidableEq V]
    (H : Parisi.Spin V → ℝ) (σ : Parisi.Spin V) :
    (boltzmann H).toMeasure.real {σ} = Real.exp (H σ) / ∑ y, Real.exp (H y) := by
  have hpos : 0 < ∑ y, Real.exp (H y) :=
    Finset.sum_pos (fun y _ => Real.exp_pos _) Finset.univ_nonempty
  have hsum : ∑ x, ENNReal.ofReal (Real.exp (H x) / ∑ y, Real.exp (H y)) = 1 := by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun x _ => (div_pos (Real.exp_pos _) hpos).le),
      ← Finset.sum_div, div_self hpos.ne', ENNReal.ofReal_one]
  have hmeas : (boltzmann H).toMeasure =
      (PMF.ofFintype (fun x => ENNReal.ofReal (Real.exp (H x) / ∑ y, Real.exp (H y)))
        hsum).toMeasure := rfl
  rw [hmeas, measureReal_def, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton σ),
    PMF.ofFintype_apply, ENNReal.toReal_ofReal (div_pos (Real.exp_pos _) hpos).le]

private theorem spin_integrable {V : Type} [Fintype V] [DecidableEq V] (h : V → ℝ)
    (g : Parisi.Spin V → ℝ) :
    Integrable g (boltzmann (gfField h)).toMeasure := by
  have hI := (IntegrableOn.finset (μ := (boltzmann (gfField h)).toMeasure)
    (s := Finset.univ) (f := g))
  rwa [Finset.coe_univ, integrableOn_univ] at hI

public theorem GFSpinRef : Parisi.GFSpinRefStatement := by
  intro V _ _ h f
  refine ⟨spin_integrable h _, ?_⟩
  rw [integral_fintype (spin_integrable h _)]
  simp only [smul_eq_mul, boltzmann_real_singleton]
  unfold gfSpinZ partition
  dsimp only
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Real.exp_add]
  ring

end Parisi.GuerraFinite.Proofs
