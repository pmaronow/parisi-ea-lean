module
public import Parisi.Factor.Statements.Law
public import Mathlib.Probability.ProductMeasure
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

namespace Parisi.Factor.Proofs

open MeasureTheory

private lemma first_spin_replicas {V : Type} [Fintype V] [DecidableEq V]
    (G : ProbabilityMeasure (Spin V)) (g : Spin V → ℝ) :
    Integrable (fun σ : ℕ → Spin V => g (σ 0)) (replicas G).toMeasure ∧
    ∫ σ, g (σ 0) ∂(replicas G).toMeasure = ∫ x, g x ∂G.toMeasure := by
  have hrep : (replicas G).toMeasure = Measure.infinitePi fun _ : ℕ => G.toMeasure := rfl
  have hmp : MeasurePreserving (fun σ : ℕ → Spin V => σ 0)
      (Measure.infinitePi fun _ : ℕ => G.toMeasure) G.toMeasure :=
    measurePreserving_eval_infinitePi (fun _ : ℕ => G.toMeasure) 0
  have hg : Integrable g G.toMeasure := Integrable.of_finite
  have hgm : AEStronglyMeasurable g G.toMeasure :=
    (measurable_of_finite g).aestronglyMeasurable
  rw [hrep]
  refine ⟨hmp.integrable_comp_of_integrable hg, ?_⟩
  have h1 := integral_map (μ := Measure.infinitePi fun _ : ℕ => G.toMeasure)
    (φ := fun σ : ℕ → Spin V => σ 0) hmp.measurable.aemeasurable (f := g)
    (by rw [hmp.map_eq]; exact hgm)
  rw [hmp.map_eq] at h1
  exact h1.symm

public theorem faFirstSpin : Parisi.faFirstSpinStatement := by
  intro V _ _ p K z g hmass
  have hG := first_spin_replicas ((profileKernel p K).realized z) g
  have hg : Integrable g ((profileKernel p K).realized z).toMeasure := Integrable.of_finite
  refine ⟨hG.1, ?_⟩
  rw [hG.2, integral_fintype hg]
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [hmass τ, smul_eq_mul]

end Parisi.Factor.Proofs
