module
public import Parisi.SpectralMoments.Statements.Replicas
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.MeasurableSpace.Basic

namespace Parisi.SpectralMoments.Proofs

open MeasureTheory Parisi.Spatial

private lemma eval_of_map_eq {Ω T : Type} [MeasurableSpace Ω] [Fintype T]
    [MeasurableSpace T] [MeasurableSingletonClass T]
    (μ : MeasureTheory.Measure Ω) [MeasureTheory.IsFiniteMeasure μ]
    (g h : Ω → T) (hg : Measurable g) (hh : Measurable h)
    (hmap : μ.map g = μ.map h) (f : T → ℝ) :
    Measurable (f ∘ g) ∧ Integrable (f ∘ g) μ ∧
      (∫ ω, f (g ω) ∂μ) = ∑ t, μ.real (h ⁻¹' {t}) * f t := by
  have hfm : Measurable f := measurable_of_finite f
  have hint : Integrable f (μ.map h) := Integrable.of_finite
  have hgf : Integrable f (μ.map g) := by
    rw [hmap]
    exact hint
  have hI : Integrable (f ∘ g) μ :=
    (integrable_map_measure hfm.aestronglyMeasurable hg.aemeasurable).mp hgf
  have hc : (∫ ω, f (g ω) ∂μ) = ∫ t, f t ∂(μ.map g) :=
    (integral_map hg.aemeasurable hfm.aestronglyMeasurable).symm
  refine ⟨hfm.comp hg, hI, ?_⟩
  calc (∫ ω, f (g ω) ∂μ) = ∫ t, f t ∂(μ.map g) := hc
    _ = ∫ t, f t ∂(μ.map h) := by rw [hmap]
    _ = ∑ t, (μ.map h).real {t} • f t := integral_fintype hint
    _ = ∑ t, μ.real (h ⁻¹' {t}) * f t := by
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [smul_eq_mul, map_measureReal_apply hh (measurableSet_singleton t)]

variable {d : Dim} {L : Side}

private lemma overlap_pick (a b : ℕ) (σ : Config d L) :
    smOverlap (smPick a b σ) = u σ a b := by
  funext x
  simp [smOverlap, smPick, sampleAt, u]

public theorem SmPairEval : Parisi.SmPairEvalStatement := by
  intro d L Q a b hm0 hm1 hmap F
  have hab : (fun σ : Config d L => F (u σ a b)) =
      (fun t : SmPair d L => F (smOverlap t)) ∘ smPick a b := by
    funext σ
    simp only [Function.comp_apply, overlap_pick]
  obtain ⟨h1, h2, h3⟩ := eval_of_map_eq Q.toMeasure (smPick a b) (smPick 0 1) hm0 hm1 hmap
    (fun t : SmPair d L => F (smOverlap t))
  rw [hab]
  refine ⟨h1, h2, ?_⟩
  exact h3.trans (Finset.sum_congr rfl fun t _ => rfl)

end Parisi.SpectralMoments.Proofs
