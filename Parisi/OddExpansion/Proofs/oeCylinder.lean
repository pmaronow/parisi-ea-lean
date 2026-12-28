module
public import Parisi.OddExpansion.Statements.Finite
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Probability.ProductMeasure

namespace Parisi.OddExpansion.Proofs

open MeasureTheory Parisi Parisi.Spatial

private def tupleValue {d : Dim} {L : Side} {n : ℕ} (f : Test d L) :
    OETuple d L n → ℝ :=
  fun u => f (oeExtend u)

private def slots {d : Dim} {L : Side} (n : ℕ) : Config d L → OETuple d L n :=
  (Finset.range n).restrict (π := fun _ : ℕ => Spin (Torus d L))

private lemma slots_measurable {d : Dim} {L : Side} (n : ℕ) :
    Measurable (slots (d := d) (L := L) n) :=
  Finset.measurable_restrict _

private lemma tupleValue_measurable {d : Dim} {L : Side} {n : ℕ} (f : Test d L) :
    Measurable (tupleValue (n := n) f) :=
  measurable_of_finite _

private lemma first_eq {d : Dim} {L : Side} {n : ℕ} (f : Test d L) (hf : First n f)
    (σ : Config d L) : f σ = tupleValue f (slots n σ) := by
  show f σ = f (oeExtend (slots n σ))
  apply hf
  intro i hi
  have h : i ∈ Finset.range n := Finset.mem_range.mpr hi
  simp [slots, oeExtend, Finset.restrict, h]

private lemma pi_singleton_real {d : Dim} {L : Side} {n : ℕ}
    (G : Law (Spin (Torus d L))) (u : OETuple d L n) :
    (Measure.pi fun _ : (Finset.range n) => G.toMeasure).real {u} = oeWeight G u := by
  rw [measureReal_def, Measure.pi_singleton, ENNReal.toReal_prod]
  rfl

public theorem oeCylinder : Parisi.oeCylinderStatement := by
  unfold Parisi.oeCylinderStatement
  intro d L n f hf
  refine ⟨?_, fun G => ?_⟩
  · have e : f = tupleValue f ∘ slots n := funext (first_eq f hf)
    rw [e]
    exact (tupleValue_measurable f).comp (slots_measurable n)
  · have hR : (replicas G).toMeasure = Measure.infinitePi fun _ : ℕ => G.toMeasure := rfl
    have hmap : (Measure.infinitePi fun _ : ℕ => G.toMeasure).map (slots n) =
        Measure.pi fun _ : (Finset.range n) => G.toMeasure :=
      Measure.infinitePi_map_restrict (μ := fun _ : ℕ => G.toMeasure)
    have hpi : Integrable (tupleValue (n := n) f)
        (Measure.pi fun _ : (Finset.range n) => G.toMeasure) := Integrable.of_finite
    have hint : Integrable (tupleValue (n := n) f ∘ slots n)
        (Measure.infinitePi fun _ : ℕ => G.toMeasure) := by
      refine (integrable_map_measure (tupleValue_measurable f).aestronglyMeasurable
        (slots_measurable n).aemeasurable).1 ?_
      rw [hmap]
      exact hpi
    have e : f = tupleValue f ∘ slots n := funext (first_eq f hf)
    have hI : Integrable f (replicas G).toMeasure := by
      rw [hR, e]
      exact hint
    refine ⟨hI, ?_⟩
    have hcongr : ∫ σ, f σ ∂(replicas G).toMeasure =
        ∫ σ, tupleValue f (slots n σ) ∂(replicas G).toMeasure :=
      integral_congr_ae (ae_of_all _ (first_eq f hf))
    have hpiint : ∫ σ, tupleValue f (slots n σ) ∂(replicas G).toMeasure =
        ∫ y, tupleValue f y ∂(Measure.pi fun _ : (Finset.range n) => G.toMeasure) := by
      rw [hR]
      exact integral_restrict_infinitePi (μ := fun _ : ℕ => G.toMeasure)
        (s := Finset.range n) (f := tupleValue f) hpi.aestronglyMeasurable
    rw [hcongr, hpiint, integral_fintype hpi]
    refine Finset.sum_congr rfl ?_
    intro u _
    rw [smul_eq_mul, pi_singleton_real G u]
    rfl

end Parisi.OddExpansion.Proofs
