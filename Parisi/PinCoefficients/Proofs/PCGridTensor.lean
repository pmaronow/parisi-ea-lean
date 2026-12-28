module
public import Parisi.PinCoefficients.Statements.Translate
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.Probability.ProductMeasure

namespace Parisi.PinCoefficients.Proofs

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

section Helpers

variable {ι : Type} [Fintype ι]

private lemma rect_lintegral (g : ι → ℝ → ℝ) (hg0 : ∀ i x, 0 ≤ g i x)
    (hgi : ∀ i, Integrable (g i) (gaussianReal 0 1)) (s : ι → Set ℝ)
    (hs : ∀ i, MeasurableSet (s i)) :
    ∫⁻ z in Set.univ.pi s, ENNReal.ofReal (∏ i, g i (z i))
        ∂(Measure.pi fun _ : ι => gaussianReal 0 1) =
      ∏ i, ENNReal.ofReal (∫ x in s i, g i x ∂(gaussianReal 0 1)) := by
  have hS : MeasurableSet (Set.univ.pi s) := MeasurableSet.univ_pi hs
  have hint : Integrable (fun z : ι → ℝ => ∏ i, g i (z i))
      (Measure.pi fun _ : ι => gaussianReal 0 1) :=
    Integrable.fintype_prod hgi
  have hnn : 0 ≤ᵐ[(Measure.pi fun _ : ι => gaussianReal 0 1).restrict (Set.univ.pi s)]
      fun z : ι → ℝ => ∏ i, g i (z i) :=
    ae_of_all _ (fun z => Finset.prod_nonneg (fun i _ => hg0 i (z i)))
  have key : ENNReal.ofReal (∫ z in Set.univ.pi s, ∏ i, g i (z i)
        ∂(Measure.pi fun _ : ι => gaussianReal 0 1)) =
      ∫⁻ z in Set.univ.pi s, ENNReal.ofReal (∏ i, g i (z i))
        ∂(Measure.pi fun _ : ι => gaussianReal 0 1) :=
    ofReal_integral_eq_lintegral_ofReal hint.integrableOn hnn
  have hind : ∀ z : ι → ℝ, (Set.univ.pi s).indicator (fun z : ι → ℝ => ∏ i, g i (z i)) z =
      ∏ i, (s i).indicator (g i) (z i) := by
    intro z
    by_cases hz : ∀ i, z i ∈ s i
    · rw [indicator_of_mem (mem_univ_pi.2 hz)]
      exact Finset.prod_congr rfl (fun i _ => (indicator_of_mem (hz i) (g i)).symm)
    · obtain ⟨i, hi⟩ := not_forall.1 hz
      have hz' : z ∉ Set.univ.pi s := fun h => hi (mem_univ_pi.1 h i)
      rw [indicator_of_notMem hz']
      exact Eq.symm (Finset.prod_eq_zero (f := fun j => (s j).indicator (g j) (z j))
        (Finset.mem_univ i) (indicator_of_notMem hi (g i)))
  have hI : ∫ z in Set.univ.pi s, (∏ i, g i (z i))
        ∂(Measure.pi fun _ : ι => gaussianReal 0 1) =
      ∫ z, ∏ i, (s i).indicator (g i) (z i) ∂(Measure.pi fun _ : ι => gaussianReal 0 1) := by
    rw [← integral_indicator hS]
    exact integral_congr_ae (ae_of_all _ hind)
  have hsets : ∏ i, ∫ x, (s i).indicator (g i) x ∂(gaussianReal 0 1) =
      ∏ i, ∫ x in s i, g i x ∂(gaussianReal 0 1) :=
    Finset.prod_congr rfl (fun i _ => integral_indicator (hs i))
  rw [← key, hI, integral_fintype_prod_eq_prod (fun i x => (s i).indicator (g i) x), hsets,
    ENNReal.ofReal_prod_of_nonneg]
  intro i _
  exact setIntegral_nonneg (hs i) (fun x _ => hg0 i x)

private lemma density_eq_prod {d : Dim} {L : Side} (a z : Noise (Torus d L)) :
    Parisi.PC.density a z = ∏ c, Real.exp (a c * z c - a c ^ 2 / 2) := by
  unfold Parisi.PC.density
  rw [← Real.exp_sum]
  congr 1
  rw [Finset.sum_sub_distrib, Finset.sum_div]

private lemma scalar_parts {t : ℝ} (h : Parisi.PC.scalarShift t) :
    Integrable (fun x : ℝ => Real.exp (t * x - t ^ 2 / 2)) (gaussianReal 0 1) ∧
      ∀ S : Set ℝ, MeasurableSet S → (gaussianReal 0 1).map (fun x => x + t) S =
        ENNReal.ofReal (∫ x in S, Real.exp (t * x - t ^ 2 / 2) ∂(gaussianReal 0 1)) := h

end Helpers

public theorem PCGridTensor : Parisi.PCGridTensorStatement := by
  intro d L a h
  unfold Parisi.PC.noiseShift
  dsimp only
  have hsc := fun c => scalar_parts (h c)
  have hμ : (Parisi.iid (Features (Torus d L))).toMeasure =
      Measure.pi (fun _ : Features (Torus d L) => gaussianReal 0 1) := by
    unfold Parisi.iid
    exact Measure.infinitePi_eq_pi (μ := fun _ : Features (Torus d L) => gaussianReal 0 1)
  have hpush : (Measure.pi fun _ : Features (Torus d L) => gaussianReal 0 1).map
      (fun z => z + a) =
      Measure.pi (fun c => (gaussianReal 0 1).map (fun x => x + a c)) :=
    Measure.pi_map_pi (f := fun c x => x + a c) (fun c => (measurable_add_const (a c)).aemeasurable)
  have hwd : Measure.pi (fun c => (gaussianReal 0 1).map (fun x => x + a c)) =
      (Measure.pi fun _ : Features (Torus d L) => gaussianReal 0 1).withDensity
        (fun z => ENNReal.ofReal (Parisi.PC.density a z)) := by
    refine Measure.pi_eq (fun s hs => ?_)
    rw [withDensity_apply _ (MeasurableSet.univ_pi hs)]
    simp only [density_eq_prod]
    rw [rect_lintegral (fun c x => Real.exp (a c * x - a c ^ 2 / 2))
      (fun c x => (Real.exp_pos _).le) (fun c => (hsc c).1) s hs]
    refine Finset.prod_congr rfl (fun c _ => ?_)
    exact ((hsc c).2 (s c) (hs c)).symm
  refine ⟨?_, ?_, ?_⟩
  · refine Measurable.of_eval (fun c => ?_)
    simp only [Pi.add_apply]
    exact (measurable_pi_apply c :
      Measurable fun x : Features (Torus d L) → ℝ => x c).add_const (a c)
  · have hdf : Parisi.PC.density a = fun z => ∏ c, Real.exp (a c * z c - a c ^ 2 / 2) :=
      funext (density_eq_prod a)
    rw [hdf]
    fun_prop
  · rw [hμ]
    exact hpush.trans hwd

end Parisi.PinCoefficients.Proofs
