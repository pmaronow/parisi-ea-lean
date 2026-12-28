module
public import Parisi.GuerraFinite.Statements.Marks

namespace Parisi.GuerraFinite.Proofs

open MeasureTheory ProbabilityTheory

private lemma iid_toMeasure_eq (V : Type) :
    (Parisi.iid V).toMeasure = Measure.infinitePi fun _ : V => gaussianReal 0 1 := rfl

private lemma iid_map_eval (V : Type) (i : V) :
    (Parisi.iid V).toMeasure.map (fun z : V → ℝ => z i) = Parisi.standard := by
  rw [iid_toMeasure_eq]
  exact Measure.infinitePi_map_eval (fun _ : V => gaussianReal 0 1) i

private lemma measurable_affine (f : ℝ → ℝ) (hf : LipschitzWith 1 f) (c t : ℝ) :
    Measurable (fun y : ℝ => f (c + t * y)) := by
  have hm : Measurable f := hf.continuous.measurable
  fun_prop

private lemma coord_integrable (V : Type) (s : ℝ) (f : ℝ → ℝ) (c : ℝ)
    (hf : LipschitzWith 1 f)
    (hint : Integrable (fun y : ℝ => f (c + Real.sqrt s * y)) Parisi.standard) (i : V) :
    Integrable (fun z : V → ℝ => f (c + Real.sqrt s * z i)) (Parisi.iid V).toMeasure := by
  have hmeas := measurable_affine f hf c (Real.sqrt s)
  have hmap : Integrable (fun y : ℝ => f (c + Real.sqrt s * y))
      ((Parisi.iid V).toMeasure.map (fun z : V → ℝ => z i)) := by
    rw [iid_map_eval]
    exact hint
  exact (integrable_map_measure hmeas.aestronglyMeasurable
    (measurable_pi_apply i).aemeasurable).mp hmap

private lemma coord_integral (V : Type) (s : ℝ) (f : ℝ → ℝ) (c : ℝ)
    (hf : LipschitzWith 1 f) (i : V) :
    ∫ z : V → ℝ, f (c + Real.sqrt s * z i) ∂(Parisi.iid V).toMeasure =
      ∫ y : ℝ, f (c + Real.sqrt s * y) ∂Parisi.standard := by
  have hmeas := measurable_affine f hf c (Real.sqrt s)
  rw [← iid_map_eval V i,
    integral_map (measurable_pi_apply i).aemeasurable hmeas.aestronglyMeasurable]

private lemma smooth_zero_eq (s : ℝ) (f : ℝ → ℝ) (h : ℝ) :
    Parisi.smooth 0 s f h = ∫ z, f (h + Real.sqrt s * z) ∂Parisi.standard := by
  simp [Parisi.smooth]

public theorem GFRootMean : Parisi.GFRootMeanStatement := by
  intro hS V _ s f x hs hf
  obtain ⟨_, hsm⟩ := hS
  have hpt : ∀ h : ℝ, Integrable (fun z : ℝ => f (h + Real.sqrt s * z)) Parisi.standard :=
    fun h => ((hsm 0 ⟨le_rfl, zero_le_one⟩ s hs f hf).2.1 h).1
  have hint : ∀ i : V,
      Integrable (fun z : V → ℝ => f (x i + Real.sqrt s * z i)) (Parisi.iid V).toMeasure :=
    fun i => coord_integrable V s f (x i) hf (hpt (x i)) i
  constructor
  · exact integrable_finsetSum (f := fun (i : V) (z : V → ℝ) => f (x i + Real.sqrt s * z i))
      Finset.univ (fun i _ => hint i)
  · show (∫ z : V → ℝ, ∑ i, f (x i + Real.sqrt s * z i) ∂(Parisi.iid V).toMeasure) =
      ∑ i, Parisi.smooth 0 s f (x i)
    rw [integral_finsetSum (f := fun (i : V) (z : V → ℝ) => f (x i + Real.sqrt s * z i))
      Finset.univ (fun i _ => hint i)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [coord_integral V s f (x i) hf i, smooth_zero_eq]

end Parisi.GuerraFinite.Proofs
