module
public import Parisi.GuerraFinite.Statements.Bonds

namespace Parisi.GuerraFinite.Proofs

open MeasureTheory ProbabilityTheory

private lemma iid_unit_toMeasure :
    (Parisi.iid Unit).toMeasure = Measure.infinitePi fun _ : Unit => gaussianReal 0 1 := rfl

private lemma iid_unit_map_eval :
    (Parisi.iid Unit).toMeasure.map (fun x : Unit → ℝ => x ()) = gaussianReal 0 1 := by
  rw [iid_unit_toMeasure]
  exact Measure.infinitePi_map_eval (fun _ : Unit => gaussianReal 0 1) ()

private lemma gauss_integrable_const_mul (c : ℝ) :
    Integrable (fun x : ℝ => c * x) (gaussianReal 0 1) := by
  have h1 : MemLp id (1 : ENNReal) (gaussianReal 0 1) :=
    memLp_id_gaussianReal' 1 ENNReal.one_ne_top
  have h2 : Integrable id (gaussianReal 0 1) := memLp_one_iff_integrable.mp h1
  exact h2.const_mul c

private lemma gauss_integral_const_mul (c : ℝ) :
    ∫ x, c * x ∂(gaussianReal 0 1) = 0 := by
  rw [integral_const_mul, integral_id_gaussianReal, mul_zero]

private lemma unit_coord_const_mul (c : ℝ) :
    Integrable (fun z : Unit → ℝ => c * z ()) (Parisi.iid Unit).toMeasure ∧
      ∫ z, c * z () ∂(Parisi.iid Unit).toMeasure = 0 := by
  have hm : Measurable (fun x : Unit → ℝ => x ()) := measurable_pi_apply ()
  have hf : AEMeasurable (fun x : Unit → ℝ => x ()) (Parisi.iid Unit).toMeasure :=
    hm.aemeasurable
  have hgm : Measurable (fun x : ℝ => c * x) := by fun_prop
  have hI : Integrable (fun x : ℝ => c * x)
      ((Parisi.iid Unit).toMeasure.map (fun x : Unit → ℝ => x ())) := by
    rw [iid_unit_map_eval]
    exact gauss_integrable_const_mul c
  have hint : Integrable (fun z : Unit → ℝ => c * z ()) (Parisi.iid Unit).toMeasure :=
    (integrable_map_measure hgm.aestronglyMeasurable hf).mp hI
  have hcalc : ∫ z, c * z () ∂(Parisi.iid Unit).toMeasure
      = ∫ x, c * x ∂((Parisi.iid Unit).toMeasure.map (fun x : Unit → ℝ => x ())) :=
    (integral_map hf hgm.aestronglyMeasurable).symm
  refine ⟨hint, ?_⟩
  rw [hcalc, iid_unit_map_eval, gauss_integral_const_mul]

public theorem GFCommon : Parisi.GFCommonStatement := by
  intro p
  exact unit_coord_const_mul (Real.sqrt (p.t / 2))

end Parisi.GuerraFinite.Proofs
