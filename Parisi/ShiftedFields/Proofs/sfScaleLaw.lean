module
public import Parisi.ShiftedFields.Statements.Product

namespace Parisi.ShiftedFields.Proofs

open MeasureTheory ProbabilityTheory

private lemma iid_toMeasure_eq_pi (I : Type) [Fintype I] :
    (Parisi.iid I).toMeasure = Measure.pi fun _ : I => gaussianReal 0 1 := by
  change Measure.infinitePi (fun _ : I => gaussianReal 0 1) = _
  rw [Measure.infinitePi_eq_pi]

private lemma gaussian_map_scale (s c : ℝ) (hs : 0 ≤ s) (hc : c ^ 2 = s) :
    (gaussianReal 0 1).map (fun x : ℝ => c * x) = gaussianReal 0 s.toNNReal := by
  rw [gaussianReal_map_const_mul, mul_zero]
  congr 1
  apply NNReal.eq
  rw [NNReal.coe_mul, NNReal.coe_one, mul_one, NNReal.coe_mk, hc, Real.coe_toNNReal _ hs]

public theorem sfScaleLaw : Parisi.sfScaleLawStatement := by
  intro I hI w hw
  refine ⟨?_, ?_⟩
  · show Measurable fun z : I → ℝ => fun i => Real.sqrt (w i) * z i
    exact Measurable.of_eval fun i => by fun_prop
  · rw [iid_toMeasure_eq_pi]
    show (Measure.pi fun _ : I => gaussianReal 0 1).map
        (fun z : I → ℝ => fun i => Real.sqrt (w i) * z i) =
      Measure.pi fun i : I => gaussianReal 0 (w i).toNNReal
    calc (Measure.pi fun _ : I => gaussianReal 0 1).map
          (fun z : I → ℝ => fun i => Real.sqrt (w i) * z i)
        = Measure.pi fun i : I => (gaussianReal 0 1).map (fun x : ℝ => Real.sqrt (w i) * x) :=
          Measure.pi_map_pi (f := fun i (x : ℝ) => Real.sqrt (w i) * x)
            fun i => (measurable_const_mul _).aemeasurable
      _ = Measure.pi fun i : I => gaussianReal 0 (w i).toNNReal := by
          congr 1
          funext i
          exact gaussian_map_scale (w i) (Real.sqrt (w i)) (hw i) (Real.sq_sqrt (hw i))

end Parisi.ShiftedFields.Proofs
