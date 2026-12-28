module
public import Parisi.NormalRealization.Statements.Laws

namespace Parisi.NormalRealization.Proofs

open MeasureTheory ProbabilityTheory
open scoped MatrixOrder Matrix.Norms.L2Operator

private lemma measurable_coord (I : Type) [Fintype I] :
    Measurable (fun (y : EuclideanSpace ℝ I) (i : I) => y i) :=
  measurable_pi_iff.mpr fun i =>
    (measurable_pi_apply i).comp (WithLp.measurable_ofLp 2 (I → ℝ))

private lemma iid_map_toLp (I : Type) [Fintype I] :
    (iid I).toMeasure.map (WithLp.toLp 2 : (I → ℝ) → EuclideanSpace ℝ I) =
      stdGaussian (EuclideanSpace ℝ I) := by
  have h : (iid I).toMeasure = Measure.pi (fun _ : I => gaussianReal 0 1) := by
    unfold iid
    rw [Measure.coe_toProbabilityMeasure, Measure.infinitePi_eq_pi]
  rw [h, map_pi_eq_stdGaussian]

public theorem nrCanonical : Parisi.nrCanonicalStatement := by
  intro I _ _
  refine ⟨measurable_coord I, fun A => ?_⟩
  have hp : Measurable (fun (y : EuclideanSpace ℝ I) (i : I) => y i) :=
    measurable_coord I
  have he : Measurable (WithLp.toLp 2 : (I → ℝ) → EuclideanSpace ℝ I) := by
    fun_prop
  have hG : Measurable (fun x : EuclideanSpace ℝ I =>
      (0 : EuclideanSpace ℝ I) + Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt A) x) :=
    (continuous_const.add (Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt A)).continuous).measurable
  have hfun : (fun z : I → ℝ => fun i => ∑ j, CFC.sqrt A i j * z j) =
      ((fun (y : EuclideanSpace ℝ I) (i : I) => y i) ∘
        (fun x : EuclideanSpace ℝ I =>
          (0 : EuclideanSpace ℝ I) + Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt A) x)) ∘
        WithLp.toLp 2 := by
    funext z i
    simp [Matrix.mulVec, dotProduct]
  rw [hfun, multivariateGaussian, Measure.map_map hp hG, ← iid_map_toLp I,
    Measure.map_map (hp.comp hG) he]

end Parisi.NormalRealization.Proofs
