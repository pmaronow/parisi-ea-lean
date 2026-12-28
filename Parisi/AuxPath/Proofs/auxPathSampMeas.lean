module
public import Parisi.AuxPath.Statements.Sampling
public import Mathlib.Probability.Kernel.MeasurableIntegral

namespace Parisi.AuxPath.Proofs

open MeasureTheory ProbabilityTheory
open Parisi Parisi.Spatial Parisi.AuxPath

section Helpers

variable {d : Dim} {L : Side}

private lemma measurable_marks_at (α : Leaves d) (i : Fin (Spatial.depth d)) :
    Measurable fun τ : Tree d L => τ.2 i (Cascade.child α i) :=
  (measurable_pi_apply (Cascade.child α i)).comp ((measurable_pi_apply i).comp measurable_snd)

private lemma measurable_pathMarks_leaf (α : Leaves d) :
    Measurable fun τ : Tree d L => Cascade.pathMarks α τ.2 := by
  refine Measurable.of_eval fun i => ?_
  exact measurable_marks_at α i

private lemma measurable_leafField_leaf (α : Leaves d) :
    Measurable fun τ : Tree d L => Spatial.leafField τ α := by
  refine Measurable.of_eval fun x => ?_
  unfold Spatial.leafField Spatial.pathAt
  refine measurable_const.mul (Finset.measurable_sum _ fun i _ => ?_)
  refine Measurable.ite (MeasurableSet.const _) ?_ measurable_const
  exact (measurable_pi_apply x).comp ((measurable_pi_apply i).comp (measurable_pathMarks_leaf α))

private lemma measurable_twist_env (s : ℝ) (α : Leaves d) (σ : Spin (Torus d L)) :
    Measurable fun env : Env d L => Spatial.twist (fun _ => s) (Spatial.leafField env.2 α) σ := by
  unfold Spatial.twist
  refine Finset.measurable_sum _ fun x _ => ?_
  exact (((measurable_pi_apply x).comp
    ((measurable_leafField_leaf α).comp measurable_snd)).const_mul s).mul_const _

private lemma measurable_profile_env (p : Parameters) (σ : Spin (Torus d L)) :
    Measurable fun env : Env d L => profileEnergy p (torusK d L) env.1 σ := by
  unfold Parisi.profileEnergy Parisi.amplitudeEnergy
  refine Finset.measurable_sum _ fun e _ => ?_
  exact (((measurable_pi_apply e).comp measurable_fst).const_mul _).mul_const _

private lemma measurable_partition_fix (p : Parameters) (s : ℝ) (α : Leaves d) :
    Measurable fun env : Env d L =>
      Parisi.partition (fun σ : Spin (Torus d L) =>
        profileEnergy p (torusK d L) env.1 σ + Spatial.twist (fun _ => s) (Spatial.leafField env.2 α) σ) := by
  unfold Parisi.partition
  refine Finset.measurable_sum _ fun σ _ => ?_
  exact ((measurable_profile_env p σ).add (measurable_twist_env s α σ)).exp

private lemma measurable_num_fix (p : Parameters) (s : ℝ)
    (F : Noise (Torus d L) → Pay d L (Spatial.depth d))
    (hF : Measurable fun w : Noise (Torus d L) × Path d L × Spin (Torus d L) => F w.1 w.2.1 w.2.2)
    (α : Leaves d) :
    Measurable fun env : Env d L => ∑ σ : Spin (Torus d L),
      Real.exp (profileEnergy p (torusK d L) env.1 σ + Spatial.twist (fun _ => s) (Spatial.leafField env.2 α) σ) *
        F env.1 (Cascade.pathMarks α env.2.2) σ := by
  refine Finset.measurable_sum _ fun σ _ => ?_
  refine Measurable.mul ((measurable_profile_env p σ).add (measurable_twist_env s α σ)).exp ?_
  exact hF.comp (measurable_fst.prodMk (((measurable_pathMarks_leaf α).comp measurable_snd).prodMk measurable_const))

private lemma measurable_num_joint (p : Parameters) (s : ℝ)
    (F : Noise (Torus d L) → Pay d L (Spatial.depth d))
    (hF : Measurable fun w : Noise (Torus d L) × Path d L × Spin (Torus d L) => F w.1 w.2.1 w.2.2) :
    Measurable fun q : Env d L × Leaves d => ∑ σ : Spin (Torus d L),
      Real.exp (profileEnergy p (torusK d L) q.1.1 σ + Spatial.twist (fun _ => s) (Spatial.leafField q.1.2 q.2) σ) *
        F q.1.1 (Cascade.pathMarks q.2 q.1.2.2) σ :=
  measurable_from_prod_countable_left fun α => measurable_num_fix p s F hF α

private lemma measurable_partition_joint (p : Parameters) (s : ℝ) :
    Measurable fun q : Env d L × Leaves d =>
      Parisi.partition (fun σ : Spin (Torus d L) =>
        profileEnergy p (torusK d L) q.1.1 σ + Spatial.twist (fun _ => s) (Spatial.leafField q.1.2 q.2) σ) :=
  measurable_from_prod_countable_left fun α => measurable_partition_fix p s α

private noncomputable def leafKernel (d : Dim) (L : Side) : Kernel (Env d L) (Leaves d) where
  toFun env := env.2.1.toMeasure
  measurable' := measurable_subtype_coe.comp (measurable_fst.comp measurable_snd)

private instance leafKernel_isMarkov (d : Dim) (L : Side) : IsMarkovKernel (leafKernel d L) :=
  ⟨fun env => (show IsProbabilityMeasure (env.2.1.toMeasure) from inferInstance)⟩

private lemma measurable_leaf_integral (f : Env d L × Leaves d → ℝ) (hf : Measurable f) :
    Measurable fun env : Env d L => ∫ α, f (env, α) ∂(env.2.1.toMeasure) := by
  have h := (hf.stronglyMeasurable).integral_kernel_prod_right' (κ := leafKernel d L)
  exact h.measurable

end Helpers

public theorem auxPathSampMeas : Parisi.auxPathSampMeasStatement := by
  unfold Parisi.auxPathSampMeasStatement
  intro p d L s F hF
  obtain ⟨-, hmeas, -⟩ := hF
  have hnum := measurable_leaf_integral _ (measurable_num_joint p s F hmeas)
  have hden := measurable_leaf_integral _ (measurable_partition_joint (d := d) (L := L) p s)
  unfold Parisi.AuxPath.sampObservable Parisi.AuxPath.sampAnswer
  exact hnum.div hden

end Parisi.AuxPath.Proofs
