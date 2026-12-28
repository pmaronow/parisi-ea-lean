module
public import Parisi.Regression.Statements.Moments
public import Mathlib.Probability.Kernel.MeasurableIntegral

open MeasureTheory ProbabilityTheory
namespace Parisi.Regression.Proofs
open Parisi Parisi.Local Parisi.Contracts

variable {C : Radius}

private lemma measurable_sign_bool : Measurable Parisi.sign := measurable_of_finite _

private lemma measurable_feature_coord (V : Type) [Fintype V] (j : Features V) :
    Measurable (fun σ : Spin V => feature σ j) :=
  measurable_of_finite _

private lemma measurable_expMark (V : Type) [Fintype V] (q : ℝ) (a : ℕ) :
    Measurable (regExpMark (V := V) q a) := by
  have hs := measurable_sign_bool
  unfold regExpMark regY
  fun_prop

private lemma measurable_regOldMap (p : Parameters) (s : RegSite C) :
    Measurable (regOldMap p s) := by
  refine Measurable.prodMk ?_ measurable_snd
  refine Measurable.of_eval (fun j => ?_)
  exact measurable_const.mul ((measurable_pi_apply j).comp (measurable_snd.comp measurable_fst))

private lemma measurable_regM (p : Parameters) (s : RegSite C) (a : ℕ) :
    Measurable (regM p s a) := by
  have hF : Measurable (fun y : RegObs s.U => feature (y.2 a)) :=
    Measurable.of_eval (fun j : Features s.U =>
      (measurable_feature_coord s.U j).comp ((measurable_pi_apply a).comp measurable_snd))
  have hG : Measurable (fun y : RegObs s.U => gaugeNoise (y.2 a) y.1) :=
    Measurable.of_eval (fun j : Features s.U =>
      ((measurable_pi_apply j).comp hF).mul ((measurable_pi_apply j).comp measurable_fst))
  unfold regM lin
  exact Finset.measurable_sum Finset.univ
    (fun i _ => measurable_const.mul ((measurable_pi_apply i).comp hG))

private lemma stronglyMeasurable_section (p : Parameters) (s : RegSite C) (q : ℝ) (a : ℕ)
    (hG : regSampling (regBase s.U) (regTilt p s)) :
    StronglyMeasurable (regSection p s q a) := by
  unfold regSampling at hG
  obtain ⟨-, hR, -⟩ := hG
  have hκ : Measurable (fun x : RegInput s.U => (replicas (regTilt p s x)).toMeasure) :=
    measurable_subtype_coe.comp hR
  let κ : Kernel (RegInput s.U) (RegSample s.U) :=
    ⟨fun x => (replicas (regTilt p s x)).toMeasure, hκ⟩
  have : IsMarkovKernel κ := ⟨fun x => (replicas (regTilt p s x)).2⟩
  have hf : StronglyMeasurable
      (fun z : RegInput s.U × RegSample s.U => regExpMark (V := s.U) q a (regOldMap p s z)) :=
    ((measurable_expMark s.U q a).comp (measurable_regOldMap p s)).stronglyMeasurable
  exact hf.integral_kernel_prod_right' (κ := κ)

public theorem RegExpMeasurable : Parisi.RegExpMeasurableStatement := by
  unfold Parisi.RegExpMeasurableStatement
  intro p C s hG q a
  exact ⟨(measurable_expMark s.U q a).stronglyMeasurable,
    stronglyMeasurable_section p s q a hG, measurable_regM p s a⟩

end Parisi.Regression.Proofs
