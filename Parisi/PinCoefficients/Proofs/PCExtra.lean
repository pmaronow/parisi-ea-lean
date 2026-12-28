module
public import Parisi.PinCoefficients.Statements.Basic

namespace Parisi.PinCoefficients.Proofs

open MeasureTheory
open Parisi Parisi.Spatial Parisi.Cascade

variable {d : Dim} {L : Side}

private lemma measurable_leafField_pc (α : Leaves d) :
    Measurable fun τ : Tree d L => leafField τ α := by
  refine Measurable.of_eval fun x => ?_
  unfold leafField pathAt pathMarks
  refine Measurable.const_mul (Finset.measurable_sum _ fun i _ => ?_) _
  by_cases h : i.val < depth d
  · simp only [h, ite_true]
    exact (measurable_pi_apply x).comp
      ((measurable_pi_apply (child α i)).comp ((measurable_pi_apply i).comp measurable_snd))
  · simp only [h, ite_false]
    exact measurable_const

private lemma measurable_twist_leaf_pc (a : Vec d L) (σ : Spin (Torus d L)) (α : Leaves d) :
    Measurable fun τ : Tree d L => Real.exp (twist a (leafField τ α) σ) := by
  unfold twist
  refine Real.continuous_exp.measurable.comp (Finset.measurable_sum _ fun x _ => ?_)
  exact (((measurable_pi_apply x).comp (measurable_leafField_pc α)).const_mul (a x)).mul_const _

private lemma measurable_mass_pc (α : Leaves d) :
    Measurable fun τ : Tree d L => τ.1.toMeasure {α} :=
  (Measure.measurable_coe (measurableSet_singleton α)).comp
    (measurable_subtype_coe.comp measurable_fst)

private lemma measurable_extra_sum_pc (a : Vec d L) (σ : Spin (Torus d L)) :
    Measurable fun τ : Tree d L =>
      ∑' α : Leaves d, ENNReal.ofReal (Real.exp (twist a (leafField τ α) σ)) * τ.1.toMeasure {α} :=
  Measurable.tsum fun α =>
    (measurable_twist_leaf_pc a σ α).ennreal_ofReal.mul (measurable_mass_pc α)

private lemma extra_eq_tsum_pc (a : Vec d L) (τ : Tree d L) (σ : Spin (Torus d L)) :
    extra a τ σ = (∑' α : Leaves d,
      ENNReal.ofReal (Real.exp (twist a (leafField τ α) σ)) * τ.1.toMeasure {α}).toReal := by
  unfold extra
  have hnn : ∀ᵐ α ∂τ.1.toMeasure, (0 : ℝ) ≤ Real.exp (twist a (leafField τ α) σ) :=
    ae_of_all _ fun α => (Real.exp_pos _).le
  have hm : AEStronglyMeasurable
      (fun α : Leaves d => Real.exp (twist a (leafField τ α) σ)) τ.1.toMeasure :=
    (measurable_of_countable _).aestronglyMeasurable
  rw [integral_eq_lintegral_of_nonneg_ae hnn hm, lintegral_countable']

public theorem PCExtra : Parisi.PCExtraStatement := by
  unfold Parisi.PCExtraStatement
  intro d L a σ
  have h : (fun τ : Tree d L => extra a τ σ) = fun τ : Tree d L =>
      (∑' α : Leaves d,
        ENNReal.ofReal (Real.exp (twist a (leafField τ α) σ)) * τ.1.toMeasure {α}).toReal :=
    funext fun τ => extra_eq_tsum_pc a τ σ
  rw [h]
  exact (measurable_extra_sum_pc a σ).ennreal_toReal

end Parisi.PinCoefficients.Proofs
