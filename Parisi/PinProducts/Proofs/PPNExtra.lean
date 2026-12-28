module
public import Parisi.PinProducts.Statements.Numerator
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.MeasureTheory.Measure.GiryMonad
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

namespace Parisi.PinProducts.Proofs

open MeasureTheory Parisi Parisi.Spatial

private lemma leaf_mass_measurable {d : Dim} {L : Side} (α : Leaves d) :
    Measurable (fun τ : Tree d L => τ.1.toMeasure ({α} : Set (Leaves d))) :=
  (Measure.measurable_coe (measurableSet_singleton α)).comp
    (measurable_subtype_coe.comp measurable_fst)

private lemma extra_eq_tsum {d : Dim} {L : Side} (a : Vec d L) (τ : Tree d L)
    (σ : Spin (Torus d L)) :
    extra a τ σ = (∑' α : Leaves d,
      ENNReal.ofReal (Real.exp (twist a (leafField τ α) σ)) *
        τ.1.toMeasure ({α} : Set (Leaves d))).toReal := by
  have h0 : (0 : Leaves d → ℝ) ≤ᵐ[τ.1.toMeasure] fun α => Real.exp (twist a (leafField τ α) σ) :=
    Filter.Eventually.of_forall fun α => Real.exp_pos _ |>.le
  have hm : AEStronglyMeasurable (fun α => Real.exp (twist a (leafField τ α) σ))
      τ.1.toMeasure :=
    (measurable_of_countable _).aestronglyMeasurable
  unfold extra
  rw [integral_eq_lintegral_of_nonneg_ae h0 hm, lintegral_countable']

public theorem PPNExtra : Parisi.PPNExtraStatement := by
  intro d L a σ hmeas
  have hfun : (fun τ : Tree d L => extra a τ σ) = fun τ =>
      (∑' α : Leaves d, ENNReal.ofReal (Real.exp (twist a (leafField τ α) σ)) *
        τ.1.toMeasure ({α} : Set (Leaves d))).toReal :=
    funext fun τ => extra_eq_tsum a τ σ
  rw [hfun]
  refine Measurable.ennreal_toReal (Measurable.tsum fun α => ?_)
  exact (hmeas α).ennreal_ofReal.mul (leaf_mass_measurable α)

end Parisi.PinProducts.Proofs
