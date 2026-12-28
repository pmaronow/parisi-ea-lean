module
public import Parisi.WindowCoupling.Statements.Cutoff

namespace Parisi.WindowCoupling.Proofs

open MeasureTheory Filter

private lemma sameTest_eq (R : Parisi.Arr) :
    Parisi.Main.pairTest Subtype.val Parisi.Main.Pattern.same R =
      (R 0 1).val * (R 0 1).val := rfl

private lemma measurable_entry01 :
    Measurable fun R : Parisi.Arr => R 0 1 :=
  (measurable_pi_apply 1).comp (measurable_pi_apply 0)

private lemma measurable_sameTest :
    Measurable fun R : Parisi.Arr => (R 0 1).val * (R 0 1).val :=
  (measurable_subtype_coe.comp measurable_entry01).mul
    (measurable_subtype_coe.comp measurable_entry01)

private lemma sameTest_nonneg (R : Parisi.Arr) :
    0 ≤ (R 0 1).val * (R 0 1).val :=
  mul_self_nonneg _

private lemma sameTest_le_one (R : Parisi.Arr) :
    (R 0 1).val * (R 0 1).val ≤ 1 := by
  have h := (R 0 1).property
  obtain ⟨h1, h2⟩ := h
  nlinarith

public theorem WCMoment : Parisi.WCMomentStatement := by
  intro Λ
  have hint : MeasureTheory.Integrable
      (fun R : Parisi.Arr => (R 0 1).val * (R 0 1).val) Λ.toMeasure := by
    refine Integrable.of_bound measurable_sameTest.aestronglyMeasurable 1 ?_
    refine Filter.Eventually.of_forall fun R => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (sameTest_nonneg R)]
    exact sameTest_le_one R
  have hmeas : Measurable (Parisi.Main.pairTest Subtype.val Parisi.Main.Pattern.same) := by
    have : Parisi.Main.pairTest Subtype.val Parisi.Main.Pattern.same =
        fun R : Parisi.Arr => (R 0 1).val * (R 0 1).val :=
      funext sameTest_eq
    rw [this]
    exact measurable_sameTest
  have hintT : MeasureTheory.Integrable
      (Parisi.Main.pairTest Subtype.val Parisi.Main.Pattern.same) Λ.toMeasure := by
    have : Parisi.Main.pairTest Subtype.val Parisi.Main.Pattern.same =
        fun R : Parisi.Arr => (R 0 1).val * (R 0 1).val :=
      funext sameTest_eq
    rw [this]
    exact hint
  refine ⟨hmeas, hintT, ?_, ?_⟩
  · unfold Parisi.Main.pairMoment
    exact integral_nonneg fun R => by
      rw [sameTest_eq]
      exact sameTest_nonneg R
  · unfold Parisi.Main.pairMoment
    have hle : ∫ R, Parisi.Main.pairTest Subtype.val Parisi.Main.Pattern.same R ∂Λ.toMeasure
        ≤ ∫ _R : Parisi.Arr, (1 : ℝ) ∂Λ.toMeasure :=
      integral_mono hintT (integrable_const 1) fun R => by
        rw [sameTest_eq]
        exact sameTest_le_one R
    refine hle.trans (le_of_eq ?_)
    simp

end Parisi.WindowCoupling.Proofs
