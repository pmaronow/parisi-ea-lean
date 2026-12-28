-- Modified for this formalization. See THIRD_PARTY_NOTICES.md.
module

/- SPDX-License-Identifier: Apache-2.0 -/

public import Parisi.Vendor.Scalar.SpinGlassOrder.BP.GK.Statements

@[expose] public section

set_option autoImplicit false

namespace SpinGlass.W.GK022

open MeasureTheory SpinGlass.BP

lemma transitionLawAlong_singleton {V : Type} [Fintype V] (b : Bond V → ℝ) (c : ℝ)
    (ν : OrderParameter) (tail : List ℝ) (r : ℝ) (x : V → ℝ) :
    GRID0.transitionLawAlong b c ν tail [r] x = Measure.dirac x := rfl

lemma transitionLawAlong_cons_cons {V : Type} [Fintype V] (b : Bond V → ℝ) (c : ℝ)
    (ν : OrderParameter) (tail : List ℝ) (q r : ℝ) (rest : List ℝ) (x : V → ℝ) :
    GRID0.transitionLawAlong b c ν tail (q :: r :: rest) x =
      (GRID0.tiltedStepLaw b c ν q r (rest ++ tail) x).bind
        (GRID0.transitionLawAlong b c ν tail (r :: rest)) := rfl

lemma split_at_node {V : Type} [Fintype V] (b : Bond V → ℝ) (c : ℝ) (ν : OrderParameter)
    (hm : ∀ tail levels : List ℝ,
      Measurable (fun y : V → ℝ ↦ GRID0.transitionLawAlong b c ν tail levels y))
    (r : ℝ) (rest tail : List ℝ) (front : List ℝ) :
    ∀ x : V → ℝ,
      (GRID0.transitionLawAlong b c ν (rest ++ tail) (front ++ [r]) x).bind
          (GRID0.transitionLawAlong b c ν tail (r :: rest)) =
        GRID0.transitionLawAlong b c ν tail (front ++ r :: rest) x := by
  induction front with
  | nil =>
    intro x
    simp only [List.nil_append, transitionLawAlong_singleton]
    exact Measure.dirac_bind (hm tail (r :: rest)) x
  | cons q front' ih =>
    intro x
    cases front' with
    | nil =>

      simp only [List.nil_append, List.cons_append]
      rw [transitionLawAlong_cons_cons, transitionLawAlong_cons_cons]
      simp only [List.nil_append]
      have hdirac : GRID0.transitionLawAlong b c ν (rest ++ tail) [r] =
          (Measure.dirac : (V → ℝ) → Measure (V → ℝ)) := funext fun y ↦
        transitionLawAlong_singleton b c ν (rest ++ tail) r y
      rw [hdirac, Measure.bind_dirac]
    | cons s front'' =>

      simp only [List.cons_append] at ih ⊢
      rw [transitionLawAlong_cons_cons, transitionLawAlong_cons_cons]
      have hT : (front'' ++ [r]) ++ (rest ++ tail) = (front'' ++ r :: rest) ++ tail := by
        simp [List.append_assoc]
      rw [hT, Measure.bind_bind
        (hm (rest ++ tail) (s :: (front'' ++ [r]))).aemeasurable
        (hm tail (r :: rest)).aemeasurable]
      congr 1
      funext y
      exact ih y

theorem main : SpinGlass.BP.GK.TransitionAlongSplit := by
  unfold SpinGlass.BP.GK.TransitionAlongSplit
  intro V _ c ν hmeas b front r rest tail x
  have hm : ∀ T L : List ℝ,
      Measurable (fun y : V → ℝ ↦ GRID0.transitionLawAlong b c ν T L y) := fun T L =>
    (hmeas T L).comp measurable_prodMk_left
  exact split_at_node b c ν hm r rest tail front x

end SpinGlass.W.GK022
