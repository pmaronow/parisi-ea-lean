module
public import Parisi.VarianceSplit.Statements.Fixed
public import Parisi.VarianceSplit.Statements.Limits
public import Parisi.Main.Interface

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology
namespace Parisi
open Parisi.Contracts Parisi.Main

theorem vsMeanLimit_of_fixedMean (ht : vsWindowTestStatement) (hm : vsFixedMeanStatement)
    (hi : vsConditionalMomentsStatement) : vsMeanLimitStatement := by
  intro S _ P k A ν Λ hf hj f i
  have he : Continuous (fun R : Arr => R 0 1) := continuous_apply_apply 0 1
  let g : C(Arr, ℝ) := ⟨fun R => f (R 0 1), f.continuous.comp he⟩
  have hg : (∫ R, g R ∂Λ.toMeasure) = ∫ x, f x ∂(onSigned ν).toMeasure := by
    rw [← hf.1.2.2.2]
    exact (integral_map_of_stronglyMeasurable he.measurable f.continuous.stronglyMeasurable).symm
  rw [← hg]
  exact ht S P k A Λ hj i g (fun d G => ∫ x, f x ∂(conditional (A d i) G).toMeasure)
    (fun d => (hi _ (P d) (A d i) f).2.2.1) (fun d G => hm _ (A d i) G f)

theorem vsSquareLimit_of_fixedSquare (ht : vsWindowTestStatement) (hq : vsFixedSquareStatement)
    (hi : vsConditionalMomentsStatement) : vsSquareLimitStatement := by
  intro S _ P k A ν Λ hf hj f i
  have h₀ : Continuous (fun R : Arr => R 0 1) := continuous_apply_apply 0 1
  have h₂ : Continuous (fun R : Arr => R 2 3) := continuous_apply_apply 2 3
  let g : C(Arr, ℝ) := ⟨pairTest f .separate, (f.continuous.comp h₀).mul (f.continuous.comp h₂)⟩
  have h := ht S P k A Λ hj i g
    (fun d G => (∫ x, f x ∂(conditional (A d i) G).toMeasure) ^ 2)
    (fun d => (hi _ (P d) (A d i) f).2.2.2.2) (fun d G => hq _ (A d i) G f)
  have hg : (∫ R, g R ∂Λ.toMeasure) =
      ((∫ x, f x ^ 2 ∂(onSigned ν).toMeasure) + 2 * (∫ x, f x ∂(onSigned ν).toMeasure) ^ 2) / 3 :=
    (hf.2 f).2
  rw [hg] at h
  exact h

theorem vsThreeLimits_of_mean_square (hm : vsMeanLimitStatement) (hq : vsSquareLimitStatement) :
    vsThreeLimitsStatement := by
  intro S _ P k A ν Λ hf hj f i
  have h := hm S P k A ν Λ hf hj
  exact ⟨h f i, h ⟨fun x => f x ^ 2, f.continuous.pow 2⟩ i, hq S P k A ν Λ hf hj f i⟩

theorem vsVarianceSplit_of_threeLimits (ht : vsThreeLimitsStatement)
    (hi : vsConditionalMomentsStatement) (hs : vsScalarSplitStatement) : VarianceSplitStatement := by
  intro S _ P k A ν Λ hf hj f i
  have h := ht S P k A ν Λ hf hj f i
  have split := hs _ _ _ _ _ h.1 h.2.1 h.2.2
  refine ⟨split.2.1, split.2.2.congr fun d => ?_⟩
  have hInt := (hi _ (P d) (A d i) f).2.2.2
  exact (integral_sub hInt.1 hInt.2).symm

end Parisi
