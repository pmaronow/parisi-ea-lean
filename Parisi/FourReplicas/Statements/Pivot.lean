module
public import Parisi.Main.Data

@[expose] public section
noncomputable section
open MeasureTheory
namespace Parisi
open Main

def FourGGThreeStatement : Prop :=
  ∀ Λ : Law Arr, GG Λ → ∀ f : C(Signed, ℝ),
    3 * (∫ R, f (R 1 2) * f (R 0 3) ∂Λ.toMeasure) =
      (∫ R, f (R 1 2) ∂Λ.toMeasure) * (∫ R, f (R 0 1) ∂Λ.toMeasure) +
        ((∫ R, f (R 1 2) * f (R 0 1) ∂Λ.toMeasure) +
         (∫ R, f (R 1 2) * f (R 0 2) ∂Λ.toMeasure))

def FourGGTwoStatement : Prop :=
  ∀ Λ : Law Arr, GG Λ → ∀ f : C(Signed, ℝ),
    2 * (∫ R, pairTest f .share R ∂Λ.toMeasure) =
      (∫ R, f (R 0 1) ∂Λ.toMeasure) ^ 2 + (∫ R, pairTest f .same R ∂Λ.toMeasure)

def FourMarginalStatement : Prop :=
  ∀ (ν : OrderLaw) (Λ : Law Arr), IsCascade ν Λ →
    Measurable (fun R : Arr => R 0 1) ∧
    ∀ f : C(Signed, ℝ), Integrable (fun R : Arr => f (R 0 1)) Λ.toMeasure ∧
      Integrable f (onSigned ν).toMeasure ∧
      (∫ R, f (R 0 1) ∂Λ.toMeasure) = ∫ x, f x ∂(onSigned ν).toMeasure

def FourRelabelStatement : Prop :=
  ∀ Λ : Law Arr, GramLaw Λ → ∀ e : Equiv.Perm ℕ,
    Measurable (fun (R : Arr) i j => R (e i) (e j)) ∧
    ∀ H G : Arr → ℝ, Continuous H →
      (∀ R : Arr, Gram R → H (fun i j => R (e i) (e j)) = G R) →
      Integrable H Λ.toMeasure ∧ Integrable G Λ.toMeasure ∧
      (∫ R, G R ∂Λ.toMeasure) = ∫ R, H R ∂Λ.toMeasure

def FourSwapsStatement : Prop :=
  ∃ p q : Equiv.Perm ℕ, ∀ R : Arr, Gram R → ∀ f : C(Signed, ℝ),
    pairTest f .share (fun i j => R (p i) (p j)) = f (R 1 2) * f (R 0 1) ∧
    pairTest f .share (fun i j => R (q i) (q j)) = f (R 1 2) * f (R 0 2)

def FourRotateStatement : Prop :=
  ∀ Λ : Law Arr, GramLaw Λ → ∀ f : C(Signed, ℝ),
    (∫ R, f (R 1 2) ∂Λ.toMeasure) = (∫ R, f (R 0 1) ∂Λ.toMeasure) ∧
    (∫ R, f (R 1 2) * f (R 0 3) ∂Λ.toMeasure) =
      ∫ R, pairTest f .separate R ∂Λ.toMeasure

def FourCopiesStatement : Prop :=
  ∀ Λ : Law Arr, GramLaw Λ → ∀ f : C(Signed, ℝ),
    (∫ R, f (R 1 2) * f (R 0 1) ∂Λ.toMeasure) = (∫ R, pairTest f .share R ∂Λ.toMeasure) ∧
    (∫ R, f (R 1 2) * f (R 0 2) ∂Λ.toMeasure) = ∫ R, pairTest f .share R ∂Λ.toMeasure

def FourSingleStatement : Prop :=
  ∀ (ν : OrderLaw) (Λ : Law Arr), IsCascade ν Λ → ∀ f : C(Signed, ℝ),
    (∫ R, f (R 0 1) ∂Λ.toMeasure) = (∫ x, f x ∂(onSigned ν).toMeasure) ∧
    (∫ R, pairTest f .same R ∂Λ.toMeasure) = ∫ x, f x ^ 2 ∂(onSigned ν).toMeasure

def FourSharedStatement : Prop :=
  ∀ (ν : OrderLaw) (Λ : Law Arr), IsCascade ν Λ → ∀ f : C(Signed, ℝ),
    2 * (∫ R, pairTest f .share R ∂Λ.toMeasure) =
      (∫ x, f x ∂(onSigned ν).toMeasure) ^ 2 + (∫ x, f x ^ 2 ∂(onSigned ν).toMeasure)

def FourPivotStatement : Prop :=
  ∀ (ν : OrderLaw) (Λ : Law Arr), IsCascade ν Λ → ∀ f : C(Signed, ℝ),
    3 * (∫ R, pairTest f .separate R ∂Λ.toMeasure) =
      (∫ x, f x ∂(onSigned ν).toMeasure) ^ 2 +
        2 * (∫ R, pairTest f .share R ∂Λ.toMeasure)

def FourSolveStatement : Prop :=
  ∀ u w A B : ℝ, 2 * A = u ^ 2 + w → 3 * B = u ^ 2 + 2 * A →
    A = (w + u ^ 2) / 2 ∧ B = (w + 2 * u ^ 2) / 3

def FourTestsStatement : Prop :=
  ∀ (ν : OrderLaw) (Λ : Law Arr), IsCascade ν Λ → FourMoments ν Λ

end Parisi
