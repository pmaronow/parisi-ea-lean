module
public import Parisi.Support.Statements.Recurrence
public import Parisi.Support.Statements.Harmonic

@[expose] public section
noncomputable section
open MeasureTheory
namespace Parisi

def SupportEvalBoundsStatement : Prop :=
  ∀ f : C(Signed, ℝ), (∀ x, 0 ≤ f x ∧ f x ≤ 1) → ∀ G : Law Signed,
    Integrable (fun x => f x) G.toMeasure ∧
    0 ≤ supportValue f G ∧ supportValue f G ≤ 1

def SupportUnitIntegrableStatement : Prop :=
  ∀ (Q : Law (Law Signed)) (Y : Law Signed → ℝ), Measurable Y →
    (∀ G, 0 ≤ Y G ∧ Y G ≤ 1) → Integrable Y Q.toMeasure

def SupportSandwichStatement : Prop :=
  ∀ (Q : Law (Law Signed)) (A : Set (Law Signed)), MeasurableSet A →
    ∀ Z : Law Signed → ℝ, Integrable Z Q.toMeasure →
    (∀ G, 0 ≤ Z G ∧ Z G ≤ 1) → (∀ G ∈ A, Z G = 1) →
    Q.toMeasure.real A ≤ (∫ G, Z G ∂Q.toMeasure) ∧ (∫ G, Z G ∂Q.toMeasure) ≤ 1

def SupportAtomBoundsStatement : Prop :=
  ∀ (Q : Law (Law Signed)) (f : C(Signed, ℝ)), Measurable (supportValue f) →
    (∀ G, 0 ≤ supportValue f G ∧ supportValue f G ≤ 1) → ∀ n : ℕ,
    Q.toMeasure.real {G | supportValue f G = 0} ≤ supportPower Q f n ∧
      supportPower Q f n ≤ 1

def SupportPositiveStatement : Prop :=
  ∀ (Q : Law (Law Signed)) (f : C(Signed, ℝ)) (p : ℝ),
    Measurable (supportValue f) → (∀ G, 0 ≤ supportValue f G ∧ supportValue f G ≤ 1) →
    0 < p → (∀ n : ℕ, 1 ≤ n → p * supportPower Q f n ≤
      ((2 * n + 1 : ℕ) : ℝ) * (supportPower Q f n - supportPower Q f (n + 1))) →
    ∀ᵐ G ∂Q.toMeasure, 0 < supportValue f G

def SupportSingleTestStatement : Prop :=
  BorelSpace (Law Signed) →
  ∀ (ν : OrderLaw) (Λ : Law Arr) (Q : Law (Law Signed)),
    IsCascade ν Λ → PairMoments Λ Q →
    ∀ f : C(Signed, ℝ), (∀ x, 0 ≤ f x ∧ f x ≤ 1) →
      ∀ᵐ G ∂Q.toMeasure, 0 < supportValue f G ↔ 0 < supportValue f (onSigned ν)

end Parisi
