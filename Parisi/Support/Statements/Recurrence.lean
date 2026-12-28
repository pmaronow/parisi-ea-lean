module
public import Parisi.Model.Public

@[expose] public section
noncomputable section
open MeasureTheory
namespace Parisi

def supportValue (f : C(Signed, ℝ)) (G : Law Signed) : ℝ :=
  ∫ x, f x ∂G.toMeasure

def supportPower (Q : Law (Law Signed)) (f : C(Signed, ℝ)) (n : ℕ) : ℝ :=
  ∫ G, (1 - supportValue f G) ^ n ∂Q.toMeasure

def supportPairs (f : C(Signed, ℝ)) (n : ℕ) (R : Arr) : ℝ :=
  ∏ j : Fin n, (1 - f (R (2 * j.val) (2 * j.val + 1)))

def supportRelabel (e : Equiv.Perm ℕ) (R : Arr) : Arr :=
  fun i j => R (e i) (e j)

def supportSwap (n : ℕ) : Equiv.Perm ℕ :=
  Equiv.swap 0 (2 * n)

def SupportBlockChangeStatement : Prop :=
  ∀ (Λ : Law Arr), GramLaw Λ → ∀ (m : ℕ) (e : Equiv.Perm ℕ)
    (F : C(Block 1 m, ℝ)) (D : Arr → ℝ),
    (∀ R, F (block m (supportRelabel e R)) = D R) →
    Measurable (supportRelabel e) ∧
    (∫ R, F (block m R) ∂Λ.toMeasure) = (∫ R, D R ∂Λ.toMeasure) ∧
    ∀ (f : C(Signed, ℝ)) (i : ℕ),
    (∫ R, F (block m R) * f (R 0 i) ∂Λ.toMeasure) =
      ∫ R, D R * f (R (e 0) (e i)) ∂Λ.toMeasure

def SupportPivotProductStatement : Prop :=
  ∀ (f : C(Signed, ℝ)) (n : ℕ),
    ∃ F : C(Block 1 (2 * n + 1), ℝ), ∀ R : Arr,
      F (block (2 * n + 1) (supportRelabel (supportSwap n) R)) = supportPairs f n R

def SupportMarginalStatement : Prop :=
  Measurable embed ∧ Measurable (fun R : Arr => R 0 1) ∧
  ∀ (ν : OrderLaw) (Λ : Law Arr), IsCascade ν Λ → ∀ f : C(Signed, ℝ),
    (∫ R, f (R 0 1) ∂Λ.toMeasure) = supportValue f (onSigned ν)

def SupportPairPowerStatement : Prop :=
  ∀ (Λ : Law Arr) (Q : Law (Law Signed)), PairMoments Λ Q →
    ∀ (f : C(Signed, ℝ)) (n : ℕ),
    supportPower Q f n = ∫ R, supportPairs f n R ∂Λ.toMeasure

def SupportPairsRegularStatement : Prop :=
  ∀ (f : C(Signed, ℝ)) (n : ℕ), Continuous (supportPairs f n) ∧
    ∀ Λ : Law Arr, Integrable (supportPairs f n) Λ.toMeasure

def SupportMeanStatement : Prop :=
  ∀ (ν : OrderLaw) (Λ : Law Arr) (Q : Law (Law Signed)),
    IsCascade ν Λ → PairMoments Λ Q → ∀ f : C(Signed, ℝ),
    (∫ G, supportValue f G ∂Q.toMeasure) = supportValue f (onSigned ν)

def SupportPairStepStatement : Prop :=
  ∀ (Λ : Law Arr) (f : C(Signed, ℝ)) (n : ℕ),
    (∫ R, supportPairs f n R * f (R (2 * n) (2 * n + 1)) ∂Λ.toMeasure) =
      (∫ R, supportPairs f n R ∂Λ.toMeasure) - ∫ R, supportPairs f (n + 1) R ∂Λ.toMeasure

def SupportPivotIdentityStatement : Prop :=
  ∀ (ν : OrderLaw) (Λ : Law Arr), IsCascade ν Λ →
    ∀ (f : C(Signed, ℝ)) (n : ℕ), 1 ≤ n →
    ((2 * n + 1 : ℕ) : ℝ) *
        (∫ R, supportPairs f n R * f (R (2 * n) (2 * n + 1)) ∂Λ.toMeasure) =
      supportValue f (onSigned ν) * (∫ R, supportPairs f n R ∂Λ.toMeasure) +
        ∑ i ∈ Finset.Ico 1 (2 * n + 1),
          ∫ R, supportPairs f n R * f (R (2 * n) (supportSwap n i)) ∂Λ.toMeasure

def SupportOldSumStatement : Prop :=
  ∀ (Λ : Law Arr) (f : C(Signed, ℝ)), (∀ x, 0 ≤ f x ∧ f x ≤ 1) → ∀ n : ℕ,
    0 ≤ ∑ i ∈ Finset.Ico 1 (2 * n + 1),
      ∫ R, supportPairs f n R * f (R (2 * n) (supportSwap n i)) ∂Λ.toMeasure

def SupportRecurrenceStatement : Prop :=
  ∀ (ν : OrderLaw) (Λ : Law Arr) (Q : Law (Law Signed)),
    IsCascade ν Λ → PairMoments Λ Q → ∀ f : C(Signed, ℝ),
    (∀ x, 0 ≤ f x ∧ f x ≤ 1) → ∀ n : ℕ, 1 ≤ n →
    supportValue f (onSigned ν) * supportPower Q f n ≤
      ((2 * n + 1 : ℕ) : ℝ) * (supportPower Q f n - supportPower Q f (n + 1))

end Parisi
