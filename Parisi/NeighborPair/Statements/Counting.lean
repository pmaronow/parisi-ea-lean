module
public import Mathlib.Data.Finset.Prod
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Analysis.Real.Sqrt

@[expose] public section
noncomputable section
namespace Parisi

def npBad {V : Type} [DecidableEq V] (x z : V) (A B : Finset V) : Finset (V × V) :=
  (A ×ˢ B).filter fun w => w.1 = z ∨ w.2 = x ∨ w.1 = w.2

def npCollisionCountStatement : Prop :=
  ∀ (V : Type) [DecidableEq V] (x z : V) (A B : Finset V) (n : ℕ),
    A.card = n → B.card = n → (npBad x z A B).card ≤ 3 * n

def npCollisionFractionStatement : Prop :=
  ∀ (V : Type) [DecidableEq V] (x z : V) (A B : Finset V) (n : ℕ),
    0 < n → A.card = n → B.card = n →
    ((npBad x z A B).card : ℝ) / (A ×ˢ B).card ≤ 3 / (n : ℝ)

def npMeanDeviationStatement : Prop :=
  ∀ (I : Type) (S : Finset I) (m : ℝ) (f : I → ℝ), S.Nonempty →
    |m - (∑ i ∈ S, f i) / S.card| ≤ (∑ i ∈ S, |m - f i|) / S.card

def npExceptionalSumStatement : Prop :=
  ∀ (I : Type) [DecidableEq I] (S E : Finset I) (g : I → ℝ) (r : ℝ),
    E ⊆ S → 0 ≤ r → (∀ i ∈ S, i ∉ E → g i ≤ r) → (∀ i ∈ E, g i ≤ 2) →
    (∑ i ∈ S, g i) ≤ r * S.card + 2 * E.card

def npExceptionalMeanStatement : Prop :=
  ∀ (I : Type) [DecidableEq I] (S E : Finset I) (m : ℝ) (f : I → ℝ) (r : ℝ),
    S.Nonempty → E ⊆ S → 0 ≤ r →
    (∀ i ∈ S, i ∉ E → |m - f i| ≤ r) → (∀ i ∈ E, |m - f i| ≤ 2) →
    |m - (∑ i ∈ S, f i) / S.card| ≤ r + 2 * ((E.card : ℝ) / S.card)

def npRateStatement : Prop :=
  ∀ D C q : ℝ, 1 ≤ D → q ≤ 3 / (2 * D) →
    C / Real.sqrt D + C / Real.sqrt D + 2 * q ≤ (2 * C + 3) / Real.sqrt D

def npProductMeanStatement : Prop :=
  ∀ (V : Type) [DecidableEq V] (x z : V) (A B : Finset V) (d : ℕ)
      (m : ℝ) (f : V × V → ℝ) (C : ℝ),
    0 < d → A.card = 2 * d → B.card = 2 * d → 0 < C →
    (∀ w ∈ A ×ˢ B, w ∉ npBad x z A B →
      |m - f w| ≤ C / Real.sqrt d + C / Real.sqrt d) →
    (∀ w ∈ npBad x z A B, |m - f w| ≤ 2) →
    |m - (∑ w ∈ A ×ˢ B, f w) / (A ×ˢ B).card| ≤ (2 * C + 3) / Real.sqrt d

end Parisi
