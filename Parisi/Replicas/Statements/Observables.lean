module
public import Parisi.Core.Limits

@[expose] public section
noncomputable section
namespace Parisi

def RepWindowBoundStatement : Prop :=
  ∀ (V : Type) (A : Window V) (σ : ℕ → Spin V) (i j : ℕ),
    |(∑ x ∈ A.val, u σ i j x) / (A.val.card : ℝ)| ≤ 1

def RepWindowContinuousStatement : Prop :=
  ∀ (V : Type) (A : Window V), Continuous (window A)

def RepWindowValueStatement : Prop :=
  ∀ (V : Type) (A : Window V) (σ : ℕ → Spin V) (i j : ℕ),
    (window A σ i j).val = (∑ x ∈ A.val, u σ i j x) / A.val.card

def RepDiagonalStatement : Prop :=
  ∀ (V : Type) (A : Window V) (σ : ℕ → Spin V) (i : ℕ), (window A σ i i).val = 1

def RepGramExpandStatement : Prop :=
  ∀ (V : Type) [Fintype V] (w : V → ℝ) (σ : ℕ → Spin V) (n : ℕ) (a : Fin n → ℝ),
    (∑ i, ∑ j, a i * a j * weighted w σ i.val j.val) =
      ∑ x, w x * ∑ i, ∑ j, a i * a j * u σ i.val j.val x

def RepGramSquareStatement : Prop :=
  ∀ (n : ℕ) (a b : Fin n → ℝ),
    (∑ i, ∑ j, a i * a j * (b i * b j)) = (∑ i, a i * b i) ^ 2

def RepGramStatement : Prop :=
  ∀ (V : Type) [Fintype V] (w : V → ℝ) (σ : ℕ → Spin V) (n : ℕ) (a : Fin n → ℝ),
    (∑ i, ∑ j, a i * a j * weighted w σ i.val j.val) =
      ∑ x, w x * (∑ i, a i * sign (σ i.val x)) ^ 2

def RepObservablesStatement : Prop :=
  RepWindowContinuousStatement ∧ RepWindowValueStatement ∧ RepDiagonalStatement ∧
    RepGramStatement

end Parisi
