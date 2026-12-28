module
public import Parisi.Local.Analysis

@[expose] public section
noncomputable section
namespace Parisi.WeightedInterpolation

variable {I : Type} [Fintype I]

def Weights (w : I → ℝ) : Prop := (∀ i, 0 ≤ w i) ∧ 0 < ∑ i, w i

def denom (w x : I → ℝ) : ℝ := ∑ i, w i * Real.exp (x i)

def logZ (w x : I → ℝ) : ℝ := Real.log (denom w x)

def mass (w x : I → ℝ) (i : I) : ℝ := w i * Real.exp (x i) / denom w x

def avg (r v : I → ℝ) : ℝ := ∑ i, r i * v i

def row (r : I → ℝ) (M : Matrix I I ℝ) (i : I) : ℝ :=
  r i * (M i i - ∑ j, r j * M i j)

def cost (r : I → ℝ) (M : Matrix I I ℝ) : ℝ := ∑ i, row r M i

def sizeBound (M : Matrix I I ℝ) : ℝ := ∑ i, ∑ j, |M i j|

def GibbsFactsStatement : Prop :=
  ∀ (S : Type) [Fintype S] (w : S → ℝ), Weights w → ∀ x : S → ℝ,
    0 < denom w x ∧ Weights (mass w x) ∧ ∑ i, mass w x i = 1 ∧
    (∀ v : S → ℝ, ∀ K : ℝ, (∀ i, |v i| ≤ K) → |avg (mass w x) v| ≤ K) ∧
    (∀ y : S → ℝ, ∀ K : ℝ, (∀ i, |x i - y i| ≤ K) → |logZ w x - logZ w y| ≤ K)

def RegularStatement : Prop :=
  ∀ (S : Type) [Fintype S] (w : S → ℝ), Weights w →
    Continuous (logZ w) ∧ Continuous (mass w)

def LogDerivativeStatement : Prop :=
  ∀ (S : Type) [Fintype S] (w : S → ℝ), Weights w →
    ∀ (x : ℝ → S → ℝ) (v : S → ℝ) (u : ℝ),
      (∀ i, HasDerivAt (fun s => x s i) (v i) u) →
      HasDerivAt (fun s => logZ w (x s)) (avg (mass w (x u)) v) u

def CostBoundStatement : Prop :=
  ∀ (S : Type) [Fintype S] (r : S → ℝ), (∀ i, 0 ≤ r i) → ∑ i, r i = 1 →
    ∀ M : Matrix S S ℝ, |cost r M| ≤ 2 * sizeBound M

def CostOrderStatement : Prop :=
  ∀ (S : Type) [Fintype S] (r : S → ℝ), (∀ i, 0 ≤ r i) → ∑ i, r i = 1 →
    ∀ (A B : Matrix S S ℝ) (D : ℝ), (∀ i j, B i j ≤ A i j) →
      (∀ i, A i i - B i i ≤ D) → cost r A - cost r B ≤ D

def GibbsCostStatement : Prop :=
  ∀ (S : Type) [Fintype S] (w : S → ℝ), Weights w → ∀ x : S → ℝ,
    (∀ M : Matrix S S ℝ, |cost (mass w x) M| ≤ 2 * sizeBound M) ∧
    ∀ (A B : Matrix S S ℝ) (D : ℝ), (∀ i j, B i j ≤ A i j) →
      (∀ i, A i i - B i i ≤ D) → cost (mass w x) A - cost (mass w x) B ≤ D

end Parisi.WeightedInterpolation
