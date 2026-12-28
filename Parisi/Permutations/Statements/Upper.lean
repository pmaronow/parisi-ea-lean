module
public import Parisi.Permutations.Statements.Average
public import Parisi.Cascade.Interface

@[expose] public section
noncomputable section
namespace Parisi
open Local Contracts

def PermSKValidStatement : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V], ValidProfile (skK V)

def PermSKRowStatement : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (A Q : Profile V) (c : ℝ),
    ValidProfile A → (∀ i j, i ≠ j → A i j = c) → (∀ i j, 0 ≤ Q i j ∧ Q i j ≤ 1) →
    ∀ i, (∑ j, permSlope (skK V) A Q i j) ≤
      ((Fintype.card V : ℝ) - 1) * max (c - 1 / (Fintype.card V : ℝ)) 0

def PermCorrectionStatement : Prop :=
  ∀ n r : ℝ, 1 < n →
    (n - 1) * max (r / (n - 1) - 1 / n) 0 = max (r - (1 - 1 / n)) 0

def PermExcessStatement : Prop :=
  ∀ (p : Parameters) (V : Type) [Fintype V] [DecidableEq V] (K : Profile V),
    2 ≤ Fintype.card V → ValidProfile K →
    mean (fun i => ∑ j, permSlope (skK V) (permAverage K) (pairQ p (skK V)) i j) ≤
      max (mean (row K) - (1 - 1 / (Fintype.card V : ℝ))) 0

def PermPressureStepStatement : Prop :=
  ConcavityStatement →
  ∀ (p : Parameters) (V : Type) [Fintype V] [DecidableEq V] [Nonempty V] (K L : Profile V),
    ValidProfile K → ValidProfile L →
    pressure p L ≤ pressure p K + p.t / 4 * mean (fun i => ∑ j, permSlope K L (pairQ p K) i j)

def PermPressureComparisonStatement : Prop :=
  ConcavityStatement →
  ∀ (p : Parameters) (V : Type) [Fintype V] [DecidableEq V] (K : Profile V),
    2 ≤ Fintype.card V → ValidProfile K →
    pressure p K ≤ pressure p (skK V) + p.t / 4 *
      max (mean (row K) - (1 - 1 / (Fintype.card V : ℝ))) 0

def PermSKUpperStatement : Prop :=
  GuerraStatement → ParisiMinimumStatement →
  ∀ (p : Parameters) (V : Type) [Fintype V] [DecidableEq V] [Nonempty V],
    pressure p (skK V) ≤ optimum p

def PermPressureUpperStatement : Prop :=
  ConcavityStatement → GuerraStatement → ParisiMinimumStatement →
  ∀ (p : Parameters) (V : Type) [Fintype V] [DecidableEq V] (K : Profile V),
    2 ≤ Fintype.card V → ValidProfile K →
    pressure p K ≤ optimum p + p.t / 4 *
      max (mean (row K) - (1 - 1 / (Fintype.card V : ℝ))) 0

end Parisi
