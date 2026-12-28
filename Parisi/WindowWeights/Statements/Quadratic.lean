module
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

@[expose] public section
noncomputable section
namespace Parisi

def wwOffDiagonal {V : Type} [DecidableEq V] (w : V → ℝ) (M : V → V → ℝ)
    (m : ℝ) (y z : V) : ℝ :=
  if y = z then 0 else w y * w z * (M y z - m)

def wwCenterStatement : Prop :=
  ∀ (V : Type) [Fintype V] (w : V → ℝ) (M : V → V → ℝ) (m : ℝ),
    (∑ y, w y) = 0 →
      (∑ y, ∑ z, w y * w z * M y z) =
        ∑ y, ∑ z, w y * w z * (M y z - m)

def wwDiagonalStatement : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (w : V → ℝ) (M : V → V → ℝ)
    (m : ℝ), (∀ y, M y y = 1) →
      (∑ y, ∑ z, w y * w z * (M y z - m)) =
        (1 - m) * (∑ y, w y ^ 2) + ∑ y, ∑ z, wwOffDiagonal w M m y z

def wwResidualEntryStatement : Prop :=
  ∀ (V : Type) [DecidableEq V] (w : V → ℝ) (M : V → V → ℝ) (m ε : ℝ),
    0 ≤ ε →
    (∀ y z, w y ≠ 0 → w z ≠ 0 → y ≠ z → |M y z - m| ≤ ε) →
      ∀ y z, |wwOffDiagonal w M m y z| ≤ |w y| * |w z| * ε

def wwResidualSumStatement : Prop :=
  ∀ (V : Type) [Fintype V] (w : V → ℝ) (R : V → V → ℝ) (ε : ℝ),
    (∀ y z, |R y z| ≤ |w y| * |w z| * ε) →
      |∑ y, ∑ z, R y z| ≤ (∑ y, |w y|) ^ 2 * ε

def wwQuadraticExpansionStatement : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (w : V → ℝ) (M : V → V → ℝ)
    (m : ℝ), (∑ y, w y) = 0 → (∀ y, M y y = 1) →
      (∑ y, ∑ z, w y * w z * M y z) =
        (1 - m) * (∑ y, w y ^ 2) + ∑ y, ∑ z, wwOffDiagonal w M m y z

def wwQuadraticStatement : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (w : V → ℝ) (M : V → V → ℝ)
    (m ε B : ℝ), (∑ y, w y) = 0 → (∑ y, |w y|) ≤ 2 →
    (∑ y, w y ^ 2) ≤ B → (∀ y, M y y = 1) → m ≤ 1 → 0 ≤ ε →
    (∀ y z, w y ≠ 0 → w z ≠ 0 → y ≠ z → |M y z - m| ≤ ε) →
      (∑ y, ∑ z, w y * w z * M y z) ≤ (1 - m) * B + 4 * ε

end Parisi
