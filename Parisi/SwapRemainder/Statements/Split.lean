module
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.Order.Chebyshev

@[expose] public section
noncomputable section
namespace Parisi

def SRSplitStatement : Prop :=
  ∀ (X : Type) [Fintype X] (a p q : X → ℝ) (D H : ℝ),
    0 ≤ D → (∀ z, 0 ≤ p z) → (∀ z, 0 ≤ q z) →
    (∀ z, |a z| ≤ D * (p z + q z)) → (∑ z, |a z|) ≤ D * H^2 →
    ∃ u v : X → ℝ, (∀ z, |a z| = u z + v z) ∧
      (∀ z, 0 ≤ u z) ∧ (∀ z, u z ≤ D * p z) ∧ (∑ z, u z) ≤ D * H^2 ∧
      (∀ z, 0 ≤ v z) ∧ (∀ z, v z ≤ D * q z) ∧ (∑ z, v z) ≤ D * H^2

def SRDominatedStatement : Prop :=
  ∀ (X : Type) [Fintype X] (u p : X → ℝ) (D H : ℝ), 0 ≤ D → 0 ≤ H →
    (∀ z, 0 ≤ p z) → (∀ z, 0 ≤ u z) → (∀ z, u z ≤ D * p z) →
    (∑ z, u z) ≤ D * H^2 → ∀ F : X → ℝ,
    (∑ z, u z * |F z|) ≤ D * H * Real.sqrt (∑ z, p z * F z ^ 2)

def SRCompareStatement : Prop :=
  ∀ (X : Type) [Fintype X] (a u v q : X → ℝ) (D : ℝ),
    (∀ z, |a z| = u z + v z) → (∀ z, 0 ≤ v z) → (∀ z, v z ≤ D * q z) →
    ∀ U V : X → ℝ, |∑ z, a z * U z| ≤
      (∑ z, u z * |U z|) + (∑ z, v z * |V z|) + D * ∑ z, q z * |U z - V z|

def SRPairingStatement : Prop :=
  ∀ (X : Type) [Fintype X] (a p q : X → ℝ) (D H : ℝ),
    0 ≤ D → 0 ≤ H → (∀ z, 0 ≤ p z) → (∀ z, 0 ≤ q z) →
    (∀ z, |a z| ≤ D * (p z + q z)) → (∑ z, |a z|) ≤ D * H^2 →
    ∀ U V : X → ℝ, |∑ z, a z * U z| ≤
      D * (H * (Real.sqrt (∑ z, p z * U z ^ 2) + Real.sqrt (∑ z, q z * V z ^ 2)) +
        ∑ z, q z * |U z - V z|)

def SRAverageStatement : Prop :=
  ∀ (X : Type) [Fintype X] [Nonempty X] (a b c e : X → ℝ) (D R h : ℝ),
    0 ≤ D → 1 ≤ R → 0 ≤ h → (∀ y, 0 ≤ b y) → (∀ y, 0 ≤ c y) → (∀ y, 0 ≤ e y) →
    (∀ y, |a y| ≤ D * (R * h * (Real.sqrt (b y) + Real.sqrt (c y)) + e y)) →
    let N := (Fintype.card X : ℝ)
    |(∑ y, a y) / N| ≤ D * R *
      (h * (Real.sqrt ((∑ y, b y) / N) + Real.sqrt ((∑ y, c y) / N)) + (∑ y, e y) / N)

end Parisi
