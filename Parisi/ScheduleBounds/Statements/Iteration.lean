module
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Order.Interval.Finset.Nat

@[expose] public section
namespace Parisi

def sbUnrollStatement : Prop :=
  ∀ (K r : ℝ) (p : ℕ) (f : ℕ → ℝ), 0 ≤ r →
    (∀ j ∈ Finset.Icc 1 p, f j ≤ K + r * f (j+1)) →
    ∀ h ≤ p, f 1 ≤ K * (∑ i ∈ Finset.range h, r^i) + r^h * f (h+1)

def sbGeometricStatement : Prop :=
  ∀ (r : ℝ) (p : ℕ), 0 ≤ r → r ≤ 1/2 → (∑ i ∈ Finset.range p, r^i) ≤ 2

def sbIterationStatement : Prop :=
  ∀ (K r : ℝ) (p : ℕ) (f : ℕ → ℝ), 0 ≤ K → 0 ≤ r → r ≤ 1/2 →
    f (p+1) ≤ 2 → (∀ j ∈ Finset.Icc 1 p, f j ≤ K + r * f (j+1)) →
    f 1 ≤ 2*K + 2*r^p

def sbTerminalExponentStatement : Prop :=
  ∀ (D : ℝ) (p m : ℕ), 0 < D → m = 2*p+2 →
    (-1 + D/m) * (p : ℝ) ≤ -(p : ℝ) + D/2

def sbTerminalPowerStatement : Prop :=
  ∀ (t D : ℝ) (p m : ℕ), 1 ≤ t → 0 < D → m = 2*p+2 →
    (Real.rpow t (-1 + D/m))^p ≤ Real.rpow t (D-p)

def sbErrorAbsorbStatement : Prop :=
  ∀ (t z : ℝ), 2 ≤ t → 4 * Real.rpow t z ≤ Real.rpow t (z+2)

def sbRemainderStatement : Prop :=
  ∀ (t D : ℝ) (p m : ℕ), 2 ≤ t → 0 < D → m = 2*p+2 →
    2 * Real.rpow t (D - (m:ℝ)/2) + 2 * (Real.rpow t (-1+D/m))^p ≤
      Real.rpow t (D+2-p)

end Parisi
