module
public import Parisi.Spatial.Transfer

@[expose] public section
noncomputable section
open Filter
namespace Parisi
open Spatial

def sgRate (C D b t : ℝ) : ℝ := Real.exp (C * (b^3 + (b^2+t)*D) - D^2)

def sgRateMonoStatement : Prop :=
  ∀ C D b t b' t' : ℝ, 0 < C → 0 ≤ D → 0 ≤ b → b ≤ b' → t ≤ t' →
    sgRate C D b t ≤ sgRate C D b' t'

def sgAbsorbStatement : Prop :=
  ∀ C D b t : ℝ, ∀ k : ℕ, 0 < C → 1 ≤ D → 0 ≤ b → 0 ≤ t →
    (k:ℝ) ≤ b^2 + 2*t →
    (2:ℝ)^k * sgRate C D b k ≤ sgRate (2*(C+1)) D b t

def sgBudgetStatement : Prop :=
  ∀ m n : ℕ, ((m*n:ℕ):ℝ) ≤ (starBudget m n : ℝ)^2

def sgLogLargeStatement : Prop :=
  ∀ C : ℝ, ∀ᶠ d : Dim in atTop, 1 ≤ Real.log d.val ∧
    6*C ≤ Real.rpow (Real.log d.val) (1/10:ℝ)

def sgPowerCostStatement : Prop :=
  ∀ D : ℝ, 1 ≤ D →
    Real.rpow D (9/20:ℝ) ≤ Real.sqrt D ∧
    ∀ b t : ℝ, 0 ≤ b → 0 ≤ t → b ≤ Real.rpow D (9/20:ℝ) →
      t ≤ Real.sqrt D → b^3 + (b^2+t)*D ≤ 3 * Real.rpow D (19/10:ℝ)

def sgDecayStatement : Prop :=
  ∀ C D b t : ℝ, 0 < C → 1 ≤ D → 6*C ≤ Real.rpow D (1/10:ℝ) →
    b^3 + (b^2+t)*D ≤ 3 * Real.rpow D (19/10:ℝ) →
    sgRate C D b t ≤ Real.exp (-D^2/2)

def sgSmallStatement : Prop :=
  ∀ C : ℝ, 0 < C → ∀ᶠ d : Dim in atTop,
    1 ≤ Real.log d.val ∧
    Real.rpow (Real.log d.val) (9/20:ℝ) ≤ Real.sqrt (Real.log d.val) ∧
    ∀ b t : ℝ, 0 ≤ b → 0 ≤ t → b ≤ Real.rpow (Real.log d.val) (9/20:ℝ) →
      t ≤ Real.sqrt (Real.log d.val) → sgRate C (Real.log d.val) b t ≤ smallError d

end Parisi
