module
public import Parisi.GrowingComparison.Statements.High
public import Parisi.Spatial.Comparison

@[expose] public section
noncomputable section
open Filter
namespace Parisi
open Spatial

def gcError (d : Dim) (C : ℝ) (p : ℕ) : ℝ := Real.rpow d.val (C - (p : ℝ))

def gcLoss (d : Dim) : ℝ := eta d + (d.val : ℝ)⁻¹

def gcSmallPins (d : Dim) (b : ℕ) : Prop :=
  (b : ℝ) ≤ Real.rpow (Real.log d.val) (9/20 : ℝ)

def gcThresholdStatement : Prop :=
  ∀ a C : ℝ, 0 < a → ∀ᶠ d : Dim in atTop,
    32 ≤ Real.log d.val ∧ C ≤ (order a d : ℝ)

def gcLogRangeStatement : Prop :=
  ∀ (d : Dim) (m : ℕ), 32 ≤ Real.log d.val → momentRange d m →
    24 ≤ (d.val : ℝ) ∧ 1 ≤ Real.sqrt (Real.log d.val) ∧
    (m : ℝ) ≤ Real.sqrt (Real.log d.val) ∧ (m : ℝ) ≤ Real.log d.val / 2 ∧
    ∀ b, gcSmallPins d b → (b : ℝ) ≤ Real.sqrt (Real.log d.val)

def gcBudgetRangeStatement : Prop :=
  ∀ (d : Dim) (m : ℕ) (C : ℝ), 4 ≤ m → (m : ℝ) ≤ Real.log d.val / 2 →
    128 ≤ C → C ≤ (m : ℝ) → 128 ≤ budget d C m ∧ budget d C m ≤ d.val

def gcPinCostStatement : Prop :=
  ∀ (d : Dim) (m b : ℕ) (U C : ℝ), 4 ≤ m → 0 < U → 9*U ≤ C →
    (m : ℝ) ≤ Real.sqrt (Real.log d.val) → (b : ℝ) ≤ Real.sqrt (Real.log d.val) →
    pinCost U b 2 0 ≤ budget d C m

def gcRankExpStatement : Prop :=
  ∀ x t : ℝ, 32 ≤ x → t ≤ x/2 →
    Real.sqrt x * (2 * Real.exp (-x^6 / 2)) ≤ Real.exp (x * (-t)) ^ 2

def gcSmallExpStatement : Prop :=
  ∀ x t : ℝ, 32 ≤ x → t ≤ x/2 →
    Real.exp (-x^2 / 2) ≤ Real.exp (x * (-t)) ∧
    4 * Real.exp (-x^5 / 2) ≤ Real.exp (x * (-t))

def gcRankStatement : Prop :=
  ∀ (d : Dim) (m b : ℕ), 32 ≤ Real.log d.val → (m : ℝ) ≤ Real.log d.val / 2 →
    (b : ℝ) ≤ Real.sqrt (Real.log d.val) → ∀ L : Side, SpectrumFacts d L →
      (b : ℝ) * rho d L ≤ gcFloor d m ^ 2

structure GcScales (d : Dim) (m : ℕ) (U K : ℝ) : Prop where
  dim : 24 ≤ (d.val : ℝ)
  lower : 128 ≤ K
  upper : K ≤ d.val
  one : 1 ≤ Real.sqrt (Real.log d.val)
  pins : ∀ b, gcSmallPins d b → (b : ℝ) ≤ Real.sqrt (Real.log d.val)
  cost : ∀ b, gcSmallPins d b → pinCost U b 2 0 ≤ K
  rank : ∀ b, gcSmallPins d b → ∀ L : Side, SpectrumFacts d L →
    (b : ℝ) * rho d L ≤ gcFloor d m ^ 2
  small : smallError d ≤ gcFloor d m
  aux : 4 * Real.exp (-(Real.log d.val)^5 / 2) ≤ gcFloor d m

def gcScalesStatement : Prop :=
  ∀ a U C : ℝ, 0 < a → 0 < U → 128 ≤ C → 9*U ≤ C → ∀ᶠ d : Dim in atTop,
    momentRange d (order a d) → GcScales d (order a d) U (budget d C (order a d))

def gcLimitsStatement : Prop :=
  ∀ (d : Dim) (L : Side), 24 ≤ (d.val : ℝ) → SpectrumFacts d L →
    0 ≤ eta d ∧ 0 ≤ gcLoss d ∧ gcLoss d ≤ 1

def gcPowerStatement : Prop :=
  ∀ (d : Dim) (p m : ℕ) (C D T : ℝ), 4 ≤ m → m = 2*p+2 →
    0 < T → D+2 ≤ C → T ≤ C →
    budget d D m ≤ budget d C m ∧ budget d T m ≤ budget d C m ∧
    Real.rpow d.val (D - (m : ℝ)/2) ≤ gcError d C p ∧
    Real.rpow d.val (D + 2 - (p : ℝ)) ≤ gcError d C p ∧
    Real.rpow d.val (T - (m : ℝ)) ≤ gcError d C p ∧ gcFloor d m ≤ gcError d C p

def gcRatioStatement : Prop :=
  ∀ (d : Dim) (m : ℕ) (C D : ℝ), D+2 ≤ C → budget d C m ≤ d.val →
    0 ≤ Real.rpow d.val (-1+D/m) ∧ Real.rpow d.val (-1+D/m) ≤ 1 ∧
    Real.rpow d.val (-1+D/m) ≤ budget d C m * (d.val : ℝ)⁻¹

def gcFourthStatement : Prop :=
  ∀ (d : Dim) (p m : ℕ) (C : ℝ), 4 ≤ m → 0 < C → 128 ≤ budget d C m →
    36 * budget d C m ^ 3 ≤ budget d (4*C) m ∧
    101 * budget d C m ^ 3 * gcError d C p ≤ gcError d (4*C) p

end Parisi
