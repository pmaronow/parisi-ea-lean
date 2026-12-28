module
public import Parisi.Spatial.Comparison

@[expose] public section
namespace Parisi
open Spatial Filter

def sbDimLimitStatement : Prop :=
  Tendsto (fun d : Dim => (d.val : ℝ)) atTop atTop

def sbLogLimitStatement : Prop :=
  Tendsto (fun d : Dim => Real.log d.val) atTop atTop

def sbLogPowerLimitStatement : Prop :=
  ∀ s : ℝ, 0 < s →
    Tendsto (fun d : Dim => Real.rpow (Real.log d.val) s) atTop atTop

def sbGrowthStatement : Prop :=
  ∀ a : ℝ, 0 < a → Tendsto (rounds a) atTop atTop ∧
    Tendsto (fun d : Dim => (order a d : ℝ)) atTop atTop

def sbOrderUpperStatement : Prop :=
  ∀ (a : ℝ) (d : Dim), 0 < a → 1 ≤ Real.log d.val →
    (order a d : ℝ) ≤ (2*a+6) * Real.rpow (Real.log d.val) (1/20:ℝ)

def sbOrderPowerStatement : Prop :=
  ∀ (x C : ℝ) (A m : ℕ), 1 ≤ x → (m : ℝ) ≤ C * Real.rpow x (1/20:ℝ) →
    C^20 ≤ (A : ℝ) → (m : ℝ)^20 ≤ A*x

def sbOrderProfileStatement : Prop :=
  ∀ a : ℝ, 0 < a → ∀ A : ℕ, (2*a+6)^20 ≤ (A : ℝ) →
    ∀ᶠ d : Dim in atTop,
      let m := order a d
      momentRange d m ∧ (m : ℝ)^20 ≤ A * Real.log d.val ∧
      (m : ℝ) ≤ (2*a+6) * Real.rpow (Real.log d.val) (1/20:ℝ)

def sbStarPolynomialStatement : Prop :=
  ∀ A m : ℕ, 1 ≤ A → 1 ≤ m →
    let b := starBudget (A*m^4) (A*m^4)
    2*A*m^4 ≤ b ∧ b ≤ 8*A^2*m^8

def sbPinPowerStatement : Prop :=
  ∀ (x C : ℝ) (A m : ℕ), 1 ≤ x →
    (m : ℝ) ≤ C * Real.rpow x (1/20:ℝ) →
    8 * (A : ℝ)^2 * C^8 ≤ Real.rpow x (1/20:ℝ) →
    ((8*A^2*m^8 : ℕ) : ℝ) ≤ Real.rpow x (9/20:ℝ)

def sbStarDimensionStatement : Prop :=
  ∀ (d : Dim) (k b : ℕ), 1 ≤ Real.log d.val → k ≤ b →
    (b : ℝ) ≤ Real.rpow (Real.log d.val) (9/20:ℝ) → k < d.val

def sbStarProfileStatement : Prop :=
  ∀ (A : ℕ) (C : ℝ), 1 ≤ A → ∀ᶠ d : Dim in atTop,
    ∀ m : ℕ, 1 ≤ m → (m : ℝ) ≤ C * Real.rpow (Real.log d.val) (1/20:ℝ) →
    let b := starBudget (A*m^4) (A*m^4)
    2*A*m^4 < d.val ∧ b ≤ 8*A^2*m^8 ∧
      (b : ℝ) ≤ Real.rpow (Real.log d.val) (9/20:ℝ)

def sbScheduleStatement : Prop :=
  ∀ a : ℝ, 0 < a → ∀ c : ℕ, 1 ≤ c →
    ∃ A : ℕ, 1 ≤ A ∧ ∀ᶠ d : Dim in atTop, scheduleOK a c A d

end Parisi
