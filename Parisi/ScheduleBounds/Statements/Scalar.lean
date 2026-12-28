module
public import Parisi.Spatial.Comparison
public import Parisi.Core.Interface

@[expose] public section
namespace Parisi
open Spatial Filter Topology

def sbRecurrenceStatement : Prop :=
  ∀ (d : Dim) (D : ℝ) (p m : ℕ), 2 ≤ d.val → 0 < D → m = 2*p+2 →
    Real.rpow d.val (-1+D/m) ≤ 1/2 →
    ∀ (g' : ℝ) (f : ℕ → ℝ), 0 ≤ g' → f (p+1) ≤ 2 →
    (∀ j ∈ Finset.Icc 1 p, f j ≤ budget d D m * g' +
      Real.rpow d.val (D - (m:ℝ)/2) + Real.rpow d.val (-1+D/m) * f (j+1)) →
    f 1 ≤ 2 * budget d D m * g' + Real.rpow d.val (D+2-p)

def sbSmallExponentStatement : Prop :=
  ∀ a D : ℝ, 0 < a → 0 < D → ∀ᶠ d : Dim in atTop, D / order a d ≤ 1/4

def sbEtaUpperStatement : Prop :=
  ∀ (d : Dim) (D : ℝ) (m : ℕ), D/m ≤ 1/4 →
    0 ≤ budget d D m * eta d ∧
    budget d D m * eta d ≤ (Real.log d.val)^3 / Real.rpow d.val (1/4:ℝ)

def sbRatioUpperStatement : Prop :=
  ∀ (d : Dim) (D : ℝ) (m : ℕ), D/m ≤ 1/4 →
    budget d D m * (d.val : ℝ)⁻¹ = Real.rpow d.val (-1+D/m) ∧
    Real.rpow d.val (-1+D/m) ≤ Real.rpow d.val (-(3/4):ℝ)

def sbEtaLimitStatement : Prop :=
  ∀ a D : ℝ, 0 < a → 0 < D →
    Tendsto (fun d : Dim => budget d D (order a d) * eta d) atTop (𝓝 0)

def sbSmallFactorsStatement : Prop :=
  ∀ a D : ℝ, 0 < a → 0 < D → ∀ᶠ d : Dim in atTop,
    Real.rpow d.val (-1+D/order a d) ≤ 1/2 ∧
    budget d D (order a d) * (eta d + (d.val:ℝ)⁻¹) ≤ 1/2

def sbCeilingScaleStatement : Prop :=
  ∀ (a : ℝ) (d : Dim), 0 < a → 2 ≤ d.val →
    scale d (a+1) ≤ Real.rpow d.val (rounds a d : ℝ)

def sbScaleCancelStatement : Prop :=
  ∀ (t D s v : ℝ) (p : ℕ), 0 < t → 0 < s → 0 < v →
    2 * Real.rpow t D ≤ v → s*v ≤ Real.rpow t (p : ℝ) →
    2 * Real.rpow t (D-p) ≤ s⁻¹

def sbFinalRateStatement : Prop :=
  Contracts.ScalesStatement → ∀ a D : ℝ, 0 < a → 0 < D →
    ∀ᶠ d : Dim in atTop,
      2 * Real.rpow d.val (D - rounds a d) ≤ (scale d a)⁻¹

def sbAbsorbStatement : Prop :=
  ∀ w b E : ℝ, 0 ≤ w → b ≤ 1/2 → w ≤ b*w + E → w ≤ 2*E

def sbScalarStatement : Prop :=
  Contracts.ScalesStatement → ∀ a D : ℝ, 0 < a → 0 < D →
    ∀ᶠ d : Dim in atTop, scalarBounds a D d

end Parisi
