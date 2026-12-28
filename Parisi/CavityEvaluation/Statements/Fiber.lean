module
public import Parisi.CavityEvaluation.Statements.Moments

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
namespace Parisi
open Parisi.Cascade Parisi.Contracts

def ceU (h y : ℝ) : ℝ := (2 * Real.cosh (h + y)) / (2 * Real.cosh h)

def ceMean (h : ℝ) (ν : Law ℝ) : ℝ := ∫ y, ceU h y ∂ν.toMeasure

def ceAverage (n : ℕ) (f : ℝ → ℝ) (x : Fin n → ℝ) : ℝ :=
  (∑ i, f (x i)) / n

def ceSample (n : ℕ) (h : ℝ) : (Fin n → ℝ) → ℝ :=
  ceAverage n (fun y => 2 * Real.cosh (h + y))

def ceLog (n : ℕ) (h : ℝ) (x : Fin n → ℝ) : ℝ := Real.log (ceSample n h x)

def ceGood (h : ℝ) (ν : Law ℝ) : Prop :=
  Integrable (fun y => 2 * Real.cosh (h + y)) ν.toMeasure ∧
  Integrable (fun y => Real.exp y) ν.toMeasure ∧
  Integrable (fun y => Real.exp (-y)) ν.toMeasure ∧ 0 < coshMean h ν

def ceControls (h u b m : ℝ) : Prop :=
  0 < u ∧ m = 2 * Real.cosh h * u ∧
  u ^ 2 ≤ b ∧ u⁻¹ ^ 2 ≤ b ∧ 0 ≤ Real.log m ∧ Real.log m ≤ terminal h + b

def ceRatioStatement : Prop :=
  ∀ h y : ℝ, Real.exp (-|y|) ≤ ceU h y ∧ ceU h y ≤ Real.exp |y|

def ceExpBoundsStatement : Prop :=
  ∀ y : ℝ, Real.exp |y| ≤ ceEnvelope y ∧ (Real.exp |y|) ^ 2 ≤ ceEnvelope y

def ceUnitBoundsStatement : Prop :=
  ∀ h y : ℝ, 0 < ceU h y ∧ ceU h y ^ 2 ≤ ceEnvelope y ∧
    (ceU h y)⁻¹ ^ 2 ≤ ceEnvelope y

def ceSignedStatement : Prop :=
  ∀ ν : Law ℝ, Integrable ceEnvelope ν.toMeasure →
    (∀ y, Real.exp |y| ≤ ceEnvelope y) →
      Integrable (fun y => Real.exp y) ν.toMeasure ∧
      Integrable (fun y => Real.exp (-y)) ν.toMeasure

def ceRawFormulaStatement : Prop :=
  ∀ (ν : Law ℝ) (h : ℝ), Integrable (fun y => Real.exp y) ν.toMeasure →
    Integrable (fun y => Real.exp (-y)) ν.toMeasure →
      Integrable (fun y => 2 * Real.cosh (h + y)) ν.toMeasure ∧
      2 ≤ coshMean h ν ∧
      coshMean h ν = Real.exp h * (∫ y, Real.exp y ∂ν.toMeasure) +
        Real.exp (-h) * (∫ y, Real.exp (-y) ∂ν.toMeasure)

def ceNormalizedStatement : Prop :=
  ∀ (ν : Law ℝ) (h : ℝ), Integrable ceEnvelope ν.toMeasure →
    2 ≤ coshMean h ν → (∀ y, ceU h y ^ 2 ≤ ceEnvelope y) →
      MemLp (ceU h) 2 ν.toMeasure ∧ 0 < ceMean h ν ∧
      coshMean h ν = 2 * Real.cosh h * ceMean h ν

def ceTangentStatement : Prop :=
  ∀ a u : ℝ, 0 < a → 0 < u →
    a ^ 2 + (2 * a) * (u - a) ≤ u ^ 2 ∧
    a⁻¹ ^ 2 + (-2 * a⁻¹ ^ 3) * (u - a) ≤ u⁻¹ ^ 2

def ceIntegrateLineStatement : Prop :=
  ∀ (ν : Law ℝ) (f g : ℝ → ℝ), Integrable f ν.toMeasure → Integrable g ν.toMeasure →
    ∀ m c : ℝ, (∀ y, m + c * (f y - (∫ t, f t ∂ν.toMeasure)) ≤ g y) →
      m ≤ ∫ y, g y ∂ν.toMeasure

def ceMeanSquaresStatement : Prop :=
  ∀ (ν : Law ℝ) (h : ℝ), Integrable ceEnvelope ν.toMeasure →
    MemLp (ceU h) 2 ν.toMeasure → 0 < ceMean h ν →
      ceMean h ν ^ 2 ≤ ceBudget ν ∧ (ceMean h ν)⁻¹ ^ 2 ≤ ceBudget ν

def ceLogBoundsStatement : Prop :=
  ∀ h u b m : ℝ, 0 < u → m = 2 * Real.cosh h * u → 2 ≤ m →
    u ^ 2 ≤ b → u⁻¹ ^ 2 ≤ b → ceControls h u b m

def ceFiberStatement : Prop :=
  ∀ ν : Law ℝ, Integrable ceEnvelope ν.toMeasure → ∀ h : ℝ,
    ceGood h ν ∧ MemLp (ceU h) 2 ν.toMeasure ∧
    ceControls h (ceMean h ν) (ceBudget ν) (coshMean h ν) ∧
    coshMean h ν = Real.exp h * (∫ y, Real.exp y ∂ν.toMeasure) +
      Real.exp (-h) * (∫ y, Real.exp (-y) ∂ν.toMeasure)

def ceEmpiricalStatement : Prop :=
  ∀ n : ℕ, 0 < n → ∀ x : Fin n → ℝ, ∃ ν : Law ℝ,
    ∀ f : ℝ → ℝ, Integrable f ν.toMeasure ∧ (∫ y, f y ∂ν.toMeasure) = ceAverage n f x

def ceSampleBoundsStatement : Prop :=
  ∀ n : ℕ, 0 < n → ∀ (h : ℝ) (x : Fin n → ℝ),
    ceControls h (ceAverage n (ceU h) x) (ceAverage n ceEnvelope x) (ceSample n h x)

end Parisi
