module
public import Parisi.ShiftedFields.Statements.Product
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal

@[expose] public section
noncomputable section
open MeasureTheory InformationTheory
open scoped ENNReal
namespace Parisi
open Local

variable {X : Type} [MeasurableSpace X]

def sfGap (Q P : Measure X) (x : X) : ℝ :=
  (Q.rnDeriv (Q + P) x).toReal - (P.rnDeriv (Q + P) x).toReal

def sfHalfGap (Q P : Measure X) : ℝ≥0∞ :=
  2⁻¹ * ∫⁻ x, ENNReal.ofReal |sfGap Q P x| ∂(Q + P)

def sfGapMassStatement : Prop :=
  ∀ (Y : Type) [MeasurableSpace Y] (Q P : Measure Y)
    [IsProbabilityMeasure Q] [IsProbabilityMeasure P],
    Integrable (fun x => |sfGap Q P x|) (Q + P) ∧
    (∫ x, |sfGap Q P x| ∂(Q + P)) = 2 * (sfHalfGap Q P).toReal

def sfDifferenceStatement : Prop :=
  ∀ (Y : Type) [MeasurableSpace Y] (Q P : Measure Y)
    [IsProbabilityMeasure Q] [IsProbabilityMeasure P] (f : Y → ℝ),
    Integrable f Q → Integrable f P →
    Integrable (fun x => sfGap Q P x * f x) (Q + P) ∧
    (∫ x, sfGap Q P x * f x ∂(Q + P)) = (∫ x, f x ∂Q) - ∫ x, f x ∂P

def sfAbsMeanStatement : Prop :=
  ∀ (Y : Type) [MeasurableSpace Y] (μ : Measure Y) (g f : Y → ℝ) (M : ℝ),
    Integrable (fun x => |g x|) μ → Integrable (fun x => g x * f x) μ →
    0 ≤ M → (∀ x, |f x| ≤ M) →
    |∫ x, g x * f x ∂μ| ≤ M * ∫ x, |g x| ∂μ

def sfTVBoundStatement : Prop :=
  ∀ (Y : Type) [MeasurableSpace Y] (Q P : Measure Y)
    [IsProbabilityMeasure Q] [IsProbabilityMeasure P] (f : Y → ℝ) (M : ℝ),
    Integrable f Q → Integrable f P → 0 ≤ M → (∀ x, |f x| ≤ M) →
    |(∫ x, f x ∂P) - ∫ x, f x ∂Q| ≤ M * (2 * (sfHalfGap Q P).toReal)

def sfPinskerStatement : Prop :=
  ∀ (I : Type) [Fintype I] (w v : I → ℝ),
    sfHalfGap (sfFields w) (sfFields v) ≤
      (2⁻¹ * klDiv (sfFields v) (sfFields w)) ^ (1 / 2 : ℝ)

def sfHalfRootStatement : Prop :=
  ∀ (a d : ℝ≥0∞) (D : ℝ), 0 ≤ D →
    a ≤ (2⁻¹ * d) ^ (1 / 2 : ℝ) → d ≤ ENNReal.ofReal D →
    a ≠ ∞ ∧ a.toReal ≤ Real.sqrt D

def sfFieldTVStatement : Prop :=
  ∀ (I : Type) [Fintype I] (γ : ℝ) (v : I → ℝ), 0 < γ → (∀ i, 0 ≤ v i) →
    let a := sfHalfGap (sfFields (fun _ : I => γ)) (sfFields (fun i => γ + v i))
    a ≠ ∞ ∧ a.toReal ≤ Real.sqrt (sqNorm v / (4 * γ ^ 2))

def sfNormalizeStatement : Prop :=
  ∀ (γ M S a : ℝ), 0 < γ → 0 ≤ M → 0 ≤ S →
    a ≤ Real.sqrt (S / (4 * γ ^ 2)) → M * (2 * a) ≤ M / γ * Real.sqrt S

def sfComparisonStatement : Prop :=
  ∀ (I : Type) [Fintype I] (γ : ℝ) (v : I → ℝ), 0 < γ → (∀ i, 0 ≤ v i) →
    ∀ (f : (I → ℝ) → ℝ) (M : ℝ), Measurable f → 0 ≤ M → (∀ x, |f x| ≤ M) →
      |scaledMean (fun i => γ + v i) f - scaledMean (fun _ => γ) f| ≤
        M / γ * Real.sqrt (sqNorm v)

end Parisi
