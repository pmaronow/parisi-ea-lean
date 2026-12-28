-- Modified for this formalization. See THIRD_PARTY_NOTICES.md.
module

public import Parisi.Vendor.Spin.SpinGlassOrder.Model

@[expose] public section

namespace SpinGlass

open MeasureTheory
open scoped ENNReal

def IsParisiPair (t γ : ℝ) (P : OrderParameter → ℝ) (μ : OrderParameter) : Prop :=
  (∀ P', IsParisiFunctional t γ P' ↔ P' = P) ∧
  (∀ μ', IsParisiMinimizer P μ' ↔ μ' = μ)

def FieldOrder {d : ℕ} (K : Lattice d → ℝ) (t γ : ℝ) (μ : OrderParameter) : Prop :=
  IsKernel K ∧ Summable (fun z => Real.sqrt (K z)) ∧
  (∃ L, IsPeriodicLimit K t γ L) ∧
  (∀ᵐ ω ∂disorderLaw K t γ,
    ∃ Γ Γ' : State (Lattice d), Γ ≠ Γ' ∧ IsGibbs ω Γ ∧ IsGibbs ω Γ') ∧
  (∃ (F : ℝ → ℝ) (right left : ℝ),
    IsPressure K t γ F ∧ HasDerivWithinAt F right (Set.Ioi 0) 0 ∧
    HasDerivWithinAt F left (Set.Iio 0) 0 ∧ ∀ L, IsPeriodicLimit K t γ L →
      (∃! ρ, IsSpectrum (fullCorrelation L) ρ) ∧
      (∃! ν, IsSpectrum (connectedCorrelation L) ν) ∧
      susceptibility L = ∞ ∧
      ∀ ν, IsSpectrum (connectedCorrelation L) ν →
        overlapVariance μ / 6 ≤ zeroAtom ν ∧
        2 * Real.sqrt (3 * zeroAtom ν) ≤ right - left ∧
        Real.sqrt (2 * overlapVariance μ) ≤ 2 * Real.sqrt (3 * zeroAtom ν))

def ZeroOrder {d : ℕ} (K : Lattice d → ℝ) (t : ℝ) (μ : OrderParameter) : Prop :=
  IsKernel K ∧ Summable (fun z => Real.sqrt (K z)) ∧
  (∃ L, IsPeriodicLimit K t 0 L) ∧
  (∀ᵐ ω ∂disorderLaw K t 0,
    ∃ Γ Γ' : State (Lattice d), Γ ≠ Γ' ∧ IsGibbs ω Γ ∧ IsGibbs ω Γ') ∧
  (∃ (F : ℝ → ℝ) (right left : ℝ),
    IsPressure K t 0 F ∧ HasDerivWithinAt F right (Set.Ioi 0) 0 ∧
    HasDerivWithinAt F left (Set.Iio 0) 0 ∧ ∀ L, IsPeriodicLimit K t 0 L →
      (∃! ρ, IsSpectrum (fullCorrelation L) ρ) ∧
      (∃! ν, IsSpectrum (connectedCorrelation L) ν) ∧
      meanOverlap L = 0 ∧ connectedCorrelation L = fullCorrelation L ∧
      susceptibility L = ∞ ∧
      ∀ ρ ν, IsSpectrum (fullCorrelation L) ρ → IsSpectrum (connectedCorrelation L) ν →
        zeroAtom ν = zeroAtom ρ ∧ overlapMoment μ 2 / 2 ≤ zeroAtom ν ∧
        2 * Real.sqrt (zeroAtom ν) ≤ right - left ∧
        Real.sqrt (2 * overlapMoment μ 2) ≤ 2 * Real.sqrt (zeroAtom ν))

def FieldWithin {d : ℕ} (μ : OrderParameter) (L : JointLaw d) (ε : ℝ) : Prop :=
  ∀ ρ ν, IsSpectrum (fullCorrelation L) ρ → IsSpectrum (connectedCorrelation L) ν →
    |zeroAtom ρ - overlapMoment μ 2| < ε ∧
    |meanOverlap L - overlapMoment μ 1| < ε ∧
    |zeroAtom ν - overlapVariance μ / 3| < ε

def ZeroWithin {d : ℕ} (μ : OrderParameter) (L : JointLaw d) (ε : ℝ) : Prop :=
  ∀ ν, IsSpectrum (connectedCorrelation L) ν →
    |zeroAtom ν - overlapMoment μ 2| < ε

def DimensionField : Prop :=
  ∀ (ell : ℕ) (w t γ : ℝ) (p : ℕ → ℤ → ℝ),
    2 ≤ ell → (0 < w ∧ w ≤ 1) → IsStepFamily ell p → 0 < t → 0 < γ →
    ∃ (P : OrderParameter → ℝ) (μ : OrderParameter), IsParisiPair t γ P μ ∧
      (0 < overlapVariance μ →
        (∃ d₀, ell ≤ d₀ ∧ ∀ d ≥ d₀, FieldOrder (dimensionKernel d ell w p) t γ μ) ∧
        (∀ ε : ℝ, 0 < ε → ∃ d₁, ell ≤ d₁ ∧ ∀ d ≥ d₁,
          ∀ L, IsPeriodicLimit (dimensionKernel d ell w p) t γ L → FieldWithin μ L ε))

def DimensionZero : Prop :=
  ∀ (ell : ℕ) (w t : ℝ) (p : ℕ → ℤ → ℝ),
    2 ≤ ell → (0 < w ∧ w ≤ 1) → IsStepFamily ell p → 0 < t →
    ∃ (P : OrderParameter → ℝ) (μ : OrderParameter), IsParisiPair t 0 P μ ∧
      (0 < overlapMoment μ 2 →
        (∃ d₀, ell ≤ d₀ ∧ ∀ d ≥ d₀, ZeroOrder (dimensionKernel d ell w p) t μ) ∧
        (∀ ε : ℝ, 0 < ε → ∃ d₁, ell ≤ d₁ ∧ ∀ d ≥ d₁,
          ∀ L, IsPeriodicLimit (dimensionKernel d ell w p) t 0 L → ZeroWithin μ L ε))

def RangeField : Prop :=
  ∀ (d : ℕ) (t γ : ℝ) (p : ℕ → ℤ → ℝ),
    1 ≤ d → IsStepFamily d p → 0 < t → 0 < γ →
    ∃ (P : OrderParameter → ℝ) (μ : OrderParameter), IsParisiPair t γ P μ ∧
      (0 < overlapVariance μ →
        (∃ m₀, 1 ≤ m₀ ∧ ∀ m ≥ m₀, FieldOrder (rangeKernel d m p) t γ μ) ∧
        (∀ ε : ℝ, 0 < ε → ∃ m₁, 1 ≤ m₁ ∧ ∀ m ≥ m₁,
          ∀ L, IsPeriodicLimit (rangeKernel d m p) t γ L → FieldWithin μ L ε))

def RangeZero : Prop :=
  ∀ (d : ℕ) (t : ℝ) (p : ℕ → ℤ → ℝ),
    1 ≤ d → IsStepFamily d p → 0 < t →
    ∃ (P : OrderParameter → ℝ) (μ : OrderParameter), IsParisiPair t 0 P μ ∧
      (0 < overlapMoment μ 2 →
        (∃ m₀, 1 ≤ m₀ ∧ ∀ m ≥ m₀, ZeroOrder (rangeKernel d m p) t μ) ∧
        (∀ ε : ℝ, 0 < ε → ∃ m₁, 1 ≤ m₁ ∧ ∀ m ≥ m₁,
          ∀ L, IsPeriodicLimit (rangeKernel d m p) t 0 L → ZeroWithin μ L ε))

end SpinGlass
