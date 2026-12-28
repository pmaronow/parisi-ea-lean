module
public import Parisi.PinCoefficients.Statements.Integration

@[expose] public section
noncomputable section
open Filter
namespace Parisi
open Spatial
namespace PC

def rate (p : Parameters) : ℝ := 12 + 4 * (4*p.t + 2*p.γ)

def finalRate (p : Parameters) : ℝ := 4 + rate p

end PC
open PC

def PCDecayStatement : Prop :=
  ∀ (d : Dim) (q : ℕ), 4 ≤ Real.log d.val → (q:ℝ) ≤ Real.sqrt (Real.log d.val) →
    Real.exp (-(Real.log d.val)^5 / 8) ≤ tau d ^ (q+1)

def PCScaleStatement : Prop :=
  ∀ p : Parameters, ∀ᶠ d : Dim in atTop, ∀ b q : ℕ,
    (b:ℝ) ≤ Real.sqrt (Real.log d.val) → q ≤ b →
    gridRange p d b ∧ Real.exp (-(Real.log d.val)^5 / 8) ≤ tau d ^ (q+1)

def PCPenaltyExpStatement : Prop :=
  ∀ (p : Parameters) (b q : ℕ), q ≤ b → 1 ≤ b →
    penalty p b q ≤
      Real.exp (((q:ℝ)+2) + b*((q:ℝ)+2) + ((b:ℝ)+1)*((q:ℝ)+1) +
        2*b + (4*p.t + 2*p.γ)*((q:ℝ)+1)^2*b)

def PCCubicStatement : Prop :=
  ∀ (p : Parameters) (b q : ℝ), 0 ≤ q → q ≤ b → 1 ≤ b →
    (q+2) + b*(q+2) + (b+1)*(q+1) + 2*b + (4*p.t + 2*p.γ)*(q+1)^2*b ≤ rate p * b^3

def PCPenaltyStatement : Prop :=
  ∀ (p : Parameters) (b q : ℕ), q ≤ b →
    penalty p b q ≤ Real.exp (rate p * (b:ℝ)^3)

def PCAbsorbStatement : Prop :=
  ∀ (p : Parameters) (b q : ℕ), q ≤ b →
    penalty p b q ≤ Real.exp (rate p * (b:ℝ)^3) →
    (2:ℝ)^q * (1 + 2 * penalty p b q) ≤ Real.exp (finalRate p * (b:ℝ)^3)

def PCCancelStatement : Prop :=
  ∀ (p : Parameters) (d : Dim) (b q : ℕ) (M x : ℝ), 0 ≤ M →
    (2:ℝ)^q * (1 + 2 * penalty p b q) ≤ Real.exp (finalRate p * (b:ℝ)^3) →
    tau d ^ q * |x| ≤ 2 ^ q * (M * tau d ^ (q+1) * (1 + 2 * penalty p b q)) →
    |x| ≤ M * Real.exp (finalRate p * (b:ℝ)^3 - (Real.log d.val)^2)

def PCArithmeticStatement : Prop :=
  ∀ (p : Parameters) (d : Dim) (b q : ℕ) (M x : ℝ), q ≤ b → 0 ≤ M →
    tau d ^ q * |x| ≤ 2 ^ q * (M * tau d ^ (q+1) * (1 + 2 * penalty p b q)) →
    |x| ≤ M * Real.exp (finalRate p * (b:ℝ)^3 - (Real.log d.val)^2)

def PCCompareStatement : Prop :=
  ∀ (p : Parameters) (d : Dim) (L : Side) (B : Finset (Torus d L))
    (F : Spin (Torus d L) → ℝ) (W : Noise (Torus d L) → ℝ) (q : ℕ),
    (∀ σ, |F σ| ≤ 1) → weightOK B W → q ≤ B.card →
    tau d * ((B.card:ℝ)+1) ≤ 1 → Real.exp (-(Real.log d.val)^5 / 8) ≤ tau d ^ (q+1) →
    ∀ y : B → ℝ, (∀ x, 1 ≤ y x ∧ y x ≤ (B.card:ℝ)+1) →
      |gridMean p .auxiliary B F W y - gridMean p .original B F W y| ≤
        fourth W * Real.exp (-(Real.log d.val)^5 / 8) →
      |poly p d q (coeffMean p .auxiliary B F W) y -
        poly p d q (coeffMean p .original B F W) y| ≤
          fourth W * tau d ^ (q+1) * (1 + 2 * penalty p B.card q)

end Parisi
