module
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section
noncomputable section
namespace Parisi

def TayLogPriceStatement : Prop :=
  ∀ (C A : ℝ) (m b n : ℕ), 1 ≤ C → 1 ≤ A → 4 ≤ m → 0 < b → 1 ≤ n →
    (b:ℝ) ≤ A * (m:ℝ)^8 → (n:ℝ) ≤ A * (m:ℝ)^4 →
    Real.log ((b:ℝ) * (C * (n+m : ℕ))^(4*m)) ≤ A * (1+8*C) * (m:ℝ)^19

def TayLogRegimeStatement : Prop :=
  ∀ C A x t : ℝ, 1 ≤ C → 1 ≤ A → 0 < x → x^20 ≤ A * t →
    A * (1+8*C) * x^19 ≤ t * (A^2 * (1+8*C) / x)

def TayAbsorptionStatement : Prop :=
  ∀ (C A d : ℝ) (m b n : ℕ), 1 ≤ C → 1 ≤ A → 0 < d → 4 ≤ m → 1 ≤ n →
    (m:ℝ)^20 ≤ A * Real.log d → (b:ℝ) ≤ A * (m:ℝ)^8 → (n:ℝ) ≤ A * (m:ℝ)^4 →
    (b:ℝ) * (C * (n+m : ℕ))^(4*m) ≤ Real.rpow d (A^2 * (1+8*C) / m)

end Parisi
