module
public import Parisi.Spatial.Comparison

@[expose] public section
namespace Parisi
open Spatial

def sbFourLeExpTwoStatement : Prop := 4 ≤ Real.exp 2

def sbRadiusStepStatement : Prop :=
  4 ≤ Real.exp 2 → ∀ c m R : ℕ, 2 ≤ R →
    2 ≤ growRadius c m R ∧
    (growRadius c m R : ℝ) ≤ (R : ℝ) * Real.exp ((c : ℝ) * (m : ℝ)^2 + 2)

def sbRadiusTrajectoryStatement : Prop :=
  ∀ c m j : ℕ, 2 ≤ radiusAt c m j ∧
    (radiusAt c m j : ℝ) ≤ 2 * Real.exp ((j : ℝ) * ((c : ℝ) * (m : ℝ)^2 + 2))

def sbLogFromRadiusStatement : Prop :=
  4 ≤ Real.exp 2 → ∀ (R : ℕ) (u : ℝ), 2 ≤ R → (R : ℝ) ≤ 2 * Real.exp u →
    Real.log (2 + (R : ℝ)) ≤ 2 + u

def sbLogCostStatement : Prop :=
  ∀ A c m j : ℕ, c + 4 ≤ A → 1 ≤ m → j ≤ m →
    2 + (j : ℝ) * ((c : ℝ) * (m : ℝ)^2 + 2) ≤ (A : ℝ) * (m : ℝ)^3

def sbCountStatement : Prop :=
  ∀ A c m j : ℕ, c + 4 ≤ A → 1 ≤ m → j ≤ m →
    1 ≤ countAt c m j ∧ countAt c m j ≤ A*m^4

def sbSupportStatement : Prop :=
  ∀ A c m j : ℕ, c + 4 ≤ A → 1 ≤ m → j ≤ m →
    1 ≤ countAt c m j ∧ countAt c m j ≤ A*m^4 ∧
    Real.log (2 + (radiusAt c m j : ℝ)) ≤ (A : ℝ) * (m : ℝ)^3

def sbRegimeLiftStatement : Prop :=
  ∀ (d : Dim) (A m b n R : ℕ), 1 ≤ A → 4 ≤ m →
    (m : ℝ)^20 ≤ A * Real.log d.val → b ≤ 8*A^2*m^8 →
    1 ≤ n → n ≤ A*m^4 → Real.log (2 + (R : ℝ)) ≤ (A : ℝ) * m^3 →
    extended d (8*A^2) m b n n R

def sbStagesStatement : Prop :=
  ∀ (d : Dim) (A c m b p : ℕ), 1 ≤ A → c + 4 ≤ A → 4 ≤ m → p+1 ≤ m →
    (m : ℝ)^20 ≤ A * Real.log d.val → b ≤ 8*A^2*m^8 →
    ∀ j ≤ p+1, countAt c m j ≤ A*m^4 ∧
      extended d (8*A^2) m b (countAt c m j) (countAt c m j) (radiusAt c m j)

end Parisi
