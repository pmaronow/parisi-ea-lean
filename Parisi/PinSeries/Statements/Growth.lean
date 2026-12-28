module
public import Parisi.PinSeries.Statements.Common

@[expose] public section
noncomputable section
namespace Parisi
open Spatial

def PsGUpperCostStatement : Prop :=
  ∀ (C : ℝ) (d : Dim) (A m b n : ℕ), 1 ≤ C → regime d A m b n →
    pinCost C b n n ≤ Real.exp (9 * C * (A:ℝ)^3 * (m:ℝ)^19)

def PsGOrderStatement : Prop :=
  ∀ A m : ℕ, 1 ≤ A → 4 ≤ m →
    let q := 100 * (A:ℝ) * (m:ℝ)^6
    1 ≤ q ∧ 0 < (m:ℝ)^2 ∧ q / (m:ℝ)^2 = ((100 * A * m^4 : ℕ) : ℝ)

def PsGLogCostStatement : Prop :=
  ∀ (C : ℝ) (A m : ℕ), 1 ≤ C → 1 ≤ A → 4 ≤ m →
    let q := 100 * (A:ℝ) * (m:ℝ)^6
    q * Real.log (C * q) / (m:ℝ)^2 ≤ 10000 * C * (A:ℝ)^2 * (m:ℝ)^19

def PsGPinCostStatement : Prop :=
  ∀ (C : ℝ) (d : Dim) (A m b n : ℕ), 1 ≤ C → regime d A m b n →
    let q := 100 * (A:ℝ) * (m:ℝ)^6
    C * b * ((n:ℝ) + q + 1)^2 / (m:ℝ)^2 ≤ 102^2 * C * (A:ℝ)^3 * (m:ℝ)^19

def PsGRootStatement : Prop :=
  ∀ (C q M : ℝ) (b n k e : ℕ), 1 ≤ C → 1 ≤ q → 0 < M → q / M = e →
    let w := Real.rpow (min 1 (tailCost C b n k q)) (1 / M)
    0 ≤ w ∧ w ≤ Real.exp (q * Real.log (C * q) / M +
      C * b * ((n:ℝ) + q + 1)^2 / M) / (1 + (k:ℝ))^e

def PsGPolynomialStatement : Prop :=
  ∀ A m k : ℕ, 1 ≤ A → 4 ≤ m →
    ((k:ℝ) + A * m^8)^(A*m^3) ≤
      Real.exp ((A:ℝ)^2 * (m:ℝ)^19) * (1 + (k:ℝ))^(A*m^3)

def PsGExponentsStatement : Prop :=
  ∀ A m n : ℕ, 1 ≤ A → 4 ≤ m → n ≤ A*m^4 →
    n - 1 + A*m^3 + 2 ≤ 100*A*m^4

def PsGProductStatement : Prop :=
  ∀ (B F W x y r : ℝ) (a h e : ℕ), 1 ≤ r → a + h + 2 ≤ e →
    0 ≤ B → B ≤ r^a → 0 ≤ F → F ≤ Real.exp x * r^h →
    0 ≤ W → W ≤ Real.exp y / r^e →
    0 ≤ B * F * W ∧ B * F * W ≤ Real.exp (x + y) * (1 / r^2)

def PsGSquareStatement : Prop :=
  ∀ (f : ℕ → ℝ) (x : ℝ),
    (∀ k : ℕ, 0 ≤ f k ∧ f k ≤ Real.exp x * (1 / (1 + (k:ℝ))^2)) →
    Summable f ∧ (∑' k, f k) ≤ Real.exp x * (∑' k : ℕ, 1 / (1 + (k:ℝ))^2)

def PsGConstantsStatement : Prop :=
  ∀ U P J : ℝ, ∃ M : ℝ, 0 < M ∧ ∀ m : ℕ, 4 ≤ m →
    Real.exp (U * (m:ℝ)^19) ≤ Real.exp (M * (m:ℝ)^19) ∧
    Real.exp (P * (m:ℝ)^19 + J * (m:ℝ)^19) * (∑' k : ℕ, 1 / (1 + (k:ℝ))^2) ≤
      Real.exp (M * (m:ℝ)^19)

def PsGBudgetStatement : Prop :=
  ∀ (A : ℕ) (M : ℝ), 1 ≤ A → 0 < M → ∃ D : ℝ, 0 < D ∧
    ∀ (d : Dim) (m b n : ℕ), regime d A m b n →
      Real.exp (M * (m:ℝ)^19) ≤ budget d D m

def PsGWeightStatement : Prop :=
  ∀ (C : ℝ) (d : Dim) (A m b n k : ℕ), 1 ≤ C → regime d A m b n →
    let w := Real.rpow (pinWeight C b A m n k) ((1:ℝ) / (m:ℝ)^2)
    0 ≤ w ∧ w ≤ Real.exp
      ((10000 * C * (A:ℝ)^2 + 102^2 * C * (A:ℝ)^3) * (m:ℝ)^19) /
        (1 + (k:ℝ))^(100*A*m^4)

def PsGSumStatement : Prop :=
  ∀ (C : ℝ) (d : Dim) (A m b n : ℕ), 1 ≤ C → regime d A m b n →
    let term := fun k : ℕ => bin n k * ((k:ℝ) + A * m^8)^(A*m^3) *
      Real.rpow (pinWeight C b A m n k) ((1:ℝ) / (m:ℝ)^2)
    Summable term ∧ (∑' k, term k) ≤ Real.exp ((A:ℝ)^2 * (m:ℝ)^19 +
      (10000 * C * (A:ℝ)^2 + 102^2 * C * (A:ℝ)^3) * (m:ℝ)^19) *
        (∑' k : ℕ, 1 / (1 + (k:ℝ))^2)

def PsGUniformStatement : Prop :=
  ∀ (C : ℝ) (A : ℕ), 1 ≤ C → 1 ≤ A → ∃ D : ℝ, 0 < D ∧
    ∀ (d : Dim) (m b n : ℕ), regime d A m b n →
      pinCost C b n n ≤ budget d D m ∧
      let term := fun k : ℕ => bin n k * ((k:ℝ) + A * m^8)^(A*m^3) *
        Real.rpow (pinWeight C b A m n k) ((1:ℝ) / (m:ℝ)^2)
      Summable term ∧ (∑' k, term k) ≤ budget d D m

def PsGIndicatorStatement : Prop :=
  PsOriginStatement → ∀ (p : Parameters) (C : ℝ), psDrop p → psDecay p C →
    ∀ (d : Dim) (L : Side) (i : System) (B : Finset (Torus d L)) (A m n : ℕ),
      regime d A m B.card n →
      ∀ U : Test d L, First n U → ∀ k, expect p i ∅ (fun σ => hits n k B σ * |U σ|) ≤
        pinWeight C B.card A m n k * expect p i ∅ (fun σ => |U σ|)

def PsGrowthStatement : Prop :=
  PsOriginStatement → ∀ (p : Parameters) (C : ℝ), 1 ≤ C →
    psUpper p C → psDrop p → psDecay p C → psGrowing p C

end Parisi
