module
public import Parisi.AuxPath.Statements.Levels

@[expose] public section
noncomputable section
open MeasureTheory
namespace Parisi
open Spatial
namespace AuxPath
variable {d : Dim} {L : Side} {j : ℕ}

def initial (H : Cube d L → ℝ) (F : Pay d L (depth d)) : ℝ := walk H 1 (depth d) 0 F

def prefixOnly (A : Hist d L j → ℝ) (k : ℕ) : Prop :=
  Measurable A ∧ (∃ C, ∀ w, |A w| ≤ C) ∧
  ∀ w w', (∀ i : Fin j, i.val < k → w i = w' i) → A w = A w'

def prefixSquare (H B : Cube d L → ℝ) (k : ℕ) : ℝ :=
  initial H (fun w _ => prefixMean H B k w ^ 2)

def responseAt (H B : Cube d L → ℝ) (k : ℕ) : ℝ :=
  initial H (fun w _ => prefixCurv H B k w)

def insertion (H B : Cube d L → ℝ) (k : ℕ) : ℝ :=
  initial H (fun w σ => prefixMean H B k w * B σ)

def jumpSq (H B : Cube d L → ℝ) (k : ℕ) : ℝ :=
  initial H (fun w _ => (prefixMean H B (k+1) w - prefixMean H B k w)^2)

def pairIdentity (H B : Cube d L → ℝ) : Prop :=
  1 - dTwo H B (depth d) 0 = (∑ k ∈ Finset.range (levels d), insertion H B k) / levels d

def rootLinear (H : Cube d L → ℝ) : Prop :=
  (∀ t : ℝ, initial H (fun _ _ => t) = t) ∧
  (∀ (F G : Pay d L (depth d)) (a b c : ℝ), allowed F b → allowed G c →
    initial H (fun w σ => F w σ + a * G w σ) = initial H F + a * initial H G) ∧
  (∀ (F : Pay d L (depth d)) (b : ℝ), allowed F b → (∀ w σ, 0 ≤ F w σ) →
    0 ≤ initial H F ∧ initial H F ≤ b)

def prefixRegular (H B : Cube d L → ℝ) : Prop :=
  ∀ k ≤ depth d, prefixOnly (prefixMean H B k) k ∧ (∀ w, |prefixMean H B k w| ≤ 1) ∧
    Measurable (prefixCurv H B k) ∧
    ∀ w, |prefixCurv H B k w| ≤ 2 * (depth d + 1 : ℝ)

def projections (H B : Cube d L → ℝ) : Prop :=
  (∀ k ≤ depth d, insertion H B k = prefixSquare H B k) ∧
  (∀ k < depth d,
    initial H (fun w _ => prefixMean H B k w * prefixMean H B (k+1) w) = prefixSquare H B k)

end AuxPath
open AuxPath

def auxPathWalkScaleStatement : Prop :=
  auxPathFlatStatement → ∀ (d : Dim) (L : Side), analytic d L →
    ∀ (H : Cube d L → ℝ) (j : ℕ), j ≤ depth d → ∀ (x : Vec d L) (a : ℝ),
      walk H 1 j x (fun _ _ => a) = a ∧
      ∀ B : Cube d L → ℝ, walk H 1 j x (fun _ σ => a * B σ) =
        a * walk H 1 j x (fun _ => B)

def auxPathLinearStatement : Prop :=
  auxPathFlatStatement → auxPathWeightIntStatement → auxPathWeightMeasStatement →
  ∀ (d : Dim) (L : Side), analytic d L → ∀ H : Cube d L → ℝ, rootLinear H

def auxPathNextStatement : Prop :=
  auxPathPositionStatement → auxPathWalkScaleStatement → auxPathFlatStatement →
  ∀ (d : Dim) (L : Side), analytic d L → ∀ (H : Cube d L → ℝ) (j : ℕ), j ≤ depth d →
    ∀ (x : Vec d L) (k : ℕ), k < j →
    ∀ (g : Vec d L → ℝ), Measurable g → (∃ C, ∀ y, |g y| ≤ C) →
    walk H 1 j x (fun w _ => g (posAt 1 x w (k+1))) =
      walk H 1 j x (fun w _ => step H 1 (j-(k+1)) (posAt 1 x w k)
        (fun y => g (advance 1 (posAt 1 x w k) y)))

def auxPathPrefixStatement : Prop :=
  auxPathPositionStatement → auxPathWalkScaleStatement → auxPathFlatStatement →
  ∀ (d : Dim) (L : Side), analytic d L → scalarFacts d L →
    ∀ (H B : Cube d L → ℝ) (j : ℕ), j ≤ depth d → ∀ (x : Vec d L) (k : ℕ), k ≤ j →
    ∀ A : Hist d L j → ℝ, prefixOnly A k →
      walk H 1 j x (fun w σ => A w * B σ) =
        walk H 1 j x (fun w _ => A w * dOne H B (j-k) (posAt 1 x w k))

def auxPathPrefixRegularStatement : Prop :=
  ∀ (d : Dim) (L : Side), controls d L → ∀ (H B : Cube d L → ℝ),
    (∀ σ, |B σ| ≤ 1) → prefixRegular H B

def auxPathProjectMeanStatement : Prop :=
  auxPathPositionStatement → auxPathWalkScaleStatement → auxPathFlatStatement →
  auxPathPrefixStatement →
  ∀ (d : Dim) (L : Side), analytic d L → scalarFacts d L →
    ∀ (H B : Cube d L → ℝ), prefixRegular H B → projections H B

def auxPathEnergyStepStatement : Prop :=
  ∀ (d : Dim) (L : Side) (H B : Cube d L → ℝ),
    rootLinear H → prefixRegular H B → projections H B →
    ∀ k < depth d, jumpSq H B k = prefixSquare H B (k+1) - prefixSquare H B k

def auxPathEnergySumStatement : Prop :=
  ∀ (d : Dim) (L : Side) (H B : Cube d L → ℝ),
    rootLinear H → prefixRegular H B →
    (∀ k < depth d, jumpSq H B k = prefixSquare H B (k+1) - prefixSquare H B k) →
    (∑ k ∈ Finset.range (depth d), jumpSq H B k) ≤ 1

def auxPathExpectedRateStatement : Prop :=
  auxPathPositionStatement → auxPathWalkScaleStatement → auxPathFlatStatement →
  auxPathNextStatement →
  ∀ (d : Dim) (L : Side), analytic d L → scalarFacts d L →
    ∀ (H B : Cube d L → ℝ), (∀ σ, |B σ| ≤ 1) → ∀ k < depth d,
      let a := ((k : ℝ) + 1) / levels d
      initial H (fun w _ => prefixCurv H B k w + a * prefixMean H B k w ^ 2) =
      initial H (fun w _ => prefixCurv H B (k+1) w + a * prefixMean H B (k+1) w ^ 2)

def auxPathRateRecStatement : Prop :=
  ∀ (d : Dim) (L : Side) (H B : Cube d L → ℝ),
    rootLinear H → prefixRegular H B → ∀ k < depth d,
    let a := ((k : ℝ) + 1) / levels d
    initial H (fun w _ => prefixCurv H B k w + a * prefixMean H B k w ^ 2) =
      initial H (fun w _ => prefixCurv H B (k+1) w + a * prefixMean H B (k+1) w ^ 2) →
    responseAt H B k = responseAt H B (k+1) + a * (prefixSquare H B (k+1) - prefixSquare H B k)

def auxPathEndpointsStatement : Prop :=
  ∀ (d : Dim) (L : Side), scalarFacts d L → ∀ (H B : Cube d L → ℝ),
    (∀ σ, B σ ^ 2 = 1) → rootLinear H → prefixRegular H B →
    responseAt H B 0 = dTwo H B (depth d) 0 ∧
    responseAt H B (depth d) = 1 - prefixSquare H B (depth d)

def auxPathTelescopeStatement : Prop :=
  ∀ (n : ℕ) (a J : ℕ → ℝ), J n = 1 - a n →
    (∀ k < n, J k = J (k+1) + ((k : ℝ) + 1) / (n+1 : ℝ) * (a (k+1) - a k)) →
    1 - J 0 = (∑ k ∈ Finset.range (n+1), a k) / (n+1 : ℝ)

def auxPathTowerStatement : Prop :=
  ∀ (d : Dim) (L : Side), analytic d L → scalarFacts d L →
    ∀ (H B : Cube d L → ℝ), (∀ σ, |B σ| ≤ 1) →
    (∑ k ∈ Finset.range (depth d), jumpSq H B k) ≤ 1 ∧
    ((∀ σ, B σ ^ 2 = 1) → pairIdentity H B)

end Parisi
