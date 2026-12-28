module
public import Parisi.Spatial.Comparison

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
namespace Parisi.Contracts
open Spatial

def TorusSpectrumStatement : Prop :=
  ∀ᶠ d : Dim in atTop, ∀ L : Side, SpectrumFacts d L

def AuxKernelStatement : Prop :=
  ∀ (p : Parameters) (d : Dim) (L : Side), auxFacts p d L

def SpectralMomentsStatement : Prop :=
  ∀ p : Parameters, ∀ᶠ d : Dim in atTop, ∀ (L : Side) (i : System), spectralFacts p d L i

def AuxPathStatement : Prop :=
  ∀ p : Parameters, ∀ᶠ d : Dim in atTop, ∀ L : Side, pathFacts p d L

def AuxLevelStatement : Prop :=
  ∀ p : Parameters, ∀ᶠ d : Dim in atTop, ∀ L : Side,
    isolatedLevel p d L ∧
    expect p .auxiliary ∅ (fun (σ : Config d L) => sizeSq (act (centered d L) (u σ 0 1))) /
        Fintype.card (Torus d L) ≤ Real.exp (-(Real.log d.val)^5 / 2) ∧
    g p d L .auxiliary ≤ 4 * Real.exp (-(Real.log d.val)^5 / 2)

def SingleTransferStatement : Prop :=
  ∀ p : Parameters, ∃ C : ℝ, 0 < C ∧ ∀ᶠ d : Dim in atTop, ∀ L : Side, singleTransfer p C d L

def PinRemovalStatement : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (p : Parameters) (d : Dim) (L : Side), removalBound p C d L

def PinLikelihoodStatement : Prop :=
  ∀ (p : Parameters) (d : Dim) (L : Side) (B : Finset (Torus d L)), likelihoodFacts p B

def PinCoefficientsStatement : Prop :=
  ∀ p : Parameters, ∃ C : ℝ, 0 < C ∧ ∀ᶠ d : Dim in atTop,
    ∀ (L : Side) (B : Finset (Torus d L)), (B.card:ℝ) ≤ Real.sqrt (Real.log d.val) →
      coefficientTransfer p C B

def PinProductsStatement : Prop :=
  ∀ p : Parameters, ∃ C : ℝ, 0 < C ∧ ∀ᶠ d : Dim in atTop,
    ∀ (L : Side) (B : Finset (Torus d L)), (B.card:ℝ) ≤ Real.sqrt (Real.log d.val) →
      productTransfer p C B

def StarGeometryStatement : Prop :=
  ∀ p : Parameters, ∃ C : ℝ, 0 < C ∧ ∀ᶠ d : Dim in atTop, ∀ L : Side,
    (∀ (j : ℕ) (B : Finset (Torus d L)), 1 ≤ j → 0 ∈ B → unit d L ∈ B →
      (B.card:ℝ) ≤ Real.sqrt (Real.log d.val) →
      evenDiff p B j ≤ Real.exp (C * ((B.card:ℝ)^3 + ((B.card:ℝ)^2 + j) * Real.log d.val)
        - (Real.log d.val)^2) ∧
      ((B.card:ℝ) ≤ Real.rpow (Real.log d.val) (9/20:ℝ) → (j:ℝ) ≤ Real.sqrt (Real.log d.val) →
        evenDiff p B j ≤ smallError d)) ∧
    ∀ m n : ℕ, 1 ≤ m → 1 ≤ n → n+m < d.val →
      ∃ B W : Finset (Torus d L), starFootprint m n B W ∧
      let b := (starBudget m n:ℝ)
      (b ≤ Real.sqrt (Real.log d.val) →
        referenceBound p m B W (Real.exp (C * (b^3 + b^2 * Real.log d.val)
          - (Real.log d.val)^2))) ∧
      (b ≤ Real.rpow (Real.log d.val) (9/20:ℝ) → referenceBound p m B W (smallError d))

def ExchangeScoreStatement : Prop :=
  (∀ t : ℝ, 0 < t → ∃ C : ℝ, 0 < C ∧ ∀ p : Parameters, p.t = t →
    ∀ (d : Dim) (L : Side), scoreFacts p C d L) ∧
  ∀ (p : Parameters) (d : Dim) (L : Side) (n : ℕ) (F : Test d L), First n F →
    expect p .original ∅ F = average (finite p d L) F

def PinSeriesStatement : Prop :=
  ∀ p : Parameters, ∃ C : ℝ, 0 < C ∧
    (∀ (d : Dim) (L : Side) (i : System) (B : Finset (Torus d L)), pinLaw p C i B) ∧
    ∀ A : ℕ, 1 ≤ A → ∃ D : ℝ, 0 < D ∧
      ∀ (d : Dim) (L : Side) (i : System) (B : Finset (Torus d L)) (m n : ℕ),
        regime d A m B.card n → pinSumFacts p C D i B A m n

def LocalChainStatement : Prop :=
  (∀ (d : Dim) (L : Side), decomposeOdd d L) ∧
  (∀ᶠ d : Dim in atTop, ∀ L : Side, chainFacts d L) ∧
  ∀ p : Parameters, ∀ᶠ d : Dim in atTop, ∀ (L : Side) (i : System), highFacts p i d L

def ColumnSwapStatement : Prop :=
  (∀ᶠ d : Dim in atTop, ∀ L : Side, columnFacts d L) ∧
  ∀ p : Parameters, (∀ᶠ d : Dim in atTop, ∀ L : Side, shortFacts p d L) ∧
    ∀ A : ℕ, 1 ≤ A → ∃ D : ℝ, 0 < D ∧ ∀ᶠ d : Dim in atTop, ∀ L : Side, shortPinFacts p D A d L

def SwapRemainderStatement : Prop :=
  ∀ p : Parameters, ∃ C : ℝ, 0 < C ∧
    (∀ᶠ d : Dim in atTop, ∀ (L : Side) (i : System), tailFacts p C d L i ∧ oddTail p C d L i) ∧
    ∀ A : ℕ, 1 ≤ A → ∃ D : ℝ, 0 < D ∧ ∀ᶠ d : Dim in atTop,
      ∀ (L : Side) (i : System), pinnedTail p D A d L i

def TaylorExpansionStatement : Prop :=
  ∀ p : Parameters, ∃ C : ℝ, 0 < C ∧
    (∀ᶠ d : Dim in atTop, ∀ L : Side, taylorFacts p C d L) ∧
    ∀ A : ℕ, 1 ≤ A → ∃ D : ℝ, 0 < D ∧ ∀ᶠ d : Dim in atTop,
      ∀ L : Side, taylorPinFacts p C D A d L

def OddExpansionStatement : Prop :=
  ∀ p : Parameters, ∃ C : ℝ, 0 < C ∧
    (∀ᶠ d : Dim in atTop, ∀ L : Side, oneStep p C d L) ∧
    ∀ A : ℕ, 1 ≤ A → ∃ D : ℝ, 0 < D ∧ ∀ᶠ d : Dim in atTop,
      ∀ L : Side, oneStepPin p C D A d L

def OddIterationStatement : Prop :=
  ∀ p : Parameters, ∃ (C : ℝ) (c : ℕ), 0 < C ∧ 1 ≤ c ∧
    (∀ᶠ d : Dim in atTop, ∀ L : Side, iterTest p C d L) ∧
    ∀ A : ℕ, 1 ≤ A → ∃ D : ℝ, 0 < D ∧ ∀ᶠ d : Dim in atTop,
      ∀ L : Side, iterPin p c D A d L

def MomentBoundStatement : Prop :=
  ∀ p : Parameters, ∃ C : ℝ, 0 < C ∧ ∀ᶠ d : Dim in atTop, ∀ L : Side, moments p C d L

def PinnedPairingStatement : Prop :=
  ∀ (p : Parameters) (A : ℕ), 1 ≤ A → ∃ D : ℝ, 0 < D ∧ ∀ᶠ d : Dim in atTop,
    ∀ L : Side, pairingBound p D A d L

def ComparisonRecursionStatement : Prop :=
  ∀ p : Parameters,
    (∀ (d : Dim) (L : Side) (B : Finset (Torus d L)), discrepancyFacts p B) ∧
    ∃ c : ℕ, 1 ≤ c ∧ ∀ A : ℕ, 1 ≤ A → ∃ D : ℝ, 0 < D ∧ ∀ᶠ d : Dim in atTop,
      ∀ L : Side, recursionFacts p c D A d L

def ScheduleBoundsStatement : Prop :=
  ∀ a : ℝ, 0 < a →
    (∀ c : ℕ, 1 ≤ c → ∃ A : ℕ, 1 ≤ A ∧ ∀ᶠ d : Dim in atTop, scheduleOK a c A d) ∧
    (∀ D : ℝ, 0 < D → ∀ᶠ d : Dim in atTop, scalarBounds a D d)

def GrowingComparisonStatement : Prop :=
  ∀ (p : Parameters) (a : ℝ), 0 < a → ∀ᶠ d : Dim in atTop, ∀ L : Side,
    g p d L .original = 2 * ∑ k ∈ highModes d L, (1 - lam k) * density p .original k ∧
    g p d L .original ≤ (scale d a)⁻¹

def CoherenceStatement : Prop :=
  ∀ (p : Parameters) (a : ℝ), 0 < a → ∀ᶠ d : Dim in atTop, ∀ L : Side, coherence p a d L

end Parisi.Contracts
