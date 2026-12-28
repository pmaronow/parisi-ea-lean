module
public import Parisi.ComparisonRecursion.Statements.Path

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
namespace Parisi
open Spatial Contracts

variable {d : Dim} {L : Side}

def CRPinSupportStatement : Prop :=
  ∀ (d : Dim) (L : Side) (B : Finset (Torus d L)) (G : Law (Spin (Torus d L))),
    0 < G.toMeasure.real (pinEvent B) →
    ∀ᵐ σ ∂(replicas (pinned G B)).toMeasure, ∀ j, σ j ∈ pinEvent B

def CRFreezeStatement : Prop :=
  CRPinSupportStatement →
  ∀ (p : Parameters) (d : Dim) (L : Side) (B : Finset (Torus d L)), auxFacts p d L →
    ∀ (n v R : ℕ) (F : Test d L), AdmissibleTest n v R F →
    ∃ (Z : Finset (Torus d L)) (G : Test d L), UnitTest G ∧ AtSites n Z G ∧
      Z.card ≤ v ∧ (∀ x ∈ Z, radius x ≤ R) ∧ Disjoint Z B ∧ crDiff p B F = crDiff p B G

def CRMatchStatement : Prop :=
  ∀ (d : Dim) (L : Side) (Z W : Finset (Torus d L)),
    Z.card ≤ W.card → ¬ Z ⊆ W →
    ∃ (b w' : Torus d L), b ∈ Z ∧ b ∉ W ∧ w' ∈ W ∧ w' ∉ Z ∧
      (insert w' (Z.erase b)).card = Z.card ∧
      ((insert w' (Z.erase b)) \ W).card + 1 = (Z \ W).card

def CRMoveBuildStatement : Prop :=
  GeometryStatement →
  ∀ (d : Dim) (L : Side) (B W Z : Finset (Torus d L)) (m₀ n₀ R : ℕ)
    (b w' : Torus d L), starFootprint m₀ n₀ B W → Disjoint Z B →
    (∀ x ∈ Z, radius x ≤ R) → b ∈ Z → w' ∈ W → w' ∉ Z →
    CRMove B R b (w'-b) ∧ Disjoint (insert w' (Z.erase b)) B ∧
      ∀ x ∈ insert w' (Z.erase b), radius x ≤ R

def CRSwapSitesStatement : Prop :=
  ∀ (d : Dim) (L : Side) (Z : Finset (Torus d L)) (n : ℕ)
    (b w' : Torus d L) (F : Test d L), w' ∉ Z → UnitTest F → AtSites n Z F →
    UnitTest (swapTest b w' F) ∧ AtSites n (insert w' (Z.erase b)) (swapTest b w' F)

def crIncrements (p : Parameters) (B : Finset (Torus d L)) (n v R : ℕ) (Y : ℝ) : Prop :=
  ∀ (b s : Torus d L) (F : Test d L), CRMove B R b s → AdmissibleTest n v R F →
    |crDiff p B (swapTest b (b+s) F) - crDiff p B F| ≤ Y

def CRTelescopeStatement : Prop :=
  CRMatchStatement → CRMoveBuildStatement → CRSwapSitesStatement → GeometryStatement →
  ∀ (p : Parameters) (d : Dim) (L : Side) (B W : Finset (Torus d L))
    (m₀ n₀ n v R : ℕ) (Y : ℝ), n ≤ m₀ → v ≤ n₀ → starFootprint m₀ n₀ B W →
    referenceBound p m₀ B W (smallError d) → crIncrements p B n v R Y →
    ∀ (Z : Finset (Torus d L)) (F : Test d L), UnitTest F → AtSites n Z F →
    Z.card ≤ v → (∀ x ∈ Z, radius x ≤ R) → Disjoint Z B →
      |crDiff p B F| ≤ smallError d + ((Z \ W).card : ℝ) * Y

def CRTotalStatement : Prop :=
  ∀ (p : Parameters) (d : Dim) (L : Side) (B : Finset (Torus d L))
    (c A : ℕ) (K : ℝ) (m n v R : ℕ), CRCase p B c A K m n v R →
    ∀ (Z W : Finset (Torus d L)), Z.card ≤ v →
    let U := budget d K m
    let Q := crCharge p B (c+1) K 1 m n v R
    smallError d + ((Z \ W).card : ℝ) * (U^8 * Q) ≤ U^10 * Q

def CRGeneralStatement : Prop :=
  ∀ (p : Parameters) (d : Dim) (L : Side) (B : Finset (Torus d L))
    (c A : ℕ) (K : ℝ) (m n v R : ℕ), CRCase p B c A K m n v R →
    ∀ (m₀ n₀ : ℕ) (W : Finset (Torus d L)), n ≤ m₀ → v ≤ n₀ →
    starFootprint m₀ n₀ B W → referenceBound p m₀ B W (smallError d) →
    discrepancy p B n v R ≤
      budget d K m ^ 10 * crCharge p B (c+1) K 1 m n v R

def CRRecursionStatement : Prop :=
  ∀ (p : Parameters) (d : Dim) (L : Side) (c A : ℕ) (K : ℝ), CRData p d L c A K →
    recursionFacts p (c+1) (11*K) A d L

end Parisi
