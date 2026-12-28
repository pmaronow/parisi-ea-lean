module
public import Parisi.ComparisonRecursion.Statements.Orders

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
namespace Parisi
open Spatial Contracts

variable {d : Dim} {L : Side}

def crPower (b s : Torus d L) (m : ℕ) (z : ℕ × ℕ) : Test d L :=
  fun σ => |row s z.2 z.1 σ b| ^ (2*m)

def CRMarginalStatement : Prop :=
  ∀ (d : Dim) (L : Side) (b s : Torus d L) (m : ℕ) (z : ℕ × ℕ), z.2 < z.1 →
    ∀ G : Law (Spin (Torus d L)),
      (∫ σ, crPower b s m z σ ∂(replicas G).toMeasure) =
        ∫ σ, crPower b s m (1,0) σ ∂(replicas G).toMeasure

def CRTranslatePowerStatement : Prop :=
  GeometryStatement → ∀ (p : Parameters) (d : Dim) (L : Side), auxFacts p d L →
    ∀ (b s : Torus d L) (m : ℕ) (i : System),
      First 2 (crPower b s m (1,0)) ∧
      expect p i ∅ (crPower b s m (1,0)) = rowMoment p i m s

def CRPinTwoStatement : Prop :=
  CRTranslatePowerStatement → CRMomentStatement →
  ∀ (p : Parameters) (d : Dim) (L : Side) (B : Finset (Torus d L))
    (c A : ℕ) (K : ℝ) (m n v R : ℕ), CRCase p B c A K m n v R →
    ∀ (b s : Torus d L), CRMove B R b s → ∀ i,
      expect p i B (crPower b s m (1,0)) ≤
        budget d K m ^ 3 * Real.rpow d.val (-(m:ℝ))

def CRPathPairStatement : Prop :=
  ∀ (p : Parameters) (d : Dim) (L : Side) (B : Finset (Torus d L))
    (c A : ℕ) (K : ℝ) (m n v R : ℕ), CRCase p B c A K m n v R →
    ∀ (b s : Torus d L), CRMove B R b s → ∀ (i : System) (θ : ℝ), θ ∈ Icc 0 1 →
    ∀ z ∈ crPairs (n+4*m),
      First (n+4*m) (crPower b s m z) ∧
      along p i B b s (crPower b s m z) θ ≤
        budget d K m ^ 4 * Real.rpow d.val (-(m:ℝ))

def CRPathPairBuildStatement : Prop :=
  CRMarginalStatement → CRTranslatePowerStatement → CRMomentStatement →
  CRPinTwoStatement → CRPathPairStatement

def CRMaxScoreStatement : Prop :=
  CRWordsStatement → ∀ (p : Parameters) (d : Dim) (L : Side)
    (b s : Torus d L) (n m k : ℕ) (σ : Config d L) (Z : ℝ),
    k+2 ≤ n+4*m → 0 ≤ Z →
    (∀ z ∈ crPairs (n+4*m), |row s z.2 z.1 σ b| ≤ Z) →
      |p.t * score k b s σ| ≤ crM p n m * Z

def CRMaxJetStatement : Prop :=
  CRWordsStatement → CRMaxScoreStatement →
  ∀ (p : Parameters) (d : Dim) (L : Side) (b s : Torus d L) (F : Test d L)
    (n m : ℕ), UnitTest F → ∀ (σ : Config d L) (Z : ℝ), 0 ≤ Z →
    (∀ z ∈ crPairs (n+4*m), |row s z.2 z.1 σ b| ≤ Z) →
    ∀ j ≤ 2*m, |crJet p n b s F j σ| ≤ crM p n m ^ j * Z ^ j

def CRDominateStatement : Prop :=
  CRWordsStatement → CRMaxScoreStatement → CRMaxJetStatement →
  ∀ (p : Parameters) (d : Dim) (L : Side) (b s : Torus d L) (F : Test d L)
    (n m : ℕ) (U : ℝ), 4 ≤ m → UnitTest F → crM p n m ^ (2*m) ≤ U →
    ∀ σ, |crJet p n b s F (2*m) σ| ≤ U * ∑ z ∈ crPairs (n+4*m), crPower b s m z σ

def CRPairCountStatement : Prop :=
  ∀ (p : Parameters) (d : Dim) (K : ℝ) (m n v R : ℕ), CRNumbers p d K m n v R →
    ((crPairs (n+4*m)).card : ℝ) ≤ budget d K m

def CRTopSumStatement : Prop :=
  ∀ (d : Dim) (L : Side) (E : Test d L → ℝ), CRLaw E →
    ∀ (b s : Torus d L) (m k : ℕ) (F : Test d L) (U Y : ℝ),
    First k F → 0 ≤ U → 0 ≤ Y → ((crPairs k).card : ℝ) ≤ U →
    (∀ z ∈ crPairs k, First k (crPower b s m z) ∧ E (crPower b s m z) ≤ U^4 * Y) →
    (∀ σ, |F σ| ≤ U * ∑ z ∈ crPairs k, crPower b s m z σ) →
    |E F| ≤ U^6 * Y

def CRTopStatement : Prop :=
  ∀ (p : Parameters) (d : Dim) (L : Side) (B : Finset (Torus d L))
    (c A : ℕ) (K : ℝ) (m n v R : ℕ), CRCase p B c A K m n v R →
    ∀ (b s : Torus d L) (F : Test d L), CRMove B R b s → AdmissibleTest n v R F →
    ∀ (i : System) (θ : ℝ), θ ∈ Icc 0 1 →
    |along p i B b s (crJet p n b s F (2*m)) θ| ≤
      budget d K m ^ 6 * Real.rpow d.val (-(m:ℝ))

def crPath (p : Parameters) (B : Finset (Torus d L)) (b s : Torus d L)
    (n : ℕ) (F : Test d L) (j : ℕ) (θ : ℝ) : ℝ :=
  along p .original B b s (crJet p n b s F j) θ -
    along p .auxiliary B b s (crJet p n b s F j) θ

def CRDerivativeStatement : Prop :=
  CRWordsStatement →
  ∀ (p : Parameters) (d : Dim) (L : Side) (B : Finset (Torus d L))
    (c A : ℕ) (K : ℝ) (m n v R : ℕ), CRCase p B c A K m n v R →
    ∀ (b s : Torus d L) (F : Test d L), CRMove B R b s → AdmissibleTest n v R F →
    crPath p B b s n F 0 1 = crDiff p B (swapTest b (b+s) F) ∧
    ∀ j < 2*m, crPath p B b s n F j 0 = crDiff p B (crJet p n b s F j) ∧
      ∀ θ ∈ Icc (0:ℝ) 1, HasDerivWithinAt (crPath p B b s n F j)
        (crPath p B b s n F (j+1) θ) (Icc 0 1) θ

def CRMeanStatement : Prop :=
  ∀ (f : ℕ → ℝ → ℝ) (q : ℕ) (X Y : ℝ), 1 ≤ q → 0 ≤ X → 0 ≤ Y →
    (∀ j < q, ∀ θ ∈ Icc (0:ℝ) 1,
      HasDerivWithinAt (f j) (f (j+1) θ) (Icc 0 1) θ) →
    (∀ j, 1 ≤ j → j < q → |f j 0| ≤ X) →
    (∀ θ ∈ Icc (0:ℝ) 1, |f q θ| ≤ Y) →
    |f 0 1 - f 0 0| ≤ Y + q*X

def CRPathCostStatement : Prop :=
  ∀ (p : Parameters) (d : Dim) (L : Side) (B : Finset (Torus d L))
    (c A : ℕ) (K : ℝ) (m n v R : ℕ), CRCase p B c A K m n v R →
    let U := budget d K m
    let Q := crCharge p B (c+1) K 1 m n v R
    let Y := U^6 * Real.rpow d.val (-(m:ℝ))
    0 ≤ U^5 * Q ∧ 0 ≤ 2*Y ∧ 2*Y + ((2*m : ℕ):ℝ) * (U^5 * Q) ≤ U^8 * Q

def CRSwapStatement : Prop :=
  ∀ (p : Parameters) (d : Dim) (L : Side) (B : Finset (Torus d L))
    (c A : ℕ) (K : ℝ) (m n v R : ℕ), CRCase p B c A K m n v R →
    ∀ (b s : Torus d L) (F : Test d L), CRMove B R b s → AdmissibleTest n v R F →
    |crDiff p B (swapTest b (b+s) F) - crDiff p B F| ≤
      budget d K m ^ 8 * crCharge p B (c+1) K 1 m n v R

end Parisi
