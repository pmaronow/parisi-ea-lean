module
public import Parisi.MomentBound.Statements.Tests
public import Parisi.Spatial.Iteration

@[expose] public section
noncomputable section
namespace Parisi
open Spatial Contracts

variable {d : Dim} {L : Side}

def mbInput (d : Dim) (L : Side) : Form d L :=
  ⟨1, [⟨1/2, {0}, fun σ => u σ 0 1 0⟩,
       ⟨-(1/2), {unit d L}, fun σ => u σ 0 1 (unit d L)⟩]⟩

def mbNode (d : Dim) (L : Side) : Node d L :=
  ⟨[.conv (unit d L)], mbInput d L⟩

def mbLow (d : Dim) (L : Side) : Spatial.Field d L :=
  applyChain (mbNode d L).chain (mbInput d L).value

def mbPairing (p : Parameters) (i : System) (F Z : Spatial.Field d L) : ℝ :=
  mean fun x => expect p i ∅ (fun σ => F σ x * Z σ x)

def mbFloor (d : Dim) (m : ℕ) : ℝ := Real.rpow d.val (-(m:ℝ))

def mbA (K : ℝ) (m : ℕ) : ℝ := Real.exp (K * (m:ℝ)^4)

def mbCost (J : ℝ) (m : ℕ) : ℝ := Real.exp (J * (m:ℝ)^5)

def mbTerms (d : Dim) (m : ℕ) (M : ℝ) : ℝ :=
  (1 / (d.val:ℝ)) * mbLoss d m M +
    eta d * (2 * mbFloor d m + Real.sqrt M) * Real.sqrt M

def mbSelf (K : ℝ) (d : Dim) (m : ℕ) (M : ℝ) : Prop :=
  M ≤ mbA K m * mbTerms d m M + 2^m * Real.sqrt M * mbFloor d m

def MbSmallStatement : Prop :=
  ∀ d L, mbUnit d L → (mbInput d L).Small 2 1

def MbPhiStatement : Prop :=
  ∀ d L, (∀ σ x, (mbInput d L).value σ x = phiDiff (unit d L) 0 1 σ x / 2) ∧
    IsOdd (unit d L) (mbInput d L).value

def MbApplyStatement : Prop :=
  ∀ d L, (∀ σ x, (mbInput d L).value σ x = phiDiff (unit d L) 0 1 σ x / 2) →
    chainFacts d L →
    ∀ σ x, mbX d L σ x = 2 * mbLow d L σ x + gradHi d L σ x

def MbSplitStatement : Prop :=
  ∀ (p : Parameters) (d : Dim) (L : Side) (i : System) (m : ℕ),
    mbLaw p i (∅ : Finset (Torus d L)) → 4 ≤ m → mbAt p d L i m →
    FieldFirst 2 (mbX d L) → FieldFirst 2 (gradHi d L) →
    (∀ σ x, mbX d L σ x = 2 * mbLow d L σ x + gradHi d L σ x) →
    mbM p d L i m = 2 * (mbNode d L).eval p i (mbPower d L m) +
      mbPairing p i (mbPower d L m) (gradHi d L)

def MbFiniteCSStatement : Prop :=
  ∀ (d : Dim) (L : Side) (w : MbPair d L → ℝ), (∀ q, 0 ≤ w q) →
    ∀ f z : Torus d L → MbPair d L → ℝ,
    |mean (fun x => ∑ q, w q * (f x q * z x q))| ≤
      Real.sqrt (mean fun x => ∑ q, w q * (f x q)^2) *
      Real.sqrt (mean fun x => ∑ q, w q * (z x q)^2)

def MbCSStatement : Prop :=
  ∀ (p : Parameters) (d : Dim) (L : Side) (i : System) (F Z : Spatial.Field d L),
    mbLaw p i (∅ : Finset (Torus d L)) → FieldFirst 2 F → FieldFirst 2 Z →
    |mbPairing p i F Z| ≤ rms p i F * rms p i Z

def MbHighStatement : Prop :=
  ∀ (p : Parameters) (d : Dim) (L : Side) (i : System),
    mbUnit d L → highFacts p i d L → rms p i (gradHi d L) ≤ Real.sqrt (g p d L i)

def MbIterStatement : Prop :=
  ∀ (p : Parameters) (C : ℝ) (d : Dim) (L : Side) (m : ℕ),
    mbUnit d L → iterTest p C d L → momentRange d m → FieldFirst 2 (mbPower d L m) →
    |(mbNode d L).eval p .auxiliary (mbPower d L m)| ≤
      Real.rpow (Xi m 2 1 1) C * weightedError p .auxiliary (mbPower d L m) 1 m

def MbXiStatement : Prop :=
  ∀ (C : ℝ) (m : ℕ), 0 < C → 4 ≤ m →
    2 * Real.rpow (Xi m 2 1 1) C * 128^m ≤ mbA (6*C+130) m

def MbWeightedStatement : Prop :=
  ∀ (p : Parameters) (d : Dim) (L : Side) (m : ℕ),
    mbOsc p d L .auxiliary m → mbRms p d L .auxiliary m →
    Real.sqrt (g p d L .auxiliary) ≤ mbFloor d m →
    weightedError p .auxiliary (mbPower d L m) 1 m ≤
      128^m * mbTerms d m (mbM p d L .auxiliary m)

def MbCollectStatement : Prop :=
  ∀ (C : ℝ) (d : Dim) (m : ℕ) (M a b E : ℝ),
    4 ≤ m → 0 ≤ M → M = 2 * a + b →
    |a| ≤ Real.rpow (Xi m 2 1 1) C * E →
    E ≤ 128^m * mbTerms d m M →
    2 * Real.rpow (Xi m 2 1 1) C * 128^m ≤ mbA (6*C+130) m →
    |b| ≤ 2^m * Real.sqrt M * mbFloor d m → mbSelf (6*C+130) d m M

def MbSelfStatement : Prop :=
  GeometryStatement → ∀ (p : Parameters) (C : ℝ) (d : Dim) (L : Side) (m : ℕ),
    0 < C → auxFacts p d L → chainFacts d L → highFacts p .auxiliary d L →
    iterTest p C d L → momentRange d m →
    Real.sqrt (g p d L .auxiliary) ≤ mbFloor d m →
    0 ≤ mbM p d L .auxiliary m ∧ mbSelf (6*C+130) d m (mbM p d L .auxiliary m)

end Parisi
