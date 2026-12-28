module
public import Parisi.PinnedPairing.Statements.Costs

@[expose] public section
noncomputable section
namespace Parisi
open Spatial

def ppDelta (m : ℕ) : ℝ := 1 / (m:ℝ)^2

def ppTotal (A : ℕ) (E D : ℝ) : ℝ := 1 + D + A * (E+1)

def ppLoss (d : Dim) (m : ℕ) (E X : ℝ) : ℝ :=
  2 * budget d 1 m * Real.exp (E * (m:ℝ)^5) * X

def ppFloorPowerStatement : Prop :=
  ∀ (d : Dim) (m : ℕ) (X : ℝ), 4 ≤ m → ppFloor d m ≤ X →
    0 ≤ ppDelta m ∧ ppDelta m ≤ 1 ∧
    Real.rpow X (1-ppDelta m) ≤ budget d 1 m * X

def ppInterpolateStatement : Prop :=
  ∀ (d : Dim) (m : ℕ) (E X P a t : ℝ),
    0 ≤ E → 0 < X → 1 ≤ P → 0 ≤ a → 0 ≤ ppDelta m → ppDelta m ≤ 1 →
    Real.rpow X (1-ppDelta m) ≤ budget d 1 m * X →
    |t| ≤ Real.exp (E * (m:ℝ)^5) * P * X → |t| ≤ 2 * a →
    |t| ≤ ppLoss d m E X * (P * Real.rpow a (ppDelta m))

def ppSumBoundStatement : Prop :=
  ∀ (n : ℕ) (a P : ℕ → ℝ) (s K D : ℝ), 0 ≤ K →
    HasSum (fun k => bin n k * a k) s →
    Summable (fun k => bin n k * P k) → (∑' k, bin n k * P k) ≤ D →
    (∀ k, |a k| ≤ K * P k) → |s| ≤ K * D

def ppAbsorbStatement : Prop :=
  ∀ (d : Dim) (A m b n : ℕ) (E D X : ℝ), regime d A m b n →
    0 ≤ E → 0 ≤ X →
    ppLoss d m E X * budget d D m ≤ budget d (ppTotal A E D) m * X

def ppSplitStatement : Prop :=
  ∀ (d : Dim) (m : ℕ) (D w₀ g₀ : ℝ), 4 ≤ m → 0 < D →
    budget d D m * (w₀ * g₀ + ppFloor d m) ≤
      budget d D m * w₀ * g₀ + Real.rpow d.val (D-m)

def ppSummationStatement : Prop :=
  ∀ {d : Dim} {L : Side} (p : Parameters) (i : System) (B : Finset (Torus d L))
    (m n v R A : ℕ) (C C₀ E D X : ℝ) (U : Test d L),
    0 < C₀ → 0 ≤ E → extended d A m B.card n v R → ppFloor d m ≤ X →
    ppGeometry d L → ppGood p i d L → pinLaw p C₀ i B →
    pinSumFacts p C₀ D i B (ppLarge A C) m n → First n U →
    expect p i ∅ (fun σ => |U σ|) ≤ 2 →
    (∀ k, |ppTerm p i B n U k| ≤
      Real.exp (E * (m:ℝ)^5) * ppPoly (ppLarge A C) m k * X) →
    |expect p i B U| ≤ budget d (ppTotal A E D) m * X

def ppTrialBoundStatement : Prop :=
  ∀ {d : Dim} {L : Side} (p : Parameters) (i : System) (B : Finset (Torus d L))
    (m n v R j A : ℕ) (C H C₀ D : ℝ) (U : Test d L),
    0 < C → 0 < H → 0 < C₀ → 0 < D →
    ppGeometry d L → ppGood p i d L → SpectrumFacts d L →
    moments p H d L → highFacts p i d L → iterTest p C d L →
    extended d A m B.card n v R → momentRange d m →
    ((v+B.card:ℕ):ℝ) ≤ Real.rpow d.val (1/8:ℝ) → Real.sqrt (rho d L) ≤ ppFloor d m →
    pinLaw p C₀ i B → pinSumFacts p C₀ D i B (ppLarge A C) m n →
    ppTrial p i B m n v R j U →
    let T := ppTotal A (ppExponent A C H) D
    |expect p i B U| ≤ budget d T m * w d j * g p d L i + Real.rpow d.val (T-m)

end Parisi
