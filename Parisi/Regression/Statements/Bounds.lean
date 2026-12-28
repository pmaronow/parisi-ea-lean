module
public import Parisi.Regression.Statements.Branch

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology
namespace Parisi
open Local Contracts

variable {C : Radius} {n : ℕ}

def regGGCoeff (p : Parameters) (C : Radius) (n : ℕ) (M ω : ℝ) :=
  Real.exp (regA p C ω) * regLinearCost p C n M ω +
    regShiftCost p (4*n*M) + 2*n * regShiftCost p M

def regPlainGG (p : Parameters) (s : RegSite C) (F : Test n) (ω m : ℝ) :=
  regSpinMean (regPlain p s) (regSpinGG p s F ω m)

def regSiteBounds (p : Parameters) (s : RegSite C) (F : Test n) (ω M : ℝ) : Prop :=
  |lawMean (regFull p s) F - regLambda p s F| ≤
    ‖regBranch p s F ω false‖ + regShiftCost p M * Real.sqrt (regB s) ∧
  ‖ggError p (regMinus p s) F ω‖ ≤
    2*n * ‖regBranch p s F ω false‖ + Real.exp (regA p C ω) * ‖regBranch p s F ω true‖ +
      regGGCoeff p C n M ω * Real.sqrt (regB s)

def RegMeanTransferStatement : Prop :=
  ∀ (p : Parameters) (C : Radius) (s : RegSite C) (n : ℕ) (F : Test n) (ω M : ℝ),
    regSpinMean (regPlain p s) (regSpinF s F) = ↑(regLambda p s F) →
    regBranch p s F ω false = regSpinMean (regShift p s) (regSpinF s F) - ↑(regMu p s F) →
    ‖regSpinMean (regShift p s) (regSpinF s F) - regSpinMean (regPlain p s) (regSpinF s F)‖ ≤
      regShiftCost p M * Real.sqrt (regB s) →
    |regMu p s F - regLambda p s F| ≤
      ‖regBranch p s F ω false‖ + regShiftCost p M * Real.sqrt (regB s)

def RegDivideStatement : Prop :=
  ∀ (w c x : ℂ) (A B : ℝ), Real.exp (-A) ≤ ‖c‖ → ‖w - c*x‖ ≤ B →
    ‖x‖ ≤ Real.exp A * (‖w‖ + B)

def RegRecenterStatement : Prop :=
  ∀ (p : Parameters) (C : Radius) (s : RegSite C) (n : ℕ) (F : Test n) (ω M : ℝ),
    IsProbabilityMeasure (regQ (regPlain p s)) →
    regBounded (regSpinWord p s n ω) (2*n) →
    regBounded (regSpinGG p s F ω (regMu p s F)) (4*n*M) →
    ‖regPlainGG p s F ω (regMu p s F) - regPlainGG p s F ω (regLambda p s F)‖ ≤
      2*n * |regMu p s F - regLambda p s F|

def RegTriangleStatement : Prop :=
  ∀ (x y z : ℂ) (a b d e l u v r h : ℝ), 0 ≤ d →
    ‖x‖ ≤ e * (b + l*r) → ‖x-y‖ ≤ u*r → ‖y-z‖ ≤ d*h → h ≤ a + v*r →
    ‖z‖ ≤ d*a + e*b + (e*l + u + d*v)*r

def RegSiteBoundsStatement : Prop :=
  ShiftedFieldsStatement → GaugeStatement → BrascampStatement → GaussianStatement →
  ProfileStatement → ReplicasStatement →
  ∀ (p : Parameters) (C : Radius) (s : RegSite C) (n : ℕ) (F : Test n) (ω M : ℝ),
    regTestBound C F M → regExists p s F ω → regSiteBounds p s F ω M

def RegThinStatement : Prop :=
  ∀ (C : Radius) (D : ℕ → System), regular C D →
    Tendsto (fun k => mean (fun i => Real.sqrt (rowSq (D k).K i))) atTop (𝓝 0)

def RegAverageStatement : Prop :=
  ∀ (D : ℕ → System) (x y z f g : ∀ k, (D k).V → ℝ) (a b c d : ℝ),
    Tendsto (fun k => mean (x k)) atTop (𝓝 0) →
    Tendsto (fun k => mean (y k)) atTop (𝓝 0) →
    Tendsto (fun k => mean (z k)) atTop (𝓝 0) →
    (∀ k i, 0 ≤ f k i) → (∀ k i, 0 ≤ g k i) →
    (∀ k i, f k i ≤ x k i + a * z k i ∧ g k i ≤ b * x k i + c * y k i + d * z k i) →
    Tendsto (fun k => mean (f k)) atTop (𝓝 0) ∧ Tendsto (fun k => mean (g k)) atTop (𝓝 0)

end Parisi
