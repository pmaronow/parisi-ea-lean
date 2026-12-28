module
public import Parisi.Regression.Statements.Approximation
public import Parisi.Regression.Statements.Tests

@[expose] public section
noncomputable section
open MeasureTheory
namespace Parisi
open Local Contracts

variable {C : Radius} {n : ℕ}

def regBranch (p : Parameters) (s : RegSite C) (F : Test n) (ω : ℝ) (l : Bool) :=
  coefficient p s.D.K s.i F (if l then ω else 0) l

def regExists (p : Parameters) (s : RegSite C) (F : Test n) (ω : ℝ) : Prop :=
  ∀ l : Bool, branchIntegrable p s.D.K s.i F (if l then ω else 0) l

def regBranchMark (p : Parameters) (s : RegSite C) (F : Test n) (ω : ℝ)
    (l : Bool) (y : RegMark s.U) : ℂ :=
  regCenterTest p s F y.2 * if l then regWord n (fun a => regProduct ω a y.1 y.2) else 1

def regIntegrated (p : Parameters) (s : RegSite C) (F : Test n) (ω : ℝ)
    (l : Bool) (x : RegObs s.U) : ℂ :=
  regCenterTest p s F x.2 * if l then regWord n (fun a => Complex.exp (regZ p s ω a x)) else 1

def regEvaluated (p : Parameters) (s : RegSite C) (F : Test n) (ω : ℝ) : Prop :=
  ∀ l, Integrable (regIntegrated p s F ω l) (regLaw p s) ∧
    regBranch p s F ω l = ∫ x, regIntegrated p s F ω l x ∂regLaw p s

def regShiftGG (p : Parameters) (s : RegSite C) (F : Test n) (ω : ℝ) :=
  regSpinMean (regShift p s) (regSpinGG p s F ω (regMu p s F))

def regLinearCost (p : Parameters) (C : Radius) (n : ℕ) (M ω : ℝ) :=
  4 * n * M * regRate p C ω

def regSubstitution (p : Parameters) (s : RegSite C) (F : Test n) (ω M : ℝ) : Prop :=
  regBranch p s F ω false = regSpinMean (regShift p s) (regSpinF s F) - ↑(regMu p s F) ∧
  Real.exp (-regA p C ω) ≤ ‖regFactor p s ω‖ ∧
  ‖regBranch p s F ω true - regFactor p s ω * regShiftGG p s F ω‖ ≤
    regLinearCost p C n M ω * Real.sqrt (regB s)

def RegMarkMeasurableStatement : Prop :=
  ∀ (p : Parameters) (C : Radius) (s : RegSite C) (n : ℕ) (F : Test n) (ω : ℝ) (l : Bool),
    Measurable (regCenterTest p s F) → StronglyMeasurable (regBranchMark p s F ω l)

def RegMarkAlgebraStatement : Prop :=
  ∀ (p : Parameters) (C : Radius) (s : RegSite C) (n : ℕ) (F : Test n) (ω : ℝ) (l : Bool)
    (z : Noise s.U) (g : s.U → ℝ) (τ : RegSample s.U),
    regBranchMark p s F ω l (regOldMap p s ((z,g),τ)) =
      branchTerm p s.D.K s.i F (if l then ω else 0) l g τ

def RegMarkInputStatement : Prop :=
  ∀ (p : Parameters) (C : Radius) (s : RegSite C) (n : ℕ) (F : Test n) (ω : ℝ) (l : Bool),
    regExists p s F ω →
    (∀ z g τ, regBranchMark p s F ω l (regOldMap p s ((z,g),τ)) =
      branchTerm p s.D.K s.i F (if l then ω else 0) l g τ) →
    regNested p s (regBranchMark p s F ω l) ∧
      regBefore p s (regBranchMark p s F ω l) = regBranch p s F ω l

def RegResidualWordStatement : Prop :=
  ∀ (p : Parameters) (C : Radius) (s : RegSite C) (n : ℕ) (F : Test n) (ω : ℝ) (l : Bool),
    regResidualFormula p s →
    regAfter p s (regBranchMark p s F ω l) = regIntegrated p s F ω l

def RegConstantStatement : Prop :=
  ∀ (p : Parameters) (C : Radius) (s : RegSite C) (n : ℕ) (F : Test n) (ω M : ℝ),
    IsProbabilityMeasure (regLaw p s) → regEvaluated p s F ω → regBounded (regSpinF s F) M →
    regBranch p s F ω false = regSpinMean (regShift p s) (regSpinF s F) - ↑(regMu p s F)

def RegLinearRewriteStatement : Prop :=
  ∀ (p : Parameters) (C : Radius) (s : RegSite C) (n : ℕ) (F : Test n) (ω M : ℝ),
    IsProbabilityMeasure (regLaw p s) → regEvaluated p s F ω →
    regBounded (regSpinGG p s F ω (regMu p s F)) (4*n*M) →
    regBranch p s F ω true - regFactor p s ω * regShiftGG p s F ω =
      ∫ x, regCenterTest p s F x.2 * regWord n (fun a => regPoint p s ω a x) ∂regLaw p s

def RegWordIntegralStatement : Prop :=
  ∀ (X : Type) [MeasurableSpace X] (μ : Measure X) (n : ℕ) (M B : ℝ)
    (G : X → ℂ) (f : ℕ → X → ℂ), regBounded G (2*M) → 0 ≤ B →
    (∀ a, Integrable (f a) μ ∧ (∫ x, ‖f a x‖ ∂μ) ≤ B) →
    ‖∫ x, G x * regWord n (fun a => f a x) ∂μ‖ ≤ 4*n*M*B

def RegEvaluatedStatement : Prop :=
  GaussianStatement → ReplicasStatement → ShiftedFieldsStatement →
    ∀ (p : Parameters) (C : Radius) (s : RegSite C) (n : ℕ) (F : Test n) (ω : ℝ),
    regExists p s F ω → Measurable (regCenterTest p s F) → regEvaluated p s F ω

def RegSubstitutionStatement : Prop :=
  GaussianStatement → ReplicasStatement → ShiftedFieldsStatement → GaugeStatement →
    BrascampStatement → ∀ (p : Parameters) (C : Radius) (s : RegSite C) (n : ℕ)
      (F : Test n) (ω M : ℝ), regExists p s F ω → regTestFacts p s F ω M →
      regSubstitution p s F ω M

end Parisi
