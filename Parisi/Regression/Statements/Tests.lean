module
public import Parisi.Regression.Statements.Comparison

@[expose] public section
noncomputable section
open MeasureTheory
namespace Parisi
open Local Contracts

variable {C : Radius} {n : ℕ}

def regTestBound (C : Radius) (F : Test n) (M : ℝ) : Prop :=
  Continuous F ∧ 0 ≤ M ∧ ∀ u, (∀ j, |u j| ≤ C.val) → |F u| ≤ M

def regMu (p : Parameters) (s : RegSite C) (F : Test n) := fullMean p s.D.K s.i F
def regFull (p : Parameters) (s : RegSite C) := fullLaw p C s.D.K s.i
def regMinus (p : Parameters) (s : RegSite C) := minusLaw p C s.D.K s.i
def regLambda (p : Parameters) (s : RegSite C) (F : Test n) := lawMean (regMinus p s) F

def regWord (n : ℕ) (z : ℕ → ℂ) : ℂ := (∑ j ∈ Finset.Ico 1 n, z j) - n * z n

def regFourierWord (p : Parameters) (n : ℕ) (ω : ℝ) (R : ℕ → ℕ → ℝ) :=
  regWord n (fun a => fourier p ω (R 0 a))

def regSpinF (s : RegSite C) (F : Test n) (τ : RegSample s.U) : ℂ :=
  ↑(readOff F (regR s τ))

def regCenterTest (p : Parameters) (s : RegSite C) (F : Test n) (τ : RegSample s.U) : ℂ :=
  regSpinF s F τ - ↑(regMu p s F)

def regSpinWord (p : Parameters) (s : RegSite C) (n : ℕ) (ω : ℝ) (τ : RegSample s.U) :=
  regFourierWord p n ω (regR s τ)

def regSpinGG (p : Parameters) (s : RegSite C) (F : Test n) (ω m : ℝ) (τ : RegSample s.U) :=
  (regSpinF s F τ - ↑m) * regSpinWord p s n ω τ

def regBoxRead (R : Overlaps C.val) (a b : ℕ) := (R a b).val

def regRange (s : RegSite C) : Prop :=
  (∀ τ a b, |weighted (s.D.K s.i) τ a b| ≤ C.val) ∧
    ∀ τ a b, |regR s τ a b| ≤ C.val

def regLawRead (p : Parameters) (s : RegSite C) : Prop :=
  ∀ f : (ℕ → ℕ → ℝ) → ℂ, Continuous f →
    Integrable (fun R => f (regBoxRead (C := C) R)) (regMinus p s).toMeasure ∧
    Integrable (fun x => f (regR s x.2)) (regQ (regPlain p s)) ∧
    (∫ R, f (regBoxRead (C := C) R) ∂(regMinus p s).toMeasure) =
      regSpinMean (regPlain p s) (fun τ => f (regR s τ))

def regMeanFacts (p : Parameters) (s : RegSite C) (F : Test n) (M : ℝ) : Prop :=
  lawMean (regFull p s) F = regMu p s F ∧ |regMu p s F| ≤ M ∧
    regSpinMean (regPlain p s) (regSpinF s F) = ↑(regLambda p s F)

def regTestFacts (p : Parameters) (s : RegSite C) (F : Test n) (ω M : ℝ) : Prop :=
  regMeanFacts p s F M ∧ regBounded (regSpinF s F) M ∧
    regBounded (regCenterTest p s F) (2*M) ∧
    regBounded (regSpinWord p s n ω) (2*n) ∧
    regBounded (regSpinGG p s F ω (regMu p s F)) (4*n*M) ∧
    regSpinMean (regPlain p s) (regSpinGG p s F ω (regLambda p s F)) =
      -ggError p (regMinus p s) F ω

def RegTestBoundStatement : Prop :=
  ∀ (C : Radius) (n : ℕ) (F : Test n) (L : ℝ), 0 ≤ L → lip L F →
    ∃ M, regTestBound C F M

def RegRangeStatement : Prop :=
  ∀ (C : Radius) (s : RegSite C), regRange s

def RegFullMeanStatement : Prop :=
  ProfileStatement → ∀ (p : Parameters) (C : Radius) (s : RegSite C) (n : ℕ)
    (F : Test n) (M : ℝ), regTestBound C F M → regRange s →
    lawMean (regFull p s) F = regMu p s F ∧ |regMu p s F| ≤ M

def RegRealLawStatement : Prop :=
  ProfileStatement → ReplicasStatement → ∀ (p : Parameters) (C : Radius) (s : RegSite C),
    regRange s → regSampling (iid (Features s.U)).toMeasure (regG (regPlain p s)) →
    ∀ f : (ℕ → ℕ → ℝ) → ℝ, Continuous f →
      (∫ R, f (regBoxRead (C := C) R) ∂(regMinus p s).toMeasure) =
        ∫ x, f (regR s x.2) ∂regQ (regPlain p s)

def RegComplexLawStatement : Prop :=
  ∀ (p : Parameters) (C : Radius) (s : RegSite C),
    regRange s → IsProbabilityMeasure (regQ (regPlain p s)) →
    (∀ f : (ℕ → ℕ → ℝ) → ℝ, Continuous f →
      (∫ R, f (regBoxRead (C := C) R) ∂(regMinus p s).toMeasure) =
        ∫ x, f (regR s x.2) ∂regQ (regPlain p s)) → regLawRead p s

def RegLambdaStatement : Prop :=
  ∀ (p : Parameters) (C : Radius) (s : RegSite C) (n : ℕ) (F : Test n),
    Continuous F → regLawRead p s →
      regSpinMean (regPlain p s) (regSpinF s F) = ↑(regLambda p s F)

def RegSignStatement : Prop :=
  ∀ (p : Parameters) (C : Radius) (s : RegSite C) (n : ℕ) (F : Test n) (ω : ℝ),
    Continuous F → regLawRead p s →
    regSpinMean (regPlain p s) (regSpinGG p s F ω (regLambda p s F)) =
      -ggError p (regMinus p s) F ω

def RegSpinBoundStatement : Prop :=
  ∀ (p : Parameters) (C : Radius) (s : RegSite C) (n : ℕ) (F : Test n) (M : ℝ),
    regTestBound C F M → regRange s → |regMu p s F| ≤ M →
    regBounded (regSpinF s F) M ∧ regBounded (regCenterTest p s F) (2*M)

def RegWordBoundStatement : Prop :=
  ∀ (p : Parameters) (C : Radius) (s : RegSite C) (n : ℕ) (ω : ℝ),
    regBounded (regSpinWord p s n ω) (2*n)

def RegBoundProductStatement : Prop :=
  ∀ (p : Parameters) (C : Radius) (s : RegSite C) (n : ℕ) (F : Test n) (ω M : ℝ),
    regBounded (regCenterTest p s F) (2*M) → regBounded (regSpinWord p s n ω) (2*n) →
    regBounded (regSpinGG p s F ω (regMu p s F)) (4*n*M)

def RegLawReadStatement : Prop :=
  ProfileStatement → ReplicasStatement → ∀ (p : Parameters) (C : Radius) (s : RegSite C),
    regLawRead p s

def RegTestFactsStatement : Prop :=
  ProfileStatement → ReplicasStatement → ∀ (p : Parameters) (C : Radius) (s : RegSite C)
    (n : ℕ) (F : Test n) (ω M : ℝ), regTestBound C F M → regTestFacts p s F ω M

end Parisi
