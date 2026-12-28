module
public import Parisi.Local.Interface

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology
namespace Parisi
open Local Contracts

structure RegSite (C : Radius) where
  D : System
  i : D.V
  bound : ∀ j, row D.K j ≤ C.val

variable {C : Radius}

abbrev RegSite.U (s : RegSite C) := Outside s.i
abbrev RegSample (V : Type) := ℕ → Spin V
abbrev RegObs (V : Type) := Noise V × RegSample V

def regRow (s : RegSite C) := row s.D.K s.i
def regB (s : RegSite C) := rowSq s.D.K s.i
def regK (s : RegSite C) (j : s.U) := s.D.K s.i j.val
def regV (p : Parameters) (s : RegSite C) (j : s.U) := p.t * regK s j
def regD (p : Parameters) := p.t ^ 2 / p.γ
def regT (p : Parameters) (C : Radius) := p.t * C.val

def regR (s : RegSite C) (τ : RegSample s.U) := weighted (regK s) τ

def regSlope (p : Parameters) (s : RegSite C) : Noise s.U :=
  Sum.elim (fun j => regV p s j / Real.sqrt (p.γ + regV p s j)) (fun _ => 0)

def regSD (p : Parameters) (s : RegSite C) (j : s.U) :=
  Real.sqrt (p.γ * regV p s j / (p.γ + regV p s j))

def regCov (p : Parameters) (s : RegSite C) (τ : RegSample s.U) (a b : ℕ) :=
  weighted (fun j => regSD p s j ^ 2) τ a b

def regDiag (p : Parameters) (s : RegSite C) := sqNorm (regSD p s)

def regM (p : Parameters) (s : RegSite C) (a : ℕ) (x : RegObs s.U) :=
  lin (regSlope p s) (gaugeNoise (x.2 a) x.1)

def regJ (p : Parameters) (s : RegSite C) (x : Noise s.U) (z : s.U → ℝ) :=
  (regressedPair p.γ (regV p s) (Sum.elim (fun j => x (Sum.inl j)) z)).2

def regY {V : Type} [Fintype V] (J : V → ℝ) (σ : Spin V) :=
  ∑ j, J j * sign (σ j)

def regProduct {V : Type} [Fintype V] (ω : ℝ) (a : ℕ) (J : V → ℝ) (τ : RegSample V) :=
  phase ω (regY J (τ 0)) * (Real.exp (-2 * regY J (τ a)) : ℂ)

def regH (ω : ℝ) : ℝ := (4 - ω^2) / 2

def regZ (p : Parameters) (s : RegSite C) (ω : ℝ) (a : ℕ) (x : RegObs s.U) : ℂ :=
  ↑(ω * regM p s 0 x) * Complex.I - ↑(2 * regM p s a x) +
    ↑(regH ω * regDiag p s) + ↑(-2 * ω * regCov p s x.2 0 a) * Complex.I

def regCoeff (p : Parameters) (s : RegSite C) (ω : ℝ) (a : ℕ)
    (τ : RegSample s.U) (j : s.U) : ℂ :=
  ↑(regSD p s j) * (↑(ω * sign (τ 0 j)) * Complex.I - ↑(2 * sign (τ a j)))

def regRowFacts (p : Parameters) (s : RegSite C) : Prop :=
  (∀ j, 0 ≤ regV p s j) ∧ (∑ j, regV p s j) = p.t * regRow s ∧
  sqNorm (regV p s) = p.t^2 * regB s ∧ 0 ≤ regB s ∧ regB s ≤ C.val^2 ∧
  0 ≤ regRow s ∧ regRow s ≤ C.val

def regCovFacts (p : Parameters) (s : RegSite C) : Prop :=
  0 ≤ regDiag p s ∧ regDiag p s ≤ p.t * regRow s ∧
  |regDiag p s - p.t * regRow s| ≤ regD p * regB s ∧
  ∀ τ a b, |regCov p s τ a b - p.t * regR s τ a b| ≤ regD p * regB s

def regResidualFormula (p : Parameters) (s : RegSite C) : Prop :=
  ∀ (ω : ℝ) (a : ℕ) (x : RegObs s.U),
    let f := fun z => regProduct ω a (regJ p s x.1 z) x.2
    Integrable f (iid s.U).toMeasure ∧
      (∫ z, f z ∂(iid s.U).toMeasure) = Complex.exp (regZ p s ω a x)

def RegRowsStatement : Prop :=
  ∀ (p : Parameters) (C : Radius) (s : RegSite C), regRowFacts p s

def RegScalarVarianceStatement : Prop :=
  ∀ (γ v : ℝ), 0 < γ → 0 ≤ v →
    let d := Real.sqrt (γ * v / (γ + v))
    let l := v / Real.sqrt (γ + v)
    d^2 + l^2 = v ∧ l^2 ≤ v^2 / γ ∧
      v / (γ + v) * Real.sqrt (γ + v) = l

def RegSlopeStatement : Prop :=
  ∀ (p : Parameters) (C : Radius) (s : RegSite C), regRowFacts p s →
    (∀ j, regSD p s j ^ 2 + regSlope p s (Sum.inl j) ^ 2 = regV p s j ∧
      regSlope p s (Sum.inl j) ^ 2 ≤ regV p s j ^ 2 / p.γ) →
    sqNorm (regSlope p s) ≤ regD p * regB s

def RegCovarianceStatement : Prop :=
  ∀ (p : Parameters) (C : Radius) (s : RegSite C), regRowFacts p s →
    (∀ j, regSD p s j ^ 2 + regSlope p s (Sum.inl j) ^ 2 = regV p s j) →
    sqNorm (regSlope p s) ≤ regD p * regB s → regCovFacts p s

def RegDecomposeStatement : Prop :=
  ∀ (p : Parameters) (C : Radius) (s : RegSite C),
    (∀ j, regV p s j / (p.γ + regV p s j) * Real.sqrt (p.γ + regV p s j) =
      regSlope p s (Sum.inl j)) →
    ∀ (x : RegObs s.U) (z : s.U → ℝ) (a : ℕ),
      regY (regJ p s x.1 z) (x.2 a) = regM p s a x +
        ∑ j, regSD p s j * sign (x.2 a j) * z j

def RegBilinearStatement : Prop :=
  ∀ (p : Parameters) (C : Radius) (s : RegSite C) (ω : ℝ) (a : ℕ) (τ : RegSample s.U),
    (∑ j, regCoeff p s ω a τ j ^ 2) / 2 =
      ↑(regH ω * regDiag p s) + ↑(-2 * ω * regCov p s τ 0 a) * Complex.I

def RegProductSplitStatement : Prop :=
  ∀ (p : Parameters) (C : Radius) (s : RegSite C) (ω : ℝ) (a : ℕ) (x : RegObs s.U),
    (∀ z b, regY (regJ p s x.1 z) (x.2 b) = regM p s b x +
      ∑ j, regSD p s j * sign (x.2 b j) * z j) →
    ∀ z, regProduct ω a (regJ p s x.1 z) x.2 =
      Complex.exp (↑(ω * regM p s 0 x) * Complex.I - ↑(2 * regM p s a x)) *
        Complex.exp (∑ j, regCoeff p s ω a x.2 j * ↑(z j))

def RegSecondMomentsStatement : Prop :=
  ∀ (p : Parameters) (C : Radius) (s : RegSite C),
    regRowFacts p s ∧ sqNorm (regSlope p s) ≤ regD p * regB s ∧ regCovFacts p s

def RegResidualSumStatement : Prop :=
  ∀ (p : Parameters) (C : Radius) (s : RegSite C) (x : RegObs s.U) (z : s.U → ℝ) (a : ℕ),
    regY (regJ p s x.1 z) (x.2 a) = regM p s a x +
      ∑ j, regSD p s j * sign (x.2 a j) * z j

def RegConditionalStatement : Prop :=
  GaussianStatement → ∀ (p : Parameters) (C : Radius) (s : RegSite C), regResidualFormula p s

end Parisi
