module
public import Parisi.FiniteRecursion.Statements.Experiment

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal
namespace Parisi.FiniteRecursion
open Parisi.Cascade Parisi.Contracts

variable {r : ℕ}

def offer (d : Fin r → ℝ) (u : ℝ) (y : Fin r → ℝ) : ℝ := terminal (u + linear d y)
def tilt (d : Fin r → ℝ) (c : ℝ) (y : Fin r → ℝ) : ℝ := c * linear d y

def mass (d : Fin r → ℝ) (c : ℝ) (wz : Tree r) : ℝ :=
  markedSum (tilt d c) wz.1 wz.2

def coshMass (d : Fin r → ℝ) (u : ℝ) (wz : Tree r) : ℝ :=
  markedSum (offer d u) wz.1 wz.2

def logMass (d : Fin r → ℝ) (u : ℝ) (wz : Tree r) : ℝ :=
  Real.log (coshMass d u wz)

def recursion (m d : Fin r → ℝ) (u : ℝ) : ℝ :=
  markRec r m (normals r) (offer d u)

def drift (m d : Fin r → ℝ) : ℝ := ∑ i, m i * d i / 2

def GoodTilt (d : Fin r → ℝ) (c : ℝ) (wz : Tree r) : Prop :=
  Integrable (fun α => Real.exp (tilt d c (pathMarks α wz.2))) wz.1.toMeasure ∧
    0 < mass d c wz

def TerminalBoundStatement : Prop :=
  LipschitzWith 1 terminal ∧ ∀ u, 0 ≤ terminal u ∧ terminal u ≤ Real.log 2 + |u|

def NormalMomentStatement : Prop :=
  ∀ c : ℝ, Integrable (fun z => Real.exp (c * z)) normal.toMeasure ∧
    (∫ z, Real.exp (c * z) ∂normal.toMeasure) = Real.exp (c ^ 2 / 2) ∧
    Integrable (fun z => Real.exp (|c * z|)) normal.toMeasure

def LinearEnvelopeStatement : Prop :=
  NormalMomentStatement →
  ∀ (r : ℕ) (d : Fin r → ℝ) (c : ℝ), MarkEnvelope (normals r) (tilt d c)

def CoshEnvelopeStatement : Prop :=
  TerminalBoundStatement → NormalMomentStatement →
  ∀ (r : ℕ) (d : Fin r → ℝ) (u : ℝ), MarkEnvelope (normals r) (offer d u)

def MarkValueStatement : Prop :=
  ∀ (r : ℕ) (m d : Fin r → ℝ), ValidLevels m → ∀ u : ℝ,
    (∀ᵐ wz ∂tree m, 0 < coshMass d u wz) ∧
    Integrable (logMass d u) (tree m) ∧ (∫ wz, logMass d u wz ∂tree m) = recursion m d u

def MarkTiltStatement : Prop :=
  ∀ (r : ℕ) (m d : Fin r → ℝ), ValidLevels m → ∀ c : ℝ,
    (∀ᵐ wz ∂tree m, GoodTilt d c wz) ∧ Integrable (mass d c) (tree m) ∧
    Integrable (fun wz => Real.log (mass d c wz)) (tree m) ∧
    (∫ wz, Real.log (mass d c wz) ∂tree m) = markRec r m (normals r) (tilt d c)

def ConsLinearStatement : Prop :=
  ∀ (r : ℕ) (d : Fin (r+1) → ℝ) (y : ℝ) (z : Fin r → ℝ),
    linear d (Fin.cons y z) = Real.sqrt (d 0) * y + linear (Fin.tail d) z

def CoshStepStatement : Prop :=
  ConsLinearStatement → ∀ (r : ℕ) (m d : Fin (r+1) → ℝ), m 0 ≠ 0 →
    recursion m d = smooth (m 0) (d 0) (recursion (Fin.tail m) (Fin.tail d))

def RecLipschitzStatement : Prop :=
  TerminalBoundStatement → ScalarSmoothingStatement → ConsLinearStatement → CoshStepStatement →
  ∀ (r : ℕ) (m d : Fin r → ℝ), ValidLevels m → (∀ i, 0 ≤ d i) →
    LipschitzWith 1 (recursion m d)

def RecStepsStatement : Prop :=
  ScalarSmoothingStatement → ConsLinearStatement → CoshStepStatement →
  (∀ (r : ℕ) (m d : Fin r → ℝ), ValidLevels m → (∀ i, 0 ≤ d i) →
    LipschitzWith 1 (recursion m d)) →
  ∀ (r : ℕ) (m d : Fin r → ℝ), ValidLevels m → (∀ i, 0 ≤ d i) →
  ∀ (V : Fin (r+1) → ℝ → ℝ) (b : ℝ),
    (∀ i : Fin r, V i.castSucc = smooth (m i) (d i) (V i.succ)) →
    V (Fin.last r) = (fun x => terminal x + b) →
    V 0 = (fun x => recursion m d x + b)

def LinearStepStatement : Prop :=
  NormalMomentStatement →
  ∀ (m v x : ℝ), 0 < m → 0 ≤ v →
    smooth m v id x = x + m * v / 2

def LinearRecStatement : Prop :=
  ConsLinearStatement → NormalMomentStatement → LinearStepStatement →
  ∀ (r : ℕ) (m d : Fin r → ℝ), ValidLevels m → (∀ i, 0 ≤ d i) →
    markRec r m (normals r) (tilt d 1) = drift m d

def LinearMeanStatement : Prop :=
  ∀ (r : ℕ) (m d : Fin r → ℝ), ValidLevels m → (∀ i, 0 ≤ d i) →
    Integrable (fun wz => Real.log (mass d 1 wz)) (tree m) ∧
    (∫ wz, Real.log (mass d 1 wz) ∂tree m) = drift m d

end Parisi.FiniteRecursion
