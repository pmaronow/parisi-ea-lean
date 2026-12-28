module
public import Parisi.SingleTransfer.Statements.Symmetry

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped ContDiff
namespace Parisi
open Spatial Parisi.ST Local Contracts

namespace ST
variable {d : Dim} {L : Side}

def nSites (d : Dim) (L : Side) : ℝ := Fintype.card (Torus d L)
def sumBound (Z : Finset (Col d L)) (b : W d L → ℝ) : ℝ :=
  nSites d L * Z.card * ∫ w, b w ∂μ d L

def plusEval (G : ST.Joint d L) (z : Inputs d L → ℝ) : ℝ :=
  G z (allPlus (Torus d L))

def plusMass (p : Parameters) (d : Dim) (L : Side) (s : ℝ) (z : Inputs d L → ℝ) : ℝ :=
  Fintype.card (X d L) * Real.exp (pathLog p s z (allPlus (Torus d L)))

def plusMeasure (p : Parameters) (d : Dim) (L : Side) (s : ℝ) : Measure (Inputs d L → ℝ) :=
  (iid (Inputs d L)).toMeasure.withDensity fun z => ENNReal.ofReal (plusMass p d L s z)

def GaugePath (p : Parameters) (d : Dim) (L : Side) (s : ℝ) : Prop :=
  ∀ τ : X d L, PathSym p s (gaugeNoise τ) (signedVec τ) (spinProduct τ)

def Transfers (p : Parameters) (s : ℝ) (P : Law (Inputs d L → ℝ)) : Prop :=
  ∀ G : Joint d L, GaugeJoint G → Integrable (plusEval G) P.toMeasure →
    pathInt p s G ∧ pathMean p s G = ∫ z, plusEval G z ∂P.toMeasure

def AtPlus (p : Parameters) (d : Dim) (L : Side) (s : ℝ) : Prop :=
  ∃ P : Law (Inputs d L → ℝ), strongLaw 1 P ∧ Transfers p s P

def NoisyBound (u : W d L → ℝ) : Prop :=
  Measurable u ∧ (∃ B : ℝ, ∀ w, |u w| ≤ B) ∧ ∀ τ w, u (gaugeNoise τ w) = u w

def EnergyControl (f : Obs d L) (u : W d L → ℝ) : Prop :=
  NoisyBound u ∧ ContDiff ℝ ∞ (plusEval (liftObs f)) ∧
    ∀ z, energyGrad (plusEval (liftObs f)) z ≤ u (noisePart z)

end ST

def StIidDensityStatement : Prop :=
  ∀ (I : Type) [Fintype I], ∃ c : ℝ, 0 < c ∧ (iid I).toMeasure =
    volume.withDensity fun z => ENNReal.ofReal (c * Real.exp (-(∑ i, z i ^ 2) / 2))

def StLineStatement : Prop :=
  ∀ (I : Type) [Fintype I] (U : (I → ℝ) → ℝ), ContDiff ℝ ∞ U →
    ∀ x v, deriv (deriv (fun t : ℝ => U (x + t • v))) 0 = secondDir U x v

def StMassStatement : Prop :=
  ∀ (p : Parameters) (d : Dim) (L : Side), pathFacts p d L → Marginal p d L →
    ∀ s ∈ Icc (0 : ℝ) 1, GaugePath p d L s →
      IsProbabilityMeasure (plusMeasure p d L s)

def StDensityStatement : Prop :=
  ∀ (p : Parameters) {d : Dim} {L : Side} (s : ℝ) (P : Law (Inputs d L → ℝ)),
    P.toMeasure = plusMeasure p d L s →
    ContDiff ℝ ∞ (potential p s (allPlus (Torus d L))) →
    (∃ c : ℝ, 0 < c ∧ (iid (Inputs d L)).toMeasure =
      volume.withDensity fun z => ENNReal.ofReal (c * Real.exp (-(∑ i, z i ^ 2) / 2))) →
    densityOn P univ (potential p s (allPlus (Torus d L)))

def StTransferPlusStatement : Prop :=
  ∀ (p : Parameters) {d : Dim} {L : Side}, pathFacts p d L →
    ∀ s ∈ Icc (0 : ℝ) 1, GaugePath p d L s →
      ∀ P : Law (Inputs d L → ℝ), P.toMeasure = plusMeasure p d L s → Transfers p s P

def StAtPlusStatement : Prop :=
  ∀ (p : Parameters) (d : Dim) (L : Side), pathFacts p d L → Marginal p d L →
    ∀ s ∈ Icc (0 : ℝ) 1, AtPlus p d L s

def StCenterStatement : Prop :=
  ∀ (p : Parameters) {d : Dim} {L : Side} (s : ℝ) (P : Law (Inputs d L → ℝ)),
    Transfers p s P → ∀ (G : ST.Joint d L) (A : ℝ), GaugeJoint G →
    Measurable (plusEval G) →
    Integrable (fun z => plusEval G z ^ 2) P.toMeasure →
    varOf P (plusEval G) ≤ A → Spread p s G A

def StFieldGaugeStatement : Prop :=
  ∀ (d : Dim) (L : Side), GaugeJoint (field d L) ∧ Measurable (plusEval (field d L))

def StFieldLipStatement : Prop :=
  ∀ (p : Parameters) (d : Dim) (L : Side), auxFacts p d L →
    lip (Real.sqrt (nSites d L * kappa d)) (plusEval (field d L))

def StScoreStatement : Prop :=
  BrascampStatement → ∀ (p : Parameters) (d : Dim) (L : Side), auxFacts p d L →
    ∀ s : ℝ, AtPlus p d L s → Spread p s (field d L) (nSites d L * kappa d)

def StBoundMeanStatement : Prop :=
  ∀ (p : Parameters) {d : Dim} {L : Side}, Marginal p d L →
    ∀ s ∈ Icc (0 : ℝ) 1, ∀ (P : Law (Inputs d L → ℝ)), Transfers p s P →
    ∀ u : W d L → ℝ, NoisyBound u → Integrable (fun z => u (noisePart z)) P.toMeasure ∧
      (∫ z, u (noisePart z) ∂P.toMeasure) = ∫ w, u w ∂μ d L

def StEnergyIntStatement : Prop :=
  ∀ {d : Dim} {L : Side} (P : Law (Inputs d L → ℝ)) (f : Obs d L) (u : W d L → ℝ),
    Bdd f → EnergyControl f u → Integrable (fun z => u (noisePart z)) P.toMeasure →
    Integrable (fun z => plusEval (liftObs f) z ^ 2) P.toMeasure ∧
    Integrable (energyGrad (plusEval (liftObs f))) P.toMeasure ∧
    (∫ z, energyGrad (plusEval (liftObs f)) z ∂P.toMeasure) ≤
      ∫ z, u (noisePart z) ∂P.toMeasure

def StEnergyStatement : Prop :=
  BrascampStatement → ∀ (p : Parameters) {d : Dim} {L : Side}, Marginal p d L →
    ∀ s ∈ Icc (0 : ℝ) 1, AtPlus p d L s →
    ∀ (f : Obs d L) (u : W d L → ℝ), Bdd f → GaugeInv f → EnergyControl f u →
      Spread p s (liftObs f) (∫ w, u w ∂μ d L)

end Parisi
