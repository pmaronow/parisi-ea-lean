module
public import Parisi.Core.Base
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.WithDensity

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal ContDiff
namespace Parisi.Local

variable {I J V : Type}

def sqNorm [Fintype I] (x : I → ℝ) : ℝ := ∑ i, x i ^ 2

def lin [Fintype I] (a z : I → ℝ) : ℝ := ∑ i, a i * z i

def envelope [Fintype I] (C : ℝ) (x : I → ℝ) : ℝ := Real.exp (C * (1 + ∑ i, |x i|))

def secondDir [Fintype I] (f : (I → ℝ) → ℝ) (x w : I → ℝ) : ℝ :=
  fderiv ℝ (fderiv ℝ f) x w w

def curvature [Fintype I] (c : ℝ) (U : (I → ℝ) → ℝ) (x : I → ℝ) : Prop :=
  ∀ w : I → ℝ, c * sqNorm w ≤ secondDir U x w

def energyGrad [Fintype I] [DecidableEq I] (f : (I → ℝ) → ℝ) (x : I → ℝ) : ℝ :=
  ∑ i, (fderiv ℝ f x (Pi.single i 1)) ^ 2

def cube (I : Type) (R : ℝ) : Set (I → ℝ) := {x | ∀ i, |x i| ≤ R}

def densityOn {X : Type} [MeasureSpace X]
    (P : Law X) (s : Set X) (U : X → ℝ) : Prop :=
  ∃ Z : ℝ, 0 < Z ∧ P.toMeasure =
    (volume.restrict s).withDensity fun x => ENNReal.ofReal (Real.exp (-U x) / Z)

def strongLaw [Fintype I] (c : ℝ) (P : Law (I → ℝ)) : Prop :=
  ∃ U : (I → ℝ) → ℝ, ContDiff ℝ ∞ U ∧ (∀ x, curvature c U x) ∧ densityOn P univ U

def lip [Fintype I] (L : ℝ) (f : (I → ℝ) → ℝ) : Prop :=
  ∀ x y : I → ℝ, (f x - f y) ^ 2 ≤ L ^ 2 * sqNorm (x - y)

def maxVal [Fintype I] [Nonempty I] (f : I → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty f

def heatPoint (v w : I → ℝ) (s : ℝ) (z : I → ℝ) : I → ℝ :=
  fun i => Real.sqrt ((1 - s) * v i + s * w i) * z i

def heatMean (v w : I → ℝ) (f : (I → ℝ) → ℝ) (s : ℝ) : ℝ :=
  ∫ z, f (heatPoint v w s z) ∂(iid I).toMeasure

def heatRate [Fintype I] [DecidableEq I] (v w : I → ℝ)
    (f : (I → ℝ) → ℝ) (s : ℝ) : ℝ :=
  ∑ i, (w i - v i) / 2 *
    ∫ z, secondDir f (heatPoint v w s z) (Pi.single i 1) ∂(iid I).toMeasure

def heatDomination [Fintype I] [DecidableEq I] (f : (I → ℝ) → ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ x : I → ℝ, |f x| ≤ envelope C x ∧
    ∀ i, |fderiv ℝ f x (Pi.single i 1)| + |secondDir f x (Pi.single i 1)| ≤ envelope C x

def gaugeNoise (σ : Spin V) (z : Noise V) : Noise V := fun j => feature σ j * z j

def allPlus (V : Type) : Spin V := fun _ => true

def spinProduct (σ τ : Spin V) : Spin V := fun i => decide (σ i = τ i)

section Finite
variable [Fintype V] [DecidableEq V]

def spinWeight (a z : Noise V) (σ : Spin V) : ℝ :=
  Real.exp (amplitudeEnergy a z σ) / partition (amplitudeEnergy a z)

def marginalGauge (a : Noise V) : Measure (Noise V) :=
  (iid (Features V)).toMeasure.withDensity fun z =>
    ENNReal.ofReal (2 ^ Fintype.card V * spinWeight a z (allPlus V))

def jointGauge (a : Noise V) (τ : Spin V) : Measure (Noise V) :=
  (marginalGauge a).withDensity fun z => ENNReal.ofReal (spinWeight a z τ)

def varianceAmplitude (h : V → ℝ) (s : Edge V → ℝ) : Noise V :=
  Sum.elim (fun i => Real.sqrt (h i)) (fun e => Real.sqrt (s e))

def free (h : V → ℝ) (s : Edge V → ℝ) : ℝ :=
  ∫ z, Real.log (partition (amplitudeEnergy (varianceAmplitude h s) z))
    ∂(iid (Features V)).toMeasure

def edgeMoment (h : V → ℝ) (s : Edge V → ℝ) (e : Edge V) : ℝ :=
  ∫ z, (∑ σ, spinWeight (varianceAmplitude h s) z σ * edgeSign σ e) ^ 2
    ∂(iid (Features V)).toMeasure

def varianceRate (h : V → ℝ) (s w : Edge V → ℝ) (u : ℝ) : ℝ :=
  ∑ e, (w e - s e) / 2 *
    (1 - edgeMoment h (fun j => (1-u)*s j + u*w j) e)

end Finite

end Parisi.Local
