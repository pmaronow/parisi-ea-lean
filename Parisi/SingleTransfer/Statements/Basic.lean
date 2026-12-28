module
public import Parisi.Spatial.Path
public import Parisi.Spatial.Transfer
public import Parisi.Local.Interface
public import Parisi.Core.Interface

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped ContDiff
namespace Parisi
open Spatial Local Contracts

namespace ST
abbrev Col (d : Dim) (L : Side) := Features (Torus d L)
abbrev W (d : Dim) (L : Side) := Noise (Torus d L)
abbrev X (d : Dim) (L : Side) := Spin (Torus d L)
abbrev Obs (d : Dim) (L : Side) := W d L → X d L → ℝ
abbrev Joint (d : Dim) (L : Side) := (Inputs d L → ℝ) → X d L → ℝ
variable {d : Dim} {L : Side}

def μ (d : Dim) (L : Side) := (iid (Col d L)).toMeasure

def Bdd (f : Obs d L) : Prop := ∃ B : ℝ, ∀ w σ, |f w σ| ≤ B

def Uses (Z : Finset (Col d L)) (f : Obs d L) : Prop :=
  ∀ w v, (∀ i ∈ Z, w i = v i) → f w = f v

def Active (p : Parameters) (Z : Finset (Col d L)) : Prop :=
  ∀ i ∈ Z, 0 < amplitudes p (torusK d L) i

def mx (f : Obs d L) (w : W d L) : ℝ := maxVal fun σ => |f w σ|

def rmsF (f : Obs d L) : ℝ := Real.sqrt (∫ w, mx f w ^ 2 ∂μ d L)

def Regular (f : Obs d L) (b : W d L → ℝ) : Prop :=
  Bdd f ∧ (∀ σ, ContDiff ℝ ∞ fun w => f w σ) ∧ Measurable b ∧
  (∃ B : ℝ, ∀ w, b w ≤ B) ∧ ∀ w σ, energyGrad (fun v => f v σ) w ≤ b w

def rot (Z : Finset (Col d L)) (θ : ℝ) (w y : W d L) : W d L :=
  fun i => if i ∈ Z then Real.cos θ * w i + Real.sin θ * y i else w i

def companion (Z : Finset (Col d L)) (θ : ℝ) (w y : W d L) : W d L :=
  fun i => if i ∈ Z then Real.sin θ * w i - Real.cos θ * y i else y i

def stSmooth (Z : Finset (Col d L)) (θ : ℝ) (f : Obs d L) : Obs d L :=
  fun w σ => ∫ y, f (rot Z θ w y) σ ∂μ d L

def wt (p : Parameters) (s : ℝ) (e : Env d L) (σ : X d L) : ℝ :=
  let H := (auxSpin p (torusK d L) (fun _ => s)).hamiltonian e
  Real.exp (H σ) / partition H

def avg (p : Parameters) (s : ℝ) (f : Obs d L) : ℝ :=
  ∫ e, ∑ σ, wt p s e σ * f e.1 σ ∂ambient d L

def liftObs (f : Obs d L) : Joint d L := fun z => f (noisePart z)

def field (d : Dim) (L : Side) : Joint d L :=
  fun z σ => twist (fun _ => 1) (pathAt (pathPart z) (depth d)) σ

def pathInt (p : Parameters) (s : ℝ) (G : Joint d L) : Prop :=
  ∀ σ, Integrable (fun z => Real.exp (pathLog p s z σ) * G z σ) (iid (Inputs d L)).toMeasure

def Spread (p : Parameters) (s : ℝ) (G : Joint d L) (A : ℝ) : Prop :=
  ∃ m : ℝ, pathInt p s (fun z σ => (G z σ - m)^2) ∧
    pathMean p s (fun z σ => (G z σ - m)^2) ≤ A

end ST
open Parisi.ST

def StWeightStatement : Prop :=
  ∀ (p : Parameters) {d : Dim} {L : Side} (s : ℝ) (e : Env d L),
    (∀ σ, 0 < wt p s e σ) ∧ ∑ σ, wt p s e σ = 1

def StRotationLawStatement : Prop :=
  GaussianStatement → ∀ {d : Dim} {L : Side} (Z : Finset (Col d L)) (θ : ℝ),
    MeasurePreserving (fun x : W d L × W d L => (rot Z θ x.1 x.2, companion Z θ x.1 x.2))
      ((μ d L).prod (μ d L)) ((μ d L).prod (μ d L))

def StSmoothingStatement : Prop :=
  GaussianStatement → ∀ {d : Dim} {L : Side} (Z : Finset (Col d L)) (θ : ℝ) (f : Obs d L),
    θ ∈ Ioc (0 : ℝ) 1 → Measurable (Function.uncurry f) → Bdd f → Uses Z f →
    Uses Z (stSmooth Z θ f) ∧ ∃ b, Regular (stSmooth Z θ f) b ∧
      Real.sqrt (∫ w, b w ∂μ d L) ≤ θ⁻¹ * rmsF f

def StRotationStatement : Prop :=
  GaussianStatement → ∀ (p : Parameters) {d : Dim} {L : Side}, auxFacts p d L →
    ∀ (Z : Finset (Col d L)) (θ s : ℝ) (f : Obs d L),
    θ ∈ Ioc (0 : ℝ) 1 → s ∈ Icc (0 : ℝ) 1 →
    (∀ σ, Measurable (fun e : Env d L => wt p s e σ)) →
    Measurable (Function.uncurry f) → Bdd f →
    |avg p s (stSmooth Z θ f) - avg p s f| ≤
      Real.sqrt (max p.t p.γ) * θ * Real.sqrt Z.card * rmsF f

def StBoundedPathStatement : Prop :=
  ∀ (p : Parameters) {d : Dim} {L : Side}, pathFacts p d L →
    ∀ s ∈ Icc (0 : ℝ) 1, ∀ F : W d L → Path d L → X d L → ℝ,
      Measurable (fun w : W d L × Path d L × X d L => F w.1 w.2.1 w.2.2) →
      (∃ B : ℝ, ∀ w z σ, |F w z σ| ≤ B) →
      leafMean p s F = pathMean p s (fun z => F (noisePart z) (pathPart z))

def StInterpolationStatement : Prop :=
  StBoundedPathStatement →
  ∀ (p : Parameters) {d : Dim} {L : Side}, auxFacts p d L → pathFacts p d L →
    ∀ (f : Obs d L) (A B : ℝ), Measurable (Function.uncurry f) → Bdd f →
    0 ≤ A → 0 ≤ B →
    (∀ s ∈ Icc (0 : ℝ) 1, Spread p s (liftObs f) A ∧ Spread p s (field d L) B) →
    |pathMean p 1 (liftObs f) - pathMean p 0 (liftObs f)| ≤ Real.sqrt A * Real.sqrt B

end Parisi
