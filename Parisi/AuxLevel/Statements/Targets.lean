module
public import Parisi.Spatial.Path
public import Parisi.Local.Analysis

@[expose] public section
noncomputable section
open MeasureTheory Filter
open scoped ContDiff
namespace Parisi
open Spatial

abbrev ALInput (d : Dim) (L : Side) := Inputs d L → ℝ
abbrev ALSpin (d : Dim) (L : Side) := Spin (Torus d L)
abbrev ALTest (d : Dim) (L : Side) := ALInput d L → ALSpin d L → ℝ

def alN (d : Dim) (L : Side) : ℝ := Fintype.card (Torus d L)

def alErr (d : Dim) (L : Side) : ℝ :=
  levels d * Real.sqrt (2 * rho d L / delta d)

def alMass (p : Parameters) (d : Dim) (L : Side) : ℝ :=
  expect p .auxiliary ∅ (fun (σ : Config d L) => sizeSq (act (centered d L) (u σ 0 1)))

def alEnergy (p : Parameters) (d : Dim) (L : Side) (k : ℕ) : ℝ :=
  pathMean p 1 (fun (z : ALInput d L) σ =>
    sizeSq (psiLevel p k z σ) + projectedTrace σ (levelCov p z k))

def ALMomentsStatement : Prop :=
  ∀ (I : Type) [Fintype I] (C : ℝ), Integrable (Local.envelope (I := I) C) (iid I).toMeasure

def ALSteinStatement : Prop :=
  ∀ f : ℝ → ℝ, ContDiff ℝ 1 f →
    (∃ C : ℝ, 0 < C ∧ ∀ x, |f x| + |deriv f x| ≤ Real.exp (C * (1 + |x|))) →
    Integrable (fun x => x * f x) standard ∧ Integrable (deriv f) standard ∧
    (∫ x, x * f x ∂standard) = ∫ x, deriv f x ∂standard

def ALSamplingStatement : Prop :=
  ∀ (p : Parameters) (d : Dim) (L : Side), pathFacts p d L → auxFacts p d L →
    pathMean p 1 (fun (_ : ALInput d L) _ => 1) = 1 ∧
    alMass p d L = (∑ k ∈ Finset.range (levels d), alEnergy p d L k) / levels d

def ALIsolationStatement : Prop :=
  ALMomentsStatement → ALSteinStatement →
  ∀ (p : Parameters) (d : Dim) (L : Side), pathFacts p d L → auxFacts p d L →
    SpectrumFacts d L → isolatedLevel p d L

def ALProjectionStatement : Prop :=
  ALMomentsStatement → ∀ (p : Parameters) (d : Dim) (L : Side),
    pathFacts p d L → auxFacts p d L → SpectrumFacts d L → 1 ≤ depth d →
    isolatedLevel p d L → alMass p d L / alN d L ≤ 3 / levels d + 5 * alErr d L

def ALScaleStatement : Prop :=
  ∀ᶠ d : Dim in atTop, ∀ (p : Parameters) (L : Side), auxFacts p d L → SpectrumFacts d L →
    1 ≤ depth d ∧ 3 / (levels d : ℝ) + 5 * alErr d L ≤ Real.exp (-(Real.log d.val)^5 / 2)

def alTranslation (d : Dim) (L : Side) : Prop :=
  ∀ x y z : Torus d L, torusDist (x+z) (y+z) = torusDist x y

def ALSpatialStatement : Prop :=
  ∀ (p : Parameters) (d : Dim) (L : Side), auxFacts p d L → SpectrumFacts d L →
    alTranslation d L → g p d L .auxiliary ≤ 4 * (alMass p d L / alN d L)

end Parisi
