module
public import Parisi.AuxLevel.Statements.Regularity

@[expose] public section
noncomputable section
open MeasureTheory
open scoped ContDiff
namespace Parisi
open Spatial
variable {I : Type} [Fintype I] {d : Dim} {L : Side}

def alRefresh [DecidableEq I] (i : I) : Prop :=
  MeasurePreserving (fun z : (I → ℝ) × ℝ => Function.update z.1 i z.2)
    ((iid I).toMeasure.prod standard) (iid I).toMeasure

def ALRefreshStatement : Prop :=
  ∀ (J : Type) [Fintype J] [DecidableEq J] (i : J), alRefresh i

def ALRefreshIntegralStatement : Prop :=
  ∀ (J : Type) [Fintype J] [DecidableEq J] (i : J), alRefresh i →
    ∀ f : (J → ℝ) → ℝ, Integrable f (iid J).toMeasure →
    (∫ z, f z ∂(iid J).toMeasure) =
      ∫ z, ∫ t, f (Function.update z i t) ∂standard ∂(iid J).toMeasure

def alGrowth (f : (I → ℝ) → ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ z, |f z| ≤ C * (1 + ‖z‖)

def alSmall (f : (I → ℝ) → ℝ) : Prop :=
  Measurable f ∧ ∃ C : ℝ, 0 < C ∧ ∀ z, |f z| ≤ C * (1 + ‖z‖)^2

def ALModerateStatement : Prop :=
  ALMomentsStatement → ∀ (J : Type) [Fintype J] (l f : (J → ℝ) → ℝ),
    Measurable l → alGrowth l → alSmall f →
    Integrable (fun z => Real.exp (l z) * f z) (iid J).toMeasure

def alSlice [DecidableEq I] (i : I) (l f g : (I → ℝ) → ℝ) : Prop :=
  ∀ z : I → ℝ,
    let u := Function.update z i
    let h := fun t => Real.exp (l (u t)) * f (u t)
    ContDiff ℝ 1 h ∧ ∀ t, HasDerivAt h (Real.exp (l (u t)) * g (u t)) t

def alBounded (f : (I → ℝ) → ℝ) : Prop :=
  Measurable f ∧ ∃ C : ℝ, 0 < C ∧ ∀ z, |f z| ≤ C

def ALSliceIBPStatement : Prop :=
  ALSteinStatement → ∀ (J : Type) [Fintype J] [DecidableEq J] (i : J)
    (l f g : (J → ℝ) → ℝ), alGrowth l → alBounded f → alBounded g → alSlice i l f g →
    ∀ z : J → ℝ, (∫ t, let u := Function.update z i t
      Real.exp (l u) * (f u * u i - g u) ∂standard) = 0

def ALResidualSmallStatement : Prop :=
  ∀ (J : Type) [Fintype J] (i : J) (f g : (J → ℝ) → ℝ),
    alBounded f → alBounded g → alSmall (fun z => f z * z i - g z)

def ALCoordinateStatement : Prop :=
  ALMomentsStatement → ALSteinStatement →
  ∀ (J : Type) [Fintype J] [DecidableEq J] (i : J) (l f g : (J → ℝ) → ℝ),
    Measurable l → alGrowth l → alBounded f → alBounded g → alSlice i l f g →
    let R := fun z => Real.exp (l z) * (f z * z i - g z)
    Integrable R (iid J).toMeasure ∧ (∫ z, R z ∂(iid J).toMeasure) = 0

def alLog (p : Parameters) (σ : ALSpin d L) (z : ALInput d L) : ℝ := pathLog p 1 z σ

def ALLogMeasStatement : Prop :=
  ∀ (p : Parameters) (d : Dim) (L : Side), pathFacts p d L → ∀ σ : ALSpin d L,
    Measurable (alLog p σ)

def alInt (p : Parameters) (F : ALTest d L) : Prop :=
  ∀ σ, Integrable (fun z => Real.exp (alLog p σ z) * F z σ) (iid (Inputs d L)).toMeasure

def alTests (p : Parameters) (d : Dim) (L : Side) : Prop :=
  ∀ F : ALTest d L, (∀ σ, alSmall (fun z => F z σ)) → alInt p F

def ALTestsStatement : Prop :=
  ALMomentsStatement → ∀ (p : Parameters) (d : Dim) (L : Side),
    pathFacts p d L → alRegular p d L → alTests p d L

def alLinear (p : Parameters) (d : Dim) (L : Side) : Prop :=
  ∀ (F G H : ALTest d L), alInt p F → alInt p G → alInt p H →
    ∀ a b c : ℝ, pathMean p 1 (fun z σ => a * F z σ + b * G z σ + c * H z σ) =
      a * pathMean p 1 F + b * pathMean p 1 G + c * pathMean p 1 H

def ALLinearStatement : Prop := ∀ p d L, alLinear p d L

def alOrder (p : Parameters) (d : Dim) (L : Side) : Prop :=
  ∀ (F G : ALTest d L), alInt p F → alInt p G →
    (∀ z σ, F z σ ≤ G z σ) → pathMean p 1 F ≤ pathMean p 1 G

def ALOrderStatement : Prop := ∀ p d L, alOrder p d L

def alCompare (p : Parameters) (d : Dim) (L : Side) : Prop :=
  ∀ (F G H : ALTest d L), alInt p F → alInt p G → alInt p H →
    ∀ a b c : ℝ, (∀ z σ, 0 ≤ a * F z σ + b * G z σ + c * H z σ) →
      0 ≤ a * pathMean p 1 F + b * pathMean p 1 G + c * pathMean p 1 H

def ALCompareStatement : Prop := ∀ p d L, alCompare p d L

end Parisi
