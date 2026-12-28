module
public import Parisi.AuxKernel.Statements.Kernel
public import Parisi.Local.Interface

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal NNReal
namespace Parisi
open Cascade Spatial Contracts

abbrev AKMarks (d : Dim) (L : Side) := Marks (depth d) (Vec d L)

def akMarksLaw (d : Dim) (L : Side) : Law (AKMarks d L) :=
  markLaw (fun _ => iid (Torus d L))

variable {d : Dim} {L : Side}

def akStep (a z : Vec d L) (σ : Spin (Torus d L)) : ℝ :=
  twist a (fun x => Real.sqrt (delta d) * z x) σ

def akV (a : Vec d L) : ℝ := depth d * delta d * sizeSq a

def akPull (α : Leaves d) (z : AKMarks d L) : Fin (depth d) × Torus d L → ℝ :=
  fun j => pathMarks α z j.1 j.2

def akRow (a : Vec d L) (σ : Spin (Torus d L)) (x : Torus d L) : ℝ :=
  a x * Real.sqrt (delta d) * sign (σ x)

def AKStepIdentityStatement : Prop :=
  ∀ (d : Dim) (L : Side), 0 < delta d →
    ∀ (a : Vec d L) (σ : Spin (Torus d L)),
      (∀ z, akStep a z σ = Local.lin (akRow a σ) z) ∧
      Local.sqNorm (akRow a σ) = delta d * sizeSq a

def AKStepLawStatement : Prop :=
  ∀ (d : Dim) (L : Side) (a : Vec d L),
    Measurable (akStep a) ∧ ∀ σ, MeasurePreserving (fun z => akStep a z σ)
      (iid (Torus d L)).toMeasure (gaussianReal 0 (delta d * sizeSq a).toNNReal)

def AKPathSumStatement : Prop :=
  ∀ (d : Dim) (L : Side) (a : Vec d L) (τ : Tree d L) (σ : Spin (Torus d L)) (α : Leaves d),
    twist a (leafField τ α) σ = ∑ i, akStep a (pathMarks α τ.2 i) σ

def AKPathProjectionStatement : Prop :=
  ∀ (d : Dim) (L : Side) (α : Leaves d), MeasurePreserving (akPull (L := L) α)
    (akMarksLaw d L).toMeasure (iid (Fin (depth d) × Torus d L)).toMeasure

def AKStackRowStatement : Prop :=
  ∀ (d : Dim) (L : Side) (b : Vec d L),
    let c := fun j : Fin (depth d) × Torus d L => b j.2
    (∀ z : Path d L, (∑ i, Local.lin b (z i)) =
      Local.lin c (fun j => z j.1 j.2)) ∧
    Local.sqNorm c = depth d * Local.sqNorm b

def AKTwistLawStatement : Prop :=
  ∀ (d : Dim) (L : Side) (a : Vec d L) (σ : Spin (Torus d L)) (w : Law (Leaves d)) (α : Leaves d),
    MeasurePreserving (fun z => twist a (leafField (w,z) α) σ) (akMarksLaw d L).toMeasure
      (gaussianReal 0 (akV a).toNNReal)

def AKSiteFieldStatement : Prop :=
  ∀ (d : Dim) (L : Side), 0 < delta d →
    ∀ (w : Law (Leaves d)) (α : Leaves d),
    MeasurePreserving (fun z => leafField (w,z) α) (akMarksLaw d L).toMeasure
      (Measure.infinitePi fun _ : Torus d L => gaussianReal 0 ((depth d : ℝ) * delta d).toNNReal)

def akShared (α β : Branches (depth d)) : ℕ :=
  (Finset.univ.filter fun i => child α i = child β i).card

abbrev AKVertex (d : Dim) := (i : Fin (depth d)) × Branches (i.val+1)

def akFlat (z : AKMarks d L) (q : AKVertex d × Torus d L) := z q.1.1 q.1.2 q.2

def AKFlatMarksStatement : Prop :=
  ∀ (d : Dim) (L : Side), MeasurePreserving (akFlat (d := d) (L := L))
    (akMarksLaw d L).toMeasure (iid (AKVertex d × Torus d L)).toMeasure

def AKIidPairStatement : Prop :=
  ∀ (I X : Type) [MeasurableSpace X] [DecidableEq I] (μ : Measure X) (f : X → I → ℝ),
    MeasurePreserving f μ (iid I).toMeasure →
    ∀ i j, Integrable (fun z => f z i * f z j) μ ∧
      (∫ z, f z i * f z j ∂μ) = if i = j then 1 else 0

def AKPathSiteLawStatement : Prop :=
  GaussianStatement →
    ∀ (d : Dim) (L : Side), 0 < delta d →
    MeasurePreserving (fun z : Fin (depth d) × Torus d L → ℝ =>
      pathAt (fun i x => z (i,x)) (depth d))
      (iid (Fin (depth d) × Torus d L)).toMeasure
      (Measure.infinitePi fun _ : Torus d L => gaussianReal 0 ((depth d : ℝ) * delta d).toNNReal)

def AKMarkPairStatement : Prop :=
  ∀ (d : Dim) (L : Side) (α β : Leaves d) (x y : Torus d L) (i j : Fin (depth d)),
    let f := fun z : AKMarks d L => pathMarks α z i x * pathMarks β z j y
    Integrable f (akMarksLaw d L).toMeasure ∧
    (∫ z, f z ∂(akMarksLaw d L).toMeasure) =
      if i = j ∧ child α i = child β i ∧ x = y then 1 else 0

def AKFieldCovStatement : Prop :=
  ∀ (d : Dim) (L : Side) (w : Law (Leaves d)) (α β : Leaves d) (x y : Torus d L),
    let f := fun z => leafField (w,z) α x * leafField (w,z) β y
    Integrable f (akMarksLaw d L).toMeasure ∧
    (∫ z, f z ∂(akMarksLaw d L).toMeasure) =
      if x = y then delta d * (akShared (d := d) α β : ℝ) else 0

def AKSumCovStatement : Prop :=
  ∀ (d : Dim) (L : Side), 0 < delta d →
    ∀ (w : Law (Leaves d)) (α β : Leaves d) (x y : Torus d L),
    (∀ i j : Fin (depth d),
      let g := fun z : AKMarks d L => pathMarks α z i x * pathMarks β z j y
      Integrable g (akMarksLaw d L).toMeasure ∧
      (∫ z, g z ∂(akMarksLaw d L).toMeasure) =
        if i = j ∧ child α i = child β i ∧ x = y then 1 else 0) →
    let f := fun z => leafField (w,z) α x * leafField (w,z) β y
    Integrable f (akMarksLaw d L).toMeasure ∧
    (∫ z, f z ∂(akMarksLaw d L).toMeasure) =
      if x = y then delta d * (akShared (d := d) α β : ℝ) else 0

def AKProfileLawStatement : Prop :=
  GaussianStatement → ∀ (p : Parameters) (d : Dim) (L : Side) (K : Mat d L)
    (σ : Spin (Torus d L)), MeasurePreserving (fun z => profileEnergy p K z σ)
      (iid (Features (Torus d L))).toMeasure (gaussianReal 0 (Local.sqNorm (amplitudes p K)).toNNReal)

def AKAddLawStatement : Prop :=
  ∀ (X Y : Type) [MeasurableSpace X] [MeasurableSpace Y] (μ : Law X) (ν : Law Y)
    (f : X → ℝ) (g : Y → ℝ) (v u : ℝ≥0),
    MeasurePreserving f μ.toMeasure (gaussianReal 0 v) →
    MeasurePreserving g ν.toMeasure (gaussianReal 0 u) →
    MeasurePreserving (fun z : X × Y => f z.1 + g z.2) (μ.toMeasure.prod ν.toMeasure)
      (gaussianReal 0 (v+u))

abbrev AKGauss (d : Dim) (L : Side) := Noise (Torus d L) × AKMarks d L

def akGaussLaw (d : Dim) (L : Side) : Measure (AKGauss d L) :=
  (iid (Features (Torus d L))).toMeasure.prod (akMarksLaw d L).toMeasure

def akH (p : Parameters) (K : Mat d L) (a : Vec d L) (w : Law (Leaves d))
    (q : AKGauss d L × (Spin (Torus d L) × Leaves d)) : ℝ :=
  profileEnergy p K q.1.1 q.2.1 + twist a (leafField (w,q.1.2) q.2.2) q.2.1

def akVar (p : Parameters) (K : Mat d L) (a : Vec d L) : ℝ≥0 :=
  (Local.sqNorm (amplitudes p K)).toNNReal + (akV a).toNNReal

def AKJointLawStatement : Prop :=
  ∀ (p : Parameters) (d : Dim) (L : Side) (K : Mat d L) (a : Vec d L) (w : Law (Leaves d)),
    Measurable (akH p K a w) ∧ ∀ s, MeasurePreserving (fun z => akH p K a w (z,s))
      (akGaussLaw d L) (gaussianReal 0 (akVar p K a))

def AKExpMeanStatement : Prop :=
  ∀ (X Y : Type) [MeasurableSpace X] [MeasurableSpace Y] [Countable Y]
    [MeasurableSingletonClass Y] (μ : Law X) (ν : Law Y) (v : ℝ) (_ : 0 ≤ v) (f : X → Y → ℝ),
    (∀ y, MeasurePreserving (fun x => f x y) μ.toMeasure (gaussianReal 0 v.toNNReal)) →
    (∀ᵐ x ∂μ.toMeasure, Integrable (fun y => Real.exp (f x y)) ν.toMeasure) ∧
    Integrable (fun x => ∫ y, Real.exp (f x y) ∂ν.toMeasure) μ.toMeasure ∧
    (∫ x, ∫ y, Real.exp (f x y) ∂ν.toMeasure ∂μ.toMeasure) = Real.exp (v / 2)

def AKLeafAverageStatement : Prop :=
    ∀ (d : Dim) (L : Side) (a : Vec d L) (w : Law (Leaves d)) (σ : Spin (Torus d L)),
      (∀ᵐ z ∂(akMarksLaw d L).toMeasure,
        Integrable (fun α => Real.exp (twist a (leafField (w,z) α) σ)) w.toMeasure) ∧
      Integrable (fun z => extra a (w,z) σ) (akMarksLaw d L).toMeasure ∧
      (∫ z, extra a (w,z) σ ∂(akMarksLaw d L).toMeasure) = Real.exp (akV a / 2)

end Parisi
