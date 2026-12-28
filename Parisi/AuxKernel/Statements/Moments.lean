module
public import Parisi.AuxKernel.Statements.Cuts

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal NNReal
namespace Parisi
open Cascade Spatial Contracts

variable {d : Dim} {L : Side}

def akZ (p : Parameters) (K : Mat d L) (a : Vec d L) (w : Law (Leaves d))
    (ν : Law (Spin (Torus d L))) (z : AKGauss d L) : ℝ :=
  ∫ s, Real.exp (akH p K a w (z,s)) ∂ν.toMeasure.prod w.toMeasure

def akAllowed (B : Finset (Torus d L)) : Finset (Spin (Torus d L)) :=
  open scoped Classical in Finset.univ.filter (fun σ => σ ∈ pinEvent B)

def akRef (B : Finset (Torus d L)) : Law (Spin (Torus d L)) :=
  pinned (boltzmann (fun _ => 0)) B

def akPinZ (p : Parameters) (K : Mat d L) (a : Vec d L) (w : Law (Leaves d))
    (B : Finset (Torus d L)) (z : AKGauss d L) : ℝ :=
  ∑ σ ∈ akAllowed B, Real.exp ((auxSpin p K a).hamiltonian (z.1,w,z.2) σ)

def akBound (V q : ℝ) : ℝ := 1 + Real.exp ((⌈|q|⌉₊ : ℝ)^2 * V / 2)

def AKBoundedMoment {X : Type} [MeasurableSpace X] (μ : Measure X) (Z : X → ℝ)
    (q C : ℝ) : Prop :=
  Integrable (fun z => Real.rpow (Z z) q) μ ∧ (∫ z, Real.rpow (Z z) q ∂μ) ≤ C

def AKVarianceCapStatement : Prop :=
  ∀ (p : Parameters) (d : Dim) (L : Side), 0 < delta d →
    ∀ (K : Mat d L) (a : Vec d L) (A : ℝ), sizeSq a ≤ A →
      (akVar p K a : ℝ) ≤ Local.sqNorm (amplitudes p K) + depth d * delta d * A

def AKProductExpStatement : Prop :=
  ∀ (p : Parameters) (d : Dim) (L : Side) (K : Mat d L) (a : Vec d L) (w : Law (Leaves d))
    (ν : Law (Spin (Torus d L))) (z : AKGauss d L), AKLeafGood a (w,z.2) →
    Integrable (fun s => Real.exp (akH p K a w (z,s))) (ν.toMeasure.prod w.toMeasure) ∧
    akZ p K a w ν z = ∑ σ, ν.toMeasure.real {σ} *
      Real.exp ((auxSpin p K a).hamiltonian (z.1,w,z.2) σ)

open scoped Classical in
def AKReferenceStatement : Prop :=
  ∀ (d : Dim) (L : Side) (B : Finset (Torus d L)),
    (∀ σ : Spin (Torus d L), (akRef B).toMeasure.real {σ} =
      (if σ ∈ pinEvent B then Real.exp 0 else 0) /
        (∑ s : Spin (Torus d L), if s ∈ pinEvent B then Real.exp 0 else 0)) →
    0 < (akAllowed B).card ∧ ∀ H : Spin (Torus d L) → ℝ,
      Real.exp (H (fun _ => true)) ≤ ∑ σ ∈ akAllowed B, Real.exp (H σ) ∧
      (∑ σ ∈ akAllowed B, Real.exp (H σ)) =
        (akAllowed B).card * ∑ σ, (akRef B).toMeasure.real {σ} * Real.exp (H σ)

def AKReferenceLawStatement : Prop :=
  ∀ (p : Parameters) (d : Dim) (L : Side) (K : Mat d L) (a : Vec d L) (w : Law (Leaves d))
    (B : Finset (Torus d L)), 0 < (akAllowed B).card ∧
      (∀ z : AKGauss d L, Real.exp ((auxSpin p K a).hamiltonian (z.1,w,z.2) (fun _ => true)) ≤
        akPinZ p K a w B z) ∧
      ∀ᵐ z ∂akGaussLaw d L, akPinZ p K a w B z =
        (akAllowed B).card * akZ p K a w (akRef B) z

def AKZGoodStatement : Prop :=
  ∀ (p : Parameters) (d : Dim) (L : Side) (K : Mat d L) (a : Vec d L) (w : Law (Leaves d))
    (ν : Law (Spin (Torus d L))),
    Measurable (akZ p K a w ν) ∧ ∀ᵐ z ∂akGaussLaw d L,
      Integrable (fun s => Real.exp (akH p K a w (z,s))) (ν.toMeasure.prod w.toMeasure) ∧
      0 < akZ p K a w ν z

def AKRoundStatement : Prop :=
  ∀ (x q : ℝ), 0 < x →
    Real.rpow x q ≤ 1 + (if 0 ≤ q then x ^ ⌈|q|⌉₊ else (x ^ ⌈|q|⌉₊)⁻¹)

def AKLiftStatement : Prop :=
  ∀ (X : Type) [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    (Z : X → ℝ) (q V : ℝ), Measurable Z → (∀ᵐ z ∂μ, 0 < Z z) →
    (∀ x : ℝ, 0 < x →
      Real.rpow x q ≤ 1 + (if 0 ≤ q then x ^ ⌈|q|⌉₊ else (x ^ ⌈|q|⌉₊)⁻¹)) →
    let n := ⌈|q|⌉₊
    let C := Real.exp ((n : ℝ)^2 * V / 2)
    Integrable (fun z => Z z ^ n) μ → Integrable (fun z => (Z z ^ n)⁻¹) μ →
    (∫ z, Z z ^ n ∂μ) ≤ C → (∫ z, (Z z ^ n)⁻¹ ∂μ) ≤ C →
    AKBoundedMoment μ Z q (akBound V q)

def AKRescaleStatement : Prop :=
  ∀ (X : Type) [MeasurableSpace X] (μ : Measure X) (Z Y : X → ℝ) (m q C : ℝ), 0 < m →
    (∀ᵐ z ∂μ, 0 < Z z) → (∀ᵐ z ∂μ, Y z = m * Z z) →
    AKBoundedMoment μ Z q C → AKBoundedMoment μ Y q (Real.rpow m q * C)

def AKRealMomentsStatement : Prop :=
  ∀ (p : Parameters) (d : Dim) (L : Side) (K : Mat d L) (a : Vec d L) (V : ℝ),
    (akVar p K a : ℝ) ≤ V →
    ∀ (q : ℝ) (w : Law (Leaves d)) (ν : Law (Spin (Torus d L))),
      AKBoundedMoment (akGaussLaw d L) (akZ p K a w ν) q (akBound V q)

def AKPinMomentsStatement : Prop :=
  ∀ (p : Parameters) (d : Dim) (L : Side) (K : Mat d L) (A q : ℝ)
    (B : Finset (Torus d L)) (a : Vec d L), sizeSq a ≤ A →
    let V := Local.sqNorm (amplitudes p K) + depth d * delta d * A
    let C := Real.rpow (akAllowed B).card q * akBound V q
    ∀ w : Law (Leaves d), AKBoundedMoment (akGaussLaw d L) (akPinZ p K a w B) q C ∧
      ∀ n, AKBoundedMoment (akGaussLaw d L) (akPinZ p K a (akCut w n) B) q C

end Parisi
