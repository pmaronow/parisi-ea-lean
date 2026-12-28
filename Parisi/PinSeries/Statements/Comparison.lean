module
public import Parisi.PinSeries.Statements.Finite
public import Parisi.PinSeries.Statements.Expansion

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped Classical
namespace Parisi
open Spatial Contracts Local

variable {d : Dim} {L : Side} {I : Type} [DecidableEq I] {Ω : Type} [MeasurableSpace Ω]

def psC (p : Parameters) : ℝ := 40 * (p.t + p.γ + 1) + 1
def psD (p : Parameters) (b : ℕ) : ℝ := b * (p.t + p.γ + 1)

def psBounds (μ : Measure Ω) (G : Ω → PsLaw d L) (C : ℝ)
    (B : Finset (Torus d L)) (n : ℕ) (U : Test d L) : Prop :=
  let f := fun z => psEval (G z) U
  let h := fun z => psEval (pinned (G z) B) U
  Integrable f μ ∧ Integrable h μ ∧
    (∀ q : ℝ, 0 ≤ q → Integrable (fun z => psRead B q U (G z)) μ ∧
      (∫ z, psRead B q U (G z) ∂μ) ≤ pinCost C B.card n q * ∫ z, f z ∂μ) ∧
    (eligible n U B →
      (pinCost C B.card n 0)⁻¹ * (∫ z, f z ∂μ) ≤ (∫ z, h z ∂μ) ∧
      (∫ z, h z ∂μ) ≤ pinCost C B.card n 0 * ∫ z, f z ∂μ)

def psInitial (M : Finset I) (G : (I → ℝ) → PsLaw d L) (B : Finset (Torus d L)) : Prop :=
  ∀ z, let H := G (heatPoint (psStart M) 1 0 z)
       H.toMeasure.real (pinEvent B) = ((2:ℝ)^B.card)⁻¹ ∧
       ∀ (n : ℕ) (U : Test d L), eligible n U B → psEval (pinned H B) U = psEval H U

def PsCostStatement : Prop :=
  ∀ (p : Parameters) (b n : ℕ) (q : ℝ), 0 ≤ q →
    let D := psD p b
    Real.exp (psFactor n q D) * Real.rpow (((2:ℝ)^b)⁻¹) (-q) *
      Real.exp (psFactor n 0 D) ≤ pinCost (psC p) b n q

def PsOrdinaryStatement : Prop :=
  ∀ (d : Dim) (L : Side) (I : Type) [Fintype I] [DecidableEq I]
    (G : (I → ℝ) → PsLaw d L) (M : Finset I) (B : Finset (Torus d L))
    (D : ℝ) (n : ℕ) (U : Test d L),
    (∀ z, 0 < (G z).toMeasure.real (pinEvent B)) →
    (∀ (V : Test d L), First n V → (∀ σ, 0 ≤ V σ) → ∀ q : ℝ, 0 ≤ q →
      psCompare (iid I).toMeasure (fun z => psRead B q V (G z)) M (psFactor n q D)) →
    First n U → (∀ σ, 0 ≤ U σ) →
    psCompare (iid I).toMeasure (fun z => psEval (G z) U) M (psFactor n 0 D) ∧
    psCompare (iid I).toMeasure (fun z => psEval (pinned (G z) B) U) M (psFactor n 0 D)

def PsOrdinaryRuleStatement : Prop :=
  PsEPinnedStatement → PsSupportStatement → PsOrdinaryStatement

def PsInverseReturnStatement : Prop :=
  PsCostStatement →
    ∀ (p : Parameters) (d : Dim) (L : Side) (I : Type) [Fintype I] [DecidableEq I]
      (G : (I → ℝ) → PsLaw d L) (M : Finset I) (B : Finset (Torus d L))
      (n : ℕ) (U : Test d L), (∀ σ, 0 ≤ U σ) → psInitial M G B →
      let μ := (iid I).toMeasure
      let D := psD p B.card
      psCompare μ (fun z => psEval (G z) U) M (psFactor n 0 D) →
      ∀ q : ℝ, 0 ≤ q →
        psCompare μ (fun z => psRead B q U (G z)) M (psFactor n q D) →
          (∫ z, psRead B q U (G z) ∂μ) ≤ pinCost (psC p) B.card n q * ∫ z, psEval (G z) U ∂μ

def PsExteriorReturnStatement : Prop :=
  PsCostStatement →
    ∀ (p : Parameters) (d : Dim) (L : Side) (I : Type) [Fintype I] [DecidableEq I]
      (G : (I → ℝ) → PsLaw d L) (M : Finset I) (B : Finset (Torus d L))
      (n : ℕ) (U : Test d L), eligible n U B → psInitial M G B →
      let μ := (iid I).toMeasure
      let f := fun z => psEval (G z) U
      let h := fun z => psEval (pinned (G z) B) U
      let c := psFactor n 0 (psD p B.card)
      psCompare μ f M c → psCompare μ h M c →
        (pinCost (psC p) B.card n 0)⁻¹ * (∫ z, f z ∂μ) ≤ (∫ z, h z ∂μ) ∧
        (∫ z, h z ∂μ) ≤ pinCost (psC p) B.card n 0 * ∫ z, f z ∂μ

def PsFiniteComparisonStatement : Prop :=
  ∀ (p : Parameters) (d : Dim) (L : Side) (I J : Type)
    [Fintype I] [DecidableEq I] [Fintype J]
    (A : PsRows d L I J) (w : J → ℝ) (B : Finset (Torus d L)) (M : Finset I),
    psBase w → (∀ h, psEnergy M (A h) ≤ psD p B.card) → psExteriorRows A M B →
    ∀ (n : ℕ) (U : Test d L), First n U → (∀ σ, 0 ≤ U σ) →
      psBounds (iid I).toMeasure (psG A w) (psC p) B n U

end Parisi
