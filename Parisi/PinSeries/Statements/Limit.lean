module
public import Parisi.PinSeries.Statements.Average

@[expose] public section
noncomputable section
open MeasureTheory Filter Set Topology
open scoped Classical
namespace Parisi
open Spatial Contracts
open Local (lin)

variable {d : Dim} {L : Side}

def psFull (p : Parameters) (K : Mat d L) (i : System) : Env d L → PsLaw d L :=
  (auxSpin p K (amp d L i ∅)).realized

def psTrunc (p : Parameters) (K : Mat d L) (i : System) (r : ℕ) : Env d L → PsLaw d L :=
  psCut p K i r ∘ psSplit r

def PsExhaustStatement : Prop :=
  ∀ (d : Dim) (w : Law (Leaves d)) (f : Leaves d → ℝ),
    Integrable f w.toMeasure →
    Tendsto (fun r => ∑ α : PsLeaf d r, w.toMeasure.real {α.val} * f α.val)
      atTop (𝓝 (∫ α, f α ∂w.toMeasure))

def PsNormalizeStatement : Prop :=
  PsExhaustStatement → ∀ (d : Dim) (w : Law (Leaves d)) (f : Leaves d → ℝ),
    Integrable f w.toMeasure →
    Tendsto (fun r => ∑ α : PsLeaf d r, psWeight r w α * f α.val)
      atTop (𝓝 (∫ α, f α ∂w.toMeasure))

def PsMarkDotStatement : Prop :=
  ∀ (d : Dim) (L : Side) (r : ℕ) (i : System) (ω : Env d L) (σ : PsSpin d L)
    (α : PsLeaf d r),
    lin (psMarkRow i (σ,α)) (psProjection r ω.2.2) =
      twist (amp d L i ∅) (leafField ω.2 α.val) σ

def PsRowDotStatement : Prop :=
  PsMarkDotStatement → ∀ (p : Parameters) (d : Dim) (L : Side) (r : ℕ)
    (K : Mat d L) (i : System) (ω : Env d L) (σ : PsSpin d L) (α : PsLeaf d r),
    lin (psRows p K i r (σ,α)) (psDraw r ω) =
      profileEnergy p K ω.1 σ + twist (amp d L i ∅) (leafField ω.2 α.val) σ

def PsHamiltonianLimitStatement : Prop :=
  ∀ (p : Parameters) (d : Dim) (L : Side) (K : Mat d L) (i : System),
    ∀ᵐ ω ∂ambient d L, ∀ σ : PsSpin d L,
      Tendsto (fun r => psH (psRows p K i r) (psWeight r ω.2.1) (psDraw r ω) σ)
        atTop (𝓝 ((auxSpin p K (amp d L i ∅)).hamiltonian ω σ))

def PsHamiltonianRuleStatement : Prop :=
  AuxKernelStatement → PsExhaustStatement → PsNormalizeStatement →
    PsMarkDotStatement → PsRowDotStatement → PsHamiltonianLimitStatement

def psAtomLimit (G : ℕ → PsLaw d L) (H : PsLaw d L) : Prop :=
  ∀ σ : PsSpin d L, Tendsto (fun r => (G r).toMeasure.real {σ}) atTop
    (𝓝 (H.toMeasure.real {σ}))

def PsSpinLimitStatement : Prop :=
  SpinKernelStatement →
    ∀ (d : Dim) (L : Side) (H : ℕ → PsSpin d L → ℝ) (h : PsSpin d L → ℝ),
      (∀ σ, Tendsto (fun r => H r σ) atTop (𝓝 (h σ))) →
      psAtomLimit (fun r => boltzmann (H r)) (boltzmann h)

def PsConditionalLimitStatement : Prop :=
  ∀ (d : Dim) (L : Side) (G : ℕ → PsLaw d L) (H : PsLaw d L)
    (B : Finset (Torus d L)), psAtomLimit G H → 0 < H.toMeasure.real (pinEvent B) →
    Tendsto (fun r => (G r).toMeasure.real (pinEvent B)) atTop (𝓝 (H.toMeasure.real (pinEvent B))) ∧
    psAtomLimit (fun r => pinned (G r) B) (pinned H B)

def PsEvalLimitStatement : Prop :=
  PsTupleStatement → ∀ (d : Dim) (L : Side) (G : ℕ → PsLaw d L) (H : PsLaw d L),
    psAtomLimit G H → ∀ (n : ℕ) (U : Test d L), First n U →
      Tendsto (fun r => psEval (G r) U) atTop (𝓝 (psEval H U))

def PsFatouStatement : Prop :=
  ∀ (X : Type) [MeasurableSpace X] (μ : Measure X) (f : ℕ → X → ℝ) (g : X → ℝ)
    (a : ℕ → ℝ) (b : ℝ), (∀ r, Integrable (f r) μ) → (∀ r x, 0 ≤ f r x) →
    (∀ᵐ x ∂μ, Tendsto (fun r => f r x) atTop (𝓝 (g x))) →
    (∀ r, (∫ x, f r x ∂μ) ≤ a r) → Tendsto a atTop (𝓝 b) →
      Integrable g μ ∧ (∫ x, g x ∂μ) ≤ b

def PsMeanLimitStatement : Prop :=
  PsTestStatement → PsTupleStatement → PsEvalLimitStatement →
    ∀ (X : Type) [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
      (d : Dim) (L : Side) (G : ℕ → X → PsLaw d L) (H : X → PsLaw d L)
      (n : ℕ) (U : Test d L), First n U →
      (∀ r, Integrable (fun x => psEval (G r x) U) μ) →
      (∀ᵐ x ∂μ, psAtomLimit (fun r => G r x) (H x)) →
        Integrable (fun x => psEval (H x) U) μ ∧
        Tendsto (fun r => ∫ x, psEval (G r x) U ∂μ) atTop (𝓝 (∫ x, psEval (H x) U ∂μ))

def PsPassStatement : Prop :=
  ∀ (X : Type) [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    (d : Dim) (L : Side) (G : ℕ → X → PsLaw d L) (H : X → PsLaw d L)
    (C : ℝ) (B : Finset (Torus d L)) (n : ℕ) (U : Test d L), First n U →
    (∀ σ, 0 ≤ U σ) → (∀ x, 0 < (H x).toMeasure.real (pinEvent B)) →
    (∀ᵐ x ∂μ, psAtomLimit (fun r => G r x) (H x)) →
    (∀ r, psBounds μ (G r) C B n U) → psBounds μ H C B n U

def PsPassRuleStatement : Prop :=
  PsTestStatement → PsTupleStatement → PsConditionalLimitStatement → PsEvalLimitStatement →
    PsFatouStatement → PsMeanLimitStatement → PsPassStatement

def PsFullStatement : Prop :=
  ∀ (p : Parameters) (d : Dim) (L : Side) (K : Mat d L),
    ValidProfile K → (∀ x, (∑ y, K x y) = 1) →
    ∀ (i : System) (B : Finset (Torus d L)) (n : ℕ) (U : Test d L),
    First n U → (∀ σ, 0 ≤ U σ) →
      psBounds (ambient d L) (psFull p K i) (psC p) B n U

end Parisi
