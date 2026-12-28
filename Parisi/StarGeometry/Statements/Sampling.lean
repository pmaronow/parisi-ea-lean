module
public import Parisi.Core.Interface
public import Parisi.Spatial.Transfer

@[expose] public section
noncomputable section
open MeasureTheory
namespace Parisi
open Spatial Contracts

variable {d : Dim} {L : Side}

def sgPinned (B : Finset (Torus d L)) (σ : Config d L) : Prop :=
  σ 0 ∈ pinEvent B ∧ σ 1 ∈ pinEvent B

def sgLaw (p : Parameters) (i : System) (B : Finset (Torus d L)) (ω : Env d L) :
    Law (Config d L) :=
  replicas ((auxSpin p (torusK d L) (amp d L i ∅)).conditionPlus B ω)

def sgIntegrals (p : Parameters) (i : System) (B : Finset (Torus d L)) (F : Test d L) : Prop :=
  Measurable F ∧ (∀ ω, Integrable F (sgLaw p i B ω).toMeasure) ∧
    Measurable (fun ω => ∫ σ, F σ ∂(sgLaw p i B ω).toMeasure) ∧
    Integrable (fun ω => ∫ σ, F σ ∂(sgLaw p i B ω).toMeasure) (ambient d L)

def sgKernelIntegralStatement : Prop :=
  ∀ (X Y : Type) [MeasurableSpace X] [MeasurableSpace Y] (G : X → Law Y) (f : X → Y → ℝ),
    Measurable G → Measurable (Function.uncurry f) →
    Measurable (fun x => ∫ y, f x y ∂(G x).toMeasure)

def sgMarksStatement : Prop :=
  ∀ (d : Dim) (L : Side) (a : Vec d L) (s : Spin (Torus d L)),
    Measurable (Function.uncurry (fun (τ : Tree d L) (α : Leaves d) =>
      Real.exp (twist a (leafField τ α) s)))

def sgExtraStatement : Prop :=
  ∀ (d : Dim) (L : Side) (a : Vec d L) (s : Spin (Torus d L)),
    Measurable (fun τ => extra a τ s)

def sgEnergyStatement : Prop :=
  ∀ (p : Parameters) (d : Dim) (L : Side) (a : Vec d L) (s : Spin (Torus d L)),
    Measurable (fun τ => extra a τ s) →
    Measurable (fun ω => (auxSpin p (torusK d L) a).hamiltonian ω s)

def sgGibbsMeasStatement : Prop :=
  ∀ (V Ω : Type) [Fintype V] [DecidableEq V] [MeasurableSpace Ω]
    (K : SpinKernel V Ω), (∀ s, Measurable (fun ω => K.hamiltonian ω s)) →
    Measurable K.realized

def sgPinPositiveStatement : Prop :=
  ∀ (V Ω : Type) [Fintype V] [DecidableEq V] (K : SpinKernel V Ω)
    (ω : Ω) (B : Finset V), (K.realized ω).toMeasure (pinEvent B) ≠ 0

def sgConditionStatement : Prop :=
  ∀ (V Ω : Type) [Fintype V] [DecidableEq V] [MeasurableSpace Ω]
    (K : SpinKernel V Ω) (B : Finset V), Measurable K.realized →
    (∀ ω, (K.realized ω).toMeasure (pinEvent B) ≠ 0) →
    Measurable (K.conditionPlus B) ∧
    ∀ ω, (K.conditionPlus B ω).toMeasure (pinEvent B) = 1

def sgSupportStatement : Prop :=
  ∀ (d : Dim) (L : Side) (B : Finset (Torus d L)) (G : Law (Spin (Torus d L))),
    G.toMeasure (pinEvent B) = 1 → ∀ᵐ σ ∂(replicas G).toMeasure, sgPinned B σ

def sgSamplingStatement : Prop :=
  ReplicasStatement → ∀ (p : Parameters) (d : Dim) (L : Side) (i : System)
    (B : Finset (Torus d L)), Measurable (sgLaw p i B) ∧
    ∀ ω, ∀ᵐ σ ∂(sgLaw p i B ω).toMeasure, sgPinned B σ

def sgFiniteTestStatement : Prop :=
  ∀ (d : Dim) (L : Side) (n : ℕ) (F : Test d L), First n F →
    Measurable F ∧ ∃ M : ℝ, ∀ σ, |F σ| ≤ M

def sgBoundedStatement : Prop :=
  ∀ (X Y : Type) [MeasurableSpace X] [MeasurableSpace Y] (μ : Measure X)
    [IsProbabilityMeasure μ] (G : X → Law Y) (F : Y → ℝ) (M : ℝ),
    Measurable F → (∀ σ, |F σ| ≤ M) →
    Measurable (fun x => ∫ σ, F σ ∂(G x).toMeasure) →
    (∀ x, Integrable F (G x).toMeasure) ∧
      Integrable (fun x => ∫ σ, F σ ∂(G x).toMeasure) μ

def sgIntegralsStatement : Prop :=
  ReplicasStatement → ∀ (p : Parameters) (d : Dim) (L : Side) (i : System)
    (B : Finset (Torus d L)) (n : ℕ) (F : Test d L), First n F → sgIntegrals p i B F

def sgLinearStatement : Prop :=
  ∀ (p : Parameters) (d : Dim) (L : Side) (i : System) (B : Finset (Torus d L))
    (F : Test d L) (I : Type) (s : Finset I) (c : I → ℝ) (U : I → Test d L),
    (∀ ω, ∀ᵐ σ ∂(sgLaw p i B ω).toMeasure, sgPinned B σ) →
    sgIntegrals p i B F → (∀ t ∈ s, sgIntegrals p i B (U t)) →
    (∀ σ, sgPinned B σ → F σ = ∑ t ∈ s, c t * U t σ) →
    expect p i B F = ∑ t ∈ s, c t * expect p i B (U t)

def sgTriangleStatement : Prop :=
  ∀ (I : Type) (s : Finset I) (c f g : I → ℝ) (A e : ℝ),
    (∑ t ∈ s, |c t|) ≤ A → 0 ≤ e → (∀ t ∈ s, |f t - g t| ≤ e) →
    |(∑ t ∈ s, c t * f t) - ∑ t ∈ s, c t * g t| ≤ A * e

def sgSumStatement : Prop :=
  ReplicasStatement → ∀ (p : Parameters) (d : Dim) (L : Side) (B : Finset (Torus d L))
    (n r : ℕ) (F : Test d L) (I : Type) (s : Finset I) (c : I → ℝ) (U : I → Test d L)
    (A e : ℝ), First n F → (∀ i ∈ s, First r (U i)) →
    (∀ σ, sgPinned B σ → F σ = ∑ i ∈ s, c i * U i σ) →
    (∑ i ∈ s, |c i|) ≤ A → 0 ≤ e →
    (∀ i ∈ s, |expect p .original B (U i) - expect p .auxiliary B (U i)| ≤ e) →
    |expect p .original B F - expect p .auxiliary B F| ≤ A * e

end Parisi
