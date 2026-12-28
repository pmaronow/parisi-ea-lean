module
public import Parisi.PinRemoval.Statements.Cut
public import Parisi.Core.Interface
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology
open scoped Classical
namespace Parisi
open Spatial Cascade Contracts

namespace PinRemoval
variable {d : Dim} {L : Side}

def marginal {X A : Type} [Fintype A] (r : X × A → ℝ) (x : X) : ℝ := ∑ a, r (x,a)

def allowed {V : Type} (P : Finset V) (H : Spin V → ℝ) (σ : Spin V) : ℝ :=
  if σ ∈ pinEvent P then Real.exp (H σ) else 0

def fullMass (p : Parameters) (P B : Finset (Torus d L)) (ω : Env d L) : Spin (Torus d L) → ℝ :=
  allowed P ((auxSpin p (torusK d L) (amp d L .auxiliary B)).hamiltonian ω)

def finalValue (p : Parameters) (P B : Finset (Torus d L)) (F : DisorderTest d L)
    (ω : Env d L) : ℝ :=
  ∫ σ, F ω.1 σ ∂(replicas ((auxSpin p (torusK d L) (amp d L .auxiliary B)).conditionPlus
    P ω)).toMeasure

def validTree (B : Finset (Torus d L)) (τ : Tree d L) : Prop :=
  ∀ σ, Integrable (fun a => Real.exp (gain B τ.2 a σ)) τ.1.toMeasure ∧
    0 < extra (amp d L .auxiliary B) τ σ

end PinRemoval
open PinRemoval

def pinRemovalPairSumStatement : Prop :=
  ∀ (X A : Type) [Fintype X] [Fintype A] (r : X × A → ℝ)
    (n : ℕ) (f : (Fin n → X) → ℝ),
    testSum r (fun t : Fin n → X × A => f (fun i => (t i).1)) =
      testSum (marginal r) f

def pinRemovalMarginalStatement : Prop :=
  ∀ (X A : Type) [Fintype X] [Fintype A] (r : X × A → ℝ),
    marginal (normed r) = normed (marginal r)

def pinRemovalSpinSumStatement : Prop :=
  ∀ (p : Parameters) (d : Dim) (L : Side) (P B : Finset (Torus d L))
    (n : ℕ) (F : DisorderTest d L) (ω : Env d L) (S : Finset (Leaves d)),
    cutValue p P B S n F ω =
      testSum (normed (marginal (cutMass p P B S ω))) (fun t => F ω.1 (fill n t))

def pinRemovalBoxStatement : Prop :=
  ∀ (d : Dim) (w : Weights d) (g : Leaves d → ℝ), Integrable g w.toMeasure →
    Tendsto (fun S => ∑ a ∈ box S, w.toMeasure.real {a} * g a) atTop
      (𝓝 (∫ a, g a ∂w.toMeasure))

def pinRemovalFallbackStatement : Prop :=
  ∀ (d : Dim) (w : Weights d) (g : Leaves d → ℝ) (b : ℝ),
    Tendsto (fun S => retained S w) atTop (𝓝 1) →
    Tendsto (fun S => ∑ a ∈ box S, w.toMeasure.real {a} * g a) atTop (𝓝 b) →
    Tendsto (fun S => ∑ a : ↥(box S), cutWeight S w a * g a.val) atTop (𝓝 b)

def pinRemovalSeriesStatement : Prop :=
  ∀ (d : Dim) (w : Weights d) (g : Leaves d → ℝ), Integrable g w.toMeasure →
    Tendsto (fun S => ∑ a : ↥(box S), cutWeight S w a * g a.val) atTop
      (𝓝 (∫ a, g a ∂w.toMeasure))

def pinRemovalNumeratorStatement : Prop :=
  ∀ (p : Parameters) (d : Dim) (L : Side) (P B : Finset (Torus d L))
    (ω : Env d L) (σ : Spin (Torus d L)),
    let b := extra (amp d L .auxiliary B) ω.2 σ
    0 < b →
    Tendsto (fun S => ∑ a : ↥(box S), cutWeight S ω.2.1 a *
      Real.exp (gain B ω.2.2 a.val σ)) atTop (𝓝 b) →
    Tendsto (fun S => marginal (cutMass p P B S ω) σ) atTop (𝓝 (fullMass p P B ω σ))

def pinRemovalRatioStatement : Prop :=
  ∀ (A X : Type) [Fintype X] (r : Finset A → X → ℝ) (b : X → ℝ),
    (∀ x, Tendsto (fun S => r S x) atTop (𝓝 (b x))) → 0 < ∑ x, b x →
    ∀ (n : ℕ) (f : (Fin n → X) → ℝ),
      Tendsto (fun S => testSum (normed (r S)) f) atTop (𝓝 (testSum (normed b) f))

def pinRemovalAtomsStatement : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (H : Spin V → ℝ) (P : Finset V),
    0 < partition H →
    (∀ σ, (boltzmann H).toMeasure.real {σ} = Real.exp (H σ) / partition H) →
    0 < (boltzmann H).toMeasure (pinEvent P) →
    0 < ∑ σ, allowed P H σ ∧
      (fun σ => (pinned (boltzmann H) P).toMeasure.real {σ}) = normed (allowed P H)

def pinRemovalPiStatement : Prop :=
  ∀ (X : Type) [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X]
    (G : Law X) (n : ℕ) (f : (Fin n → X) → ℝ),
    Integrable f (Measure.pi (fun _ : Fin n => G.toMeasure)) ∧
    (∫ t, f t ∂Measure.pi (fun _ : Fin n => G.toMeasure)) =
      testSum (fun x => G.toMeasure.real {x}) f

def pinRemovalFirstStatement : Prop :=
  ∀ (d : Dim) (L : Side) (G : Law (Spin (Torus d L))) (n : ℕ) (f : Test d L),
    First n f →
    ((replicas G).map (fun σ => sampleAt σ (fun i : Fin n => i.val))).toMeasure =
      Measure.pi (fun _ : Fin n => G.toMeasure) →
    Integrable f (replicas G).toMeasure ∧
    (∫ σ, f σ ∂(replicas G).toMeasure) =
      ∫ t, f (fill n t) ∂Measure.pi (fun _ : Fin n => G.toMeasure)

def pinRemovalRealizedStatement : Prop :=
  SpinKernelStatement → ReplicasStatement →
  ∀ (p : Parameters) (d : Dim) (L : Side) (P B : Finset (Torus d L))
    (n : ℕ) (F : DisorderTest d L), (∀ z, First n (F z)) →
    ∀ ω : Env d L, 0 < ∑ σ, fullMass p P B ω σ ∧
      finalValue p P B F ω = testSum (normed (fullMass p P B ω)) (fun t => F ω.1 (fill n t))

def pinRemovalPointwiseStatement : Prop :=
  SpinKernelStatement → ReplicasStatement →
  ∀ (p : Parameters) (d : Dim) (L : Side) (P B : Finset (Torus d L))
    (n : ℕ) (F : DisorderTest d L), (∀ z, First n (F z)) →
    ∀ ω : Env d L, validTree B ω.2 →
      Tendsto (fun S => cutValue p P B S n F ω) atTop (𝓝 (finalValue p P B F ω))

def pinRemovalDctStatement : Prop :=
  ∀ (A X : Type) [Countable A] [MeasurableSpace X] (μ : Measure X)
    (g : Finset A → X → ℝ) (h M : X → ℝ),
    (∀ S, Measurable (g S)) → Integrable M μ → (∀ S x, |g S x| ≤ M x) →
    (∀ᵐ x ∂μ, Tendsto (fun S => g S x) atTop (𝓝 (h x))) →
    Integrable h μ ∧ Tendsto (fun S => ∫ x, g S x ∂μ) atTop (𝓝 (∫ x, h x ∂μ))

def pinRemovalLimitStatement : Prop :=
  SpinKernelStatement → ReplicasStatement →
  ∀ (p : Parameters) (d : Dim) (L : Side) (P B : Finset (Torus d L))
    (n : ℕ) (F : DisorderTest d L), auxFacts p d L →
    Measurable (Function.uncurry F) → (∀ z, First n (F z)) →
    Integrable (envelope n F) (iid (Features (Torus d L))).toMeasure →
    Integrable (finalValue p P B F) (ambient d L) ∧
      Tendsto (fun S => cutMean p P B S n F) atTop (𝓝 (samples p .auxiliary P B F))

def pinRemovalUniformStatement : Prop :=
  HeatStatement → SpinKernelStatement → ReplicasStatement →
  ∀ (p : Parameters) (d : Dim) (L : Side) (P B : Finset (Torus d L))
    (n : ℕ) (F : DisorderTest d L), auxFacts p d L → 1 ≤ n →
    Measurable (Function.uncurry F) → (∀ z, First n (F z)) →
    let μ := (iid (Features (Torus d L))).toMeasure
    Integrable (envelope n F) μ →
      |samples p .auxiliary P ∅ F - samples p .auxiliary P B F| ≤
        cost n B * ∫ z, envelope n F z ∂μ

end Parisi
