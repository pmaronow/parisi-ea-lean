module
public import Parisi.AuxKernel.Statements.Kernel

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal NNReal
namespace Parisi
open Cascade Spatial Contracts

def akEval {d : Dim} {L : Side} (F : Test d L) (G : Law (Spin (Torus d L))) : ℝ :=
  ∫ σ, F σ ∂(replicas G).toMeasure

def AKCylinderStatement : Prop :=
  ∀ (d : Dim) (L : Side) (n : ℕ) (F : Test d L), First n F →
    Measurable F ∧ ∃ C : ℝ, ∀ σ, |F σ| ≤ C

def AKEvalBoundStatement : Prop :=
  ReplicasStatement → ∀ (d : Dim) (L : Side) (F : Test d L) (C : ℝ),
    Measurable F → (∀ σ, |F σ| ≤ C) →
    Measurable (akEval F) ∧ ∀ G, Integrable F (replicas G).toMeasure ∧ |akEval F G| ≤ C

def AKEvalStatement : Prop :=
  ∀ (d : Dim) (L : Side) (n : ℕ) (F : Test d L), First n F →
    Measurable F ∧ Measurable (akEval F) ∧
      (∀ G, Integrable F (replicas G).toMeasure) ∧ ∃ C, ∀ G, |akEval F G| ≤ C

def AKZeroLawStatement : Prop :=
  SpinKernelStatement → TorusProfileStatement →
  ∀ (p : Parameters) (d : Dim) (L : Side),
    MeasurePreserving ((auxSpin p (torusK d L) (amp d L .original ∅)).conditionPlus ∅)
      (ambient d L) (finite p d L).toMeasure

def AKOriginalStatement : Prop :=
  ∀ (p : Parameters) (d : Dim) (L : Side) (n : ℕ) (F : Test d L), First n F →
    expect p .original ∅ F = average (finite p d L) F

def AKColumnsStatement : Prop :=
  ∀ (V : Type) (π : Equiv.Perm V), ∃ e : Equiv.Perm (Features V),
    (∀ σ j, feature (σ ∘ π) j = feature σ (e j)) ∧
    ∀ (p : Parameters) (K : Profile V), (∀ x y, K (π x) (π y) = K x y) →
      ∀ j, amplitudes p K (e j) = amplitudes p K j

def AKIidPermStatement : Prop :=
  ∀ (I : Type) (π : Equiv.Perm I),
    MeasurePreserving (fun z : I → ℝ => z ∘ π) (iid I).toMeasure (iid I).toMeasure

def akPullTree {d : Dim} {L : Side} (π : Equiv.Perm (Torus d L)) (τ : Tree d L) : Tree d L :=
  (τ.1, fun i β => τ.2 i β ∘ π)

def AKTreePermStatement : Prop :=
  ∀ (d : Dim) (L : Side) (π : Equiv.Perm (Torus d L)),
    MeasurePreserving (fun z : Vec d L => z ∘ π)
      (iid (Torus d L)).toMeasure (iid (Torus d L)).toMeasure →
    MeasurePreserving (akPullTree π) (treeLaw d L) (treeLaw d L)

def AKExtraEquivStatement : Prop :=
  ∀ (d : Dim) (L : Side) (π : Equiv.Perm (Torus d L)) (a : Vec d L)
    (τ : Tree d L) (σ : Spin (Torus d L)),
    extra (a ∘ π) (akPullTree π τ) (σ ∘ π) = extra a τ σ

def AKPhysicalEquivStatement : Prop :=
  ∀ (p : Parameters) (d : Dim) (L : Side) (π : Equiv.Perm (Torus d L)),
    (∀ x y, torusDist (π x) (π y) = torusDist x y) →
    ∃ e : Equiv.Perm (Features (Torus d L)), ∀ z σ,
      profileEnergy p (torusK d L) (z ∘ e) (σ ∘ π) = profileEnergy p (torusK d L) z σ

def AKDataEquivStatement : Prop :=
  ∀ (p : Parameters) (d : Dim) (L : Side) (i : Spatial.System) (π : Equiv.Perm (Torus d L)),
    (∀ x y, torusDist (π x) (π y) = torusDist x y) →
    ∃ R : Env d L → Env d L, MeasurePreserving R (ambient d L) (ambient d L) ∧
      let H := (auxSpin p (torusK d L) (amp d L i ∅)).hamiltonian
      ∀ ω σ, H (R ω) (σ ∘ π) = H ω σ

open scoped Classical in
def AKPinMapStatement : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (π : Equiv.Perm V) (B : Finset V)
    (H H' : Spin V → ℝ), (∀ σ, H' (σ ∘ π) = H σ) →
    (∀ J : Spin V → ℝ, ∀ A : Finset V, ∀ σ : Spin V,
      (pinned (boltzmann J) A).toMeasure.real {σ} =
        (if σ ∈ pinEvent A then Real.exp (J σ) else 0) /
        (∑ s, if s ∈ pinEvent A then Real.exp (J s) else 0)) →
    MeasurePreserving (fun σ => σ ∘ π)
      (pinned (boltzmann H) (B.image π)).toMeasure (pinned (boltzmann H') B).toMeasure

def AKReplicaMapStatement : Prop :=
  ∀ (X : Type) [MeasurableSpace X] (G G' : Law X) (f : X → X),
    MeasurePreserving f G.toMeasure G'.toMeasure →
    MeasurePreserving (fun σ : ℕ → X => f ∘ σ) (replicas G).toMeasure (replicas G').toMeasure

def AKSymmetryStatement : Prop :=
  ∀ (p : Parameters) (d : Dim) (L : Side) (i : Spatial.System) (B : Finset (Torus d L))
    (n : ℕ) (F : Test d L), First n F →
    ∀ π : Equiv.Perm (Torus d L), (∀ x y, torusDist (π x) (π y) = torusDist x y) →
      expect p i (B.image π) (fun σ => F (fun a => σ a ∘ π)) = expect p i B F

end Parisi
