module
public import Parisi.Core.Base

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal
namespace Parisi

variable {X V : Type} {d : Dim} {L : Side} {k : ℕ}

def UniformLimit {I : Dim → Type} (r : ∀ d, I d → ℝ) (b : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ d in atTop, ∀ i : I d, |r d i - b| ≤ ε

def UniformTests {I : Dim → Type} {X : Type} [TopologicalSpace X] [MeasurableSpace X]
    (P : ∀ d, I d → Law X) (Q : Law X) : Prop :=
  ∀ f : C(X, ℝ), UniformLimit (fun d i => ∫ x, f x ∂(P d i).toMeasure)
    (∫ x, f x ∂Q.toMeasure)

def WeakTests [TopologicalSpace X] [MeasurableSpace X] (P : Dim → Law X) (Q : Law X) :
    Prop := ∀ f : C(X, ℝ),
  Tendsto (fun d => ∫ x, f x ∂(P d).toMeasure) atTop (𝓝 (∫ x, f x ∂Q.toMeasure))

def TestBlocks {C : ℝ} (P : Dim → Law (Fin k → Overlaps C)) (Q : Law (Fin k → Overlaps C)) :
    Prop := ∀ n (f : C(Fin k → Block C n, ℝ)),
  Tendsto (fun d => ∫ R, f (fun j => block n (R j)) ∂(P d).toMeasure)
    atTop (𝓝 (∫ R, f (fun j => block n (R j)) ∂Q.toMeasure))

def evalProduct {n : ℕ} (j : Fin n → Fin k) (f : Fin n → C(Signed, ℝ))
    (Q : Fin k → Law Signed) : ℝ :=
  ∏ m, ∫ x, f m x ∂(Q (j m)).toMeasure

def TestMoments (P : Dim → Law (Fin k → Law Signed)) (Q : Law (Fin k → Law Signed)) :
    Prop := ∀ n (j : Fin n → Fin k) (f : Fin n → C(Signed, ℝ)),
  Tendsto (fun d => ∫ M, evalProduct j f M ∂(P d).toMeasure)
    atTop (𝓝 (∫ M, evalProduct j f M ∂Q.toMeasure))

def smallSides (d : Dim) (a : ℝ) := {L : Side // (L.val : ℝ) ≤ scale d a}

def sampleAt {n : ℕ} (σ : ℕ → X) (e : Fin n → ℕ) : Fin n → X :=
  fun i => σ (e i)

def replicaEval [MeasurableSpace X] (G : Law X) {n : ℕ} (e : Fin n → ℕ)
    (f : (Fin n → X) → ℝ) : ℝ :=
  ∫ σ, f (sampleAt σ e) ∂(replicas G).toMeasure

def cylinder (A : Finset V) (s : Spin A) : Set (Spin V) :=
  {σ | ∀ i : A, σ i = s i}

def finiteSpinTest [DecidableEq V] (A : Finset V) (n : ℕ) (f : (Fin n → Spin A) → ℝ)
    (G : Law (Spin V)) : ℝ :=
  ∑ σ : Fin n → Spin A, f σ * ∏ i, G.toMeasure.real (cylinder A (σ i))

def projectWindow (L : Side) (A : Window (Lattice d)) : Window (Torus d L) :=
  ⟨A.val.image (reduceSide L), A.property.image _⟩

def unionOf [DecidableEq V] (A : Fin k → Window V) : Finset V :=
  Finset.univ.biUnion (fun j => (A j).val)

def shortSteps (D : V → V → ℕ) (x y : V) (n : ℕ) : Prop :=
  ∃ z : ℕ → V, z 0 = x ∧ z n = y ∧ ∀ i < n, D (z i) (z (i+1)) = 1

def GraphDistance (D : V → V → ℕ) : Prop :=
  (∀ x y, D x y = 0 ↔ x = y) ∧ (∀ x y, D x y = D y x) ∧
  (∀ x y z, D x z ≤ D x y + D y z) ∧ ∀ x y, shortSteps D x y (D x y)

def permuteAxes (π : Equiv.Perm (Axis d)) (b : Axis d → Bool) (x : Torus d L) : Torus d L :=
  fun i => if b i then -(x (π i)) else x (π i)

def fullSpinSupport (G : Law (Spin V)) : Prop :=
  ∀ σ, 0 < G.toMeasure {σ}

def joinFixed [DecidableEq V] (B : Finset V) (s : Spin B) (τ : Spin {x // x ∉ B}) : Spin V :=
  fun x => if h : x ∈ B then s ⟨x,h⟩ else τ ⟨x,h⟩

def jointEvaluation (A : Fin k → Window V) (f : C(Fin k → Arr, ℝ))
    (G : Law (Spin V)) : ℝ :=
  ∫ σ, f (fun i => window (A i) σ) ∂(replicas G).toMeasure

def windowJoint (A : Fin k → Window V) (P : Ensemble V) : Measure (Fin k → Arr) :=
  P.toMeasure.bind fun G => (replicas G).toMeasure.map fun σ i => window (A i) σ

def conditionalJoint (A : Fin k → Window V) (P : Ensemble V) : Law (Fin k → Law Signed) :=
  P.map fun G i => conditional (A i) G

end Parisi
