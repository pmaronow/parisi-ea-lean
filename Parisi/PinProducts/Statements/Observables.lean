module
public import Parisi.PinProducts.Statements.Base
public import Parisi.Core.Interface

@[expose] public section
noncomputable section
open MeasureTheory
open scoped Classical
namespace Parisi
open Spatial
namespace PP

variable {d : Dim} {L : Side} {k : ℕ}

def chars (T : Fin k → Finset (Torus d L)) (last : Finset (Torus d L)) : Test d L :=
  fun σ => character last (σ k) * ∏ l, character (T l) (σ l.val)

def tupleMass (last : Finset (Torus d L)) (σ : Fin k → Spin (Torus d L))
    (g : Law (Spin (Torus d L))) : ℝ :=
  avg g last * ∏ l, mass g (σ l)

def means (T : Fin k → Finset (Torus d L)) (last : Finset (Torus d L))
    (g : Law (Spin (Torus d L))) : ℝ :=
  avg g last * ∏ l, avg g (T l)

end PP

def PPCharStatement : Prop :=
  ∀ (d : Dim) (L : Side) (T : Finset (Torus d L)) (σ : Spin (Torus d L)),
    |character T σ| = 1 ∧ ∀ B, |PP.test B T σ| ≤ 1

def PPAverageStatement : Prop :=
  ∀ (d : Dim) (L : Side) (T : Finset (Torus d L)),
    (∀ σ, |character T σ| = 1) →
    Measurable (fun g => PP.avg g T) ∧
    ∀ g : Law (Spin (Torus d L)), |PP.avg g T| ≤ 1 ∧
      (∫ σ, character T σ ∂g.toMeasure) = PP.avg g T

def PPAtomBoundsStatement : Prop :=
  ∀ (d : Dim) (L : Side) (last : Finset (Torus d L)),
    Measurable (fun g => PP.avg g last) → (∀ g, |PP.avg g last| ≤ 1) →
    ∀ (j : ℕ) (σ : Fin j → Spin (Torus d L)),
      Measurable (PP.tupleMass last σ) ∧ ∀ g, |PP.tupleMass last σ g| ≤ 1

def PPCharTestStatement : Prop :=
  ∀ (d : Dim) (L : Side) (k : ℕ) (T : Fin k → Finset (Torus d L)) (last : Finset (Torus d L)),
    (∀ A : Finset (Torus d L), ∀ σ, |character A σ| = 1) →
    let F : DisorderTest d L := fun _ => PP.chars T last
    Measurable (Function.uncurry F) ∧ (∀ z, First (k+1) (F z)) ∧
      envelope (k+1) F = fun _ => 1

def PPReplicaEvalStatement : Prop :=
  ∀ (d : Dim) (L : Side) (k : ℕ) (T : Fin k → Finset (Torus d L)) (last : Finset (Torus d L))
    (g : Law (Spin (Torus d L))),
    ((replicas g).map (fun σ => sampleAt σ (fun l : Fin (k+1) => l.val))).toMeasure =
      Measure.pi (fun _ : Fin (k+1) => g.toMeasure) →
    (∀ A : Finset (Torus d L), (∫ σ, character A σ ∂g.toMeasure) = PP.avg g A) →
    Integrable (PP.chars T last) (replicas g).toMeasure ∧
      (∫ σ, PP.chars T last σ ∂(replicas g).toMeasure) = PP.means T last g

def PPReplicaStatement : Prop :=
  ∀ (p : Parameters) (i : System) (d : Dim) (L : Side) (B : Finset (Torus d L))
    (k : ℕ) (T : Fin k → Finset (Torus d L)) (last : Finset (Torus d L)),
    samples p i B B (fun _ => PP.chars T last) =
      ∫ e, PP.means T last (PP.G p i B e) ∂ambient d L

def PPAtomSumStatement : Prop :=
  ∀ (d : Dim) (L : Side) (k : ℕ) (T : Fin k → Finset (Torus d L)) (last : Finset (Torus d L))
    (g : Law (Spin (Torus d L))),
    (∑ σ : Fin k → Spin (Torus d L), (∏ l, character (T l) (σ l)) * PP.tupleMass last σ g) =
      PP.means T last g

def PPObservablesStatement : Prop :=
  PPReplicaStatement ∧
  (∀ (d : Dim) (L : Side) (last : Finset (Torus d L)) (j : ℕ) (σ : Fin j → Spin (Torus d L)),
    Measurable (PP.tupleMass last σ) ∧ ∀ g, |PP.tupleMass last σ g| ≤ 1) ∧
  ∀ (d : Dim) (L : Side) (k : ℕ) (T : Fin k → Finset (Torus d L)) (last : Finset (Torus d L)),
    let F : DisorderTest d L := fun _ => PP.chars T last
    Measurable (Function.uncurry F) ∧ (∀ z, First (k+1) (F z)) ∧
      envelope (k+1) F = fun _ => 1

end Parisi
