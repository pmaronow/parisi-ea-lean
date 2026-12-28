module

public import Parisi.Core.Interface

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
namespace Parisi
open Contracts

def paRepeat {d : Dim} (L : Side) (s : Spin (Torus d L)) : Spin (Lattice d) :=
  s ∘ reduceSide L

def paRepeatAll {d : Dim} (L : Side) (s : ℕ → Spin (Torus d L)) : ℕ → Spin (Lattice d) :=
  fun i => paRepeat L (s i)

def PaWindowImageStatement : Prop :=
  ∀ (d : Dim) (L : Side) (k : ℕ) (A : Fin k → Window (Lattice d)),
    Set.InjOn (reduceSide L) (unionOf A : Set (Lattice d)) →
    ∀ i, (projectWindow L (A i)).val.card = (A i).val.card ∧
      ∀ σ : ℕ → Spin (Torus d L),
        window (A i) (paRepeatAll L σ) = window (projectWindow L (A i)) σ

def PaReplicaMapStatement : Prop :=
  ∀ (d : Dim) (L : Side),
    Measurable (paRepeat (d := d) L) ∧ Measurable (paRepeatAll (d := d) L) ∧
    ∀ G : Law (Spin (Torus d L)),
      (replicas (G.map (paRepeat L))).toMeasure =
        (replicas G).toMeasure.map (paRepeatAll L)

def PaWindowIntegralStatement : Prop :=
  ReplicasStatement →
  ∀ (d : Dim) (L : Side) (k : ℕ) (A : Fin k → Window (Lattice d))
    (B : Fin k → Window (Torus d L)) (G : Law (Spin (Torus d L))),
    Measurable (paRepeatAll (d := d) L) →
    (replicas (G.map (paRepeat L))).toMeasure =
      (replicas G).toMeasure.map (paRepeatAll L) →
    (∀ i σ, window (A i) (paRepeatAll L σ) = window (B i) σ) →
    ∀ f : C(Fin k → Arr, ℝ),
      Integrable (fun σ => f (fun i => window (A i) σ))
        (replicas (G.map (paRepeat L))).toMeasure ∧
      Integrable (fun σ => f (fun i => window (B i) σ)) (replicas G).toMeasure ∧
      jointEvaluation A f (G.map (paRepeat L)) = jointEvaluation B f G

def PaWindowLiftStatement : Prop :=
  ReplicasStatement →
  ∀ (d : Dim) (L : Side) (k : ℕ) (A : Fin k → Window (Lattice d)),
    Set.InjOn (reduceSide L) (unionOf A : Set (Lattice d)) →
    (∀ i, (projectWindow L (A i)).val.card = (A i).val.card) ∧
    ∀ (f : C(Fin k → Arr, ℝ)) (G : Law (Spin (Torus d L))),
      jointEvaluation A f (G.map (paRepeat L)) =
        jointEvaluation (fun i => projectWindow L (A i)) f G

def PaImageSizesStatement : Prop :=
  GeometryStatement →
  ∀ (k : ℕ) (A : ∀ d, Fin k → Window (Lattice d)) (L : Dim → Side),
    Admissible (fun _ => latticeDist) A →
    (∀ d i, (projectWindow (L d) (A d i)).val.card = (A d i).val.card) →
    Admissible (fun _ => torusDist) (fun d i => projectWindow (L d) (A d i))

def PaAdmissibleStatement : Prop :=
  GeometryStatement →
  ∀ (k : ℕ) (A : ∀ d, Fin k → Window (Lattice d)) (L : Dim → Side),
    Admissible (fun _ => latticeDist) A →
    (∀ d, Set.InjOn (reduceSide (L d)) (unionOf (A d) : Set (Lattice d))) →
    Admissible (fun _ => torusDist) (fun d i => projectWindow (L d) (A d i))

end Parisi
