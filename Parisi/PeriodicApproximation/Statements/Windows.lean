module

public import Parisi.PeriodicApproximation.Statements.Witness
public import Parisi.Main.Data

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology
namespace Parisi
open Contracts Main

def PaTupleTestStatement : Prop :=
  WeakLawsStatement → ReplicasStatement →
  ∀ (V : Type) [Countable V] (k : ℕ) (A : Fin k → Window V) (f : C(Fin k → Arr, ℝ)),
    ∃ H : BoundedContinuousFunction (Law (Spin V)) ℝ,
      (∀ G, H G = jointEvaluation A f G) ∧
      (∀ G : Law (Spin V),
        Integrable (fun σ => f fun i => window (A i) σ) (replicas G).toMeasure) ∧
      ∀ P : Ensemble V, Integrable H P.toMeasure ∧
        (∫ G, H G ∂P.toMeasure) = average P (fun σ => f fun i => window (A i) σ)

def PaFindSideStatement : Prop :=
  GeometryStatement → ∀ (d : Dim) (U : Finset (Lattice d)) (L : ℕ → Side),
    Tendsto L atTop atTop → ∀ (u : ℕ → ℝ) (v : ℝ), Tendsto u atTop (𝓝 v) →
      ∃ n, Set.InjOn (reduceSide (L n)) (U : Set (Lattice d)) ∧
        |u n - v| ≤ 1 / (d.val : ℝ)

def PaSideChoiceStatement : Prop :=
  GeometryStatement → SpinKernelStatement → WeakLawsStatement → ReplicasStatement →
  ∀ (p : Parameters) (d : Dim) (P : Periodic p d) (k : ℕ)
    (A : Fin k → Window (Lattice d)) (f : C(Fin k → Arr, ℝ)),
    ∃ L : Side, Set.InjOn (reduceSide L) (unionOf A : Set (Lattice d)) ∧
      |average (finite p d L) (fun σ => f fun i => window (projectWindow L (A i)) σ) -
        average (infinite P) (fun σ => f fun i => window (A i) σ)| ≤ 1 / (d.val : ℝ)

def PaSqueezeStatement : Prop :=
  ∀ (u v : Dim → ℝ) (c : ℝ), Tendsto u atTop (𝓝 c) →
    (∀ d, |u d - v d| ≤ 1 / (d.val : ℝ)) → Tendsto v atTop (𝓝 c)

def PaDiagonalStatement : Prop :=
  ∀ (k : ℕ) (Λ : Law Arr) (f : C(Fin k → Arr, ℝ)),
    Measurable (fun R : Arr => fun _ : Fin k => R) ∧
      Integrable f (diagLaw k Λ).toMeasure

def PaWindowsStatement : Prop :=
  GeometryStatement → SpinKernelStatement → WeakLawsStatement → ReplicasStatement →
  ∀ (p : Parameters) (Λ : Law Arr), TorusWindows p Λ →
    ∀ {k : ℕ}, 0 < k → ∀ (P : ∀ d, Periodic p d) (A : ∀ d, Fin k → Window (Lattice d)),
      Admissible (fun _ => latticeDist) A →
        jointConvergence (fun d => infinite (P d)) A Λ

end Parisi
