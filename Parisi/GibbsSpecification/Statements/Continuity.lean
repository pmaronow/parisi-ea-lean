module
public import Parisi.Main.Data

@[expose] public section
noncomputable section
open MeasureTheory Filter Set Topology
namespace Parisi
open Main

variable {d : Dim}

def gsPatch (A : Finset (Lattice d)) : Finset (Lattice d) :=
  A ∪ A.biUnion fun x => Finset.univ.biUnion fun i : Axis d => {x + axis i, x - axis i}

def gsFill (S : Finset (Lattice d)) (b : Spin S) : Spin (Lattice d) :=
  fun x => if h : x ∈ S then b ⟨x,h⟩ else true

def GSCylinderStatement : Prop :=
  ∀ (d : Dim) (B : Finset (Lattice d)) (t : Spin B), IsClopen (cylinder B t)

def GSClopenMassStatement : Prop :=
  ∀ (d : Dim) (D : Set (Spin (Lattice d))), IsClopen D →
    Continuous (fun G : Law (Spin (Lattice d)) => G.toMeasure.real D)

def GSEnergyContinuousStatement : Prop :=
  ∀ (p : Parameters) (d : Dim) (A : Finset (Lattice d)),
    Continuous (fun q : Disorder d (Lattice d) × Spin (Lattice d) => localEnergy p q.1 A q.2)

def GSWeightsStatement : Prop :=
  GSEnergyContinuousStatement →
  ∀ (p : Parameters) (d : Dim) (A : Finset (Lattice d)) (s : Spin A),
    Continuous (fun q : Disorder d (Lattice d) × Spin (Lattice d) =>
      specification p q.1 A q.2 s) ∧
    ∀ ω σ, specification p ω A σ s ∈ Icc (0 : ℝ) 1

def GSPatchStatement : Prop :=
  ∀ (p : Parameters) (d : Dim) (A : Finset (Lattice d)) (s : Spin A)
    (ω : Disorder d (Lattice d)) (σ τ : Spin (Lattice d)),
    (∀ x ∈ gsPatch A, σ x = τ x) → specification p ω A σ s = specification p ω A τ s

def GSAtomIntegralStatement : Prop :=
  GSCylinderStatement →
  ∀ (d : Dim) (S : Finset (Lattice d)) (f : Spin (Lattice d) → ℝ),
    (∀ σ τ, (∀ x ∈ S, σ x = τ x) → f σ = f τ) →
    ∀ (G : Law (Spin (Lattice d))) (D : Set (Spin (Lattice d))), MeasurableSet D →
      (∫ σ in D, f σ ∂G.toMeasure) =
        ∑ b : Spin S, f (gsFill S b) * G.toMeasure.real (D ∩ cylinder S b)

def GSRegularStatement : Prop :=
  ∀ (p : Parameters) (d : Dim) (A : Finset (Lattice d)) (s : Spin A)
    (ω : Disorder d (Lattice d)) (G : Law (Spin (Lattice d))),
    Measurable (fun σ => specification p ω A σ s) ∧
    Integrable (fun σ => specification p ω A σ s) G.toMeasure ∧
    ∀ D : Set (Spin (Lattice d)), |DLRResidual p A s D (ω,G)| ≤ 1

def GSRegularBoundStatement : Prop :=
  GSEnergyContinuousStatement → GSWeightsStatement → GSRegularStatement

def GSContinuousStatement : Prop :=
  ∀ (p : Parameters) (d : Dim) (A B : Finset (Lattice d)) (s : Spin A) (t : Spin B),
    Continuous (DLRResidual p A s (cylinder B t))

def GSAnalyticStatement : Prop :=
  GSCylinderStatement ∧ GSContinuousStatement ∧ GSRegularStatement

end Parisi
