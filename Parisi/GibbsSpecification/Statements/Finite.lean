module
public import Parisi.GibbsSpecification.Statements.Continuity
public import Parisi.GibbsSpecification.Statements.Energy
public import Parisi.GibbsSpecification.Statements.Range
public import Parisi.Vendor.Volume.SpinGlassOrder.CutoffLimit

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
namespace Parisi
open Contracts Main

variable {d : Dim}

def gsExterior (A : Finset (Lattice d)) (D : Set (Spin (Lattice d))) : Prop :=
  ∀ σ τ : Spin (Lattice d), (∀ x ∉ A, σ x = τ x) → (σ ∈ D ↔ τ ∈ D)

def gsProbe (A : Finset (Lattice d)) (s : Spin A) (D : Set (Spin (Lattice d))) :
    Spin (Lattice d) → ℝ := (cylinder A s ∩ D).indicator (fun _ => 1)

def gsRepeat (p : Parameters) (L : Side) (ω : Disorder d (Torus d L)) : Joint d :=
  (ω ∘ reduceSide L, (gibbs p ω).map fun σ => σ ∘ reduceSide L)

def GSProbeStatement : Prop :=
  ∀ (d : Dim) (A B : Finset (Lattice d)) (s : Spin A) (t : Spin B), Disjoint A B →
    let f := gsProbe A s (cylinder B t)
    gsExterior A (cylinder B t) ∧
    (∀ σ τ, (∀ x ∈ A ∪ B, σ x = τ x) → f σ = f τ) ∧ (∀ σ, |f σ| ≤ 1)

def GSUpdateStatement : Prop :=
  GSLatticeEnergyStatement →
  ∀ (p : Parameters) (d : Dim) (A : Finset (Lattice d)) (s : Spin A)
    (D : Set (Spin (Lattice d))), gsExterior A D →
  ∀ (ω : Disorder d (Lattice d)) (σ : Spin (Lattice d)),
    (∫ τ, gsProbe A s D τ ∂(SpinGlass.gibbsUpdate A (gsPad p (gsLatticeStep d) ω) σ).toMeasure) =
      D.indicator (fun ζ => specification p ω A ζ s) σ

def GSResidualStatement : Prop :=
  ∀ (p : Parameters) (d : Dim) (A : Finset (Lattice d)) (s : Spin A)
    (D : Set (Spin (Lattice d))), MeasurableSet D → gsExterior A D → ∀ z : Joint d,
    SpinGlass.fullResidual A (gsProbe A s D) (gsInsert p d z) = |DLRResidual p A s D z|

def GSCutZeroStatement : Prop :=
  GSRangeStatement → GSRepeatedStatement →
  ∀ (p : Parameters) (d : Dim) (A W : Finset (Lattice d)) (f : Spin (Lattice d) → ℝ),
    (∀ σ τ, (∀ x ∈ W, σ x = τ x) → f σ = f τ) → (∀ σ, |f σ| ≤ 1) →
  ∀ (n : ℕ) (hn : 0 < n),
    InjOn (SpinGlass.residue n) (↑(SpinGlass.latticeCutoffSites A 1 ∪ W) : Set (Lattice d)) →
  ∀ ω : Disorder d (Torus d (gsSide n hn)),
    SpinGlass.fullResidual A f (gsInsert p d (gsRepeat p (gsSide n hn) ω)) = 0

def GSSideZeroStatement : Prop :=
  ∀ (p : Parameters) (d : Dim) (A W : Finset (Lattice d)) (f : Spin (Lattice d) → ℝ),
    (∀ σ τ, (∀ x ∈ W, σ x = τ x) → f σ = f τ) → (∀ σ, |f σ| ≤ 1) →
    ∀ᶠ L : Side in atTop, ∀ ω : Disorder d (Torus d L),
      SpinGlass.fullResidual A f (gsInsert p d (gsRepeat p L ω)) = 0

def GSSideTransferStatement : Prop :=
  GeometryStatement → GSRangeStatement → GSRepeatedStatement → GSCutZeroStatement →
    GSSideZeroStatement

def GSPointStatement : Prop :=
  ∀ (p : Parameters) (d : Dim) (A B : Finset (Lattice d)) (s : Spin A) (t : Spin B),
    Disjoint A B → ∀ᶠ L : Side in atTop, ∀ ω : Disorder d (Torus d L),
      DLRResidual p A s (cylinder B t) (gsRepeat p L ω) = 0

def GSEventualStatement : Prop :=
  ∀ (p : Parameters) (d : Dim) (A B : Finset (Lattice d)) (s : Spin A) (t : Spin B),
    Disjoint A B → ∀ᶠ L : Side in atTop, ∀ᵐ z ∂(periodicLaw p d L).toMeasure,
      DLRResidual p A s (cylinder B t) z = 0

def GSFiniteStatement : Prop :=
  GSResidualStatement ∧ GSPointStatement ∧ GSEventualStatement

end Parisi
