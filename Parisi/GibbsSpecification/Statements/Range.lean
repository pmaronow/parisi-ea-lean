module
public import Parisi.GibbsSpecification.Statements.Coordinates
public import Parisi.Vendor.Volume.SpinGlassOrder.CutoffTail

@[expose] public section
noncomputable section
open Filter MeasureTheory Set Topology
namespace Parisi

def gsKs (d : Dim) (n : ℕ) := gsK (gsTorusStep d n)

def GSKernelStatement : Prop :=
  ∀ (d : Dim) (V : Type) [AddCommGroup V] (e : Axis d → V), gsDirections e →
    SpinGlass.IsKernel (gsK e) ∧ Summable (fun z => Real.sqrt (gsK e z))

def GSShortStatement : Prop :=
  ∀ (d : Dim) (a : Axis d × Bool),
    SpinGlass.latticeRadius (gsSigned (gsLatticeStep d) a) ≤ 1 ∧
    ∀ n : ℕ, 0 < n →
      SpinGlass.residue n (gsSigned (gsLatticeStep d) a) = gsSigned (gsTorusStep d n) a ∧
      SpinGlass.residueSize (gsSigned (gsTorusStep d n) a) ≤ 1

def GSReflectStatement : Prop :=
  GSShortStatement →
  ∀ (d : Dim) (n : ℕ), 0 < n → ∀ z : Lattice d, SpinGlass.latticeRadius z ≤ 1 →
    (SpinGlass.residue n z ∈ range (gsSigned (gsTorusStep d n)) ↔
      z ∈ range (gsSigned (gsLatticeStep d)))

def GSLocalKernelStatement : Prop :=
  GSShortStatement →
  ∀ (d : Dim) (z : Lattice d), ∀ᶠ n : ℕ in atTop,
    gsKs d n (SpinGlass.residue n z) = gsK (gsLatticeStep d) z

def GSTailStatement : Prop :=
  GSShortStatement →
  ∀ d : Dim, Tendsto (fun R => limsup (fun n =>
    SpinGlass.torusSqrtTail (gsKs d n) R) atTop) atTop (𝓝 0)

def GSAdmissibleStatement : Prop :=
  ∀ d : Dim, SpinGlass.IsKernel (gsK (gsLatticeStep d)) ∧
    Summable (fun z => Real.sqrt (gsK (gsLatticeStep d) z)) ∧
    SpinGlass.IsAdmissible (gsK (gsLatticeStep d)) (gsKs d)

def GSReducePairStatement : Prop :=
  ∀ (d : Dim) (n : ℕ) (x y : Lattice d),
    SpinGlass.residue n (y - x) = SpinGlass.residue n y - SpinGlass.residue n x ∧
    ∀ i : Axis d, Sym2.map (SpinGlass.residue n) (gsPair (gsLatticeStep d) (x,i)) =
      gsPair (gsTorusStep d n) (SpinGlass.residue n x,i)

def GSRepeatReadStatement : Prop :=
  GSReducePairStatement →
  ∀ (p : Parameters) (d : Dim) (n : ℕ) (w : SpinGlass.Disorder (SpinGlass.Torus d.val n)),
    gsRead p (gsLatticeStep d) (SpinGlass.repeatDisorder w) =
      gsRead p (gsTorusStep d n) w ∘ SpinGlass.residue n

def GSCutStatement : Prop :=
  GSDirectionsStatement → GSShortStatement → GSReflectStatement →
  GSDisplacementStatement → GSReducePairStatement →
  ∀ (p : Parameters) (d : Dim) (n : ℕ), 0 < n →
  ∀ ω : Disorder d (SpinGlass.Torus d.val n),
    SpinGlass.cutoffDisorder SpinGlass.latticeRadius 1
        (SpinGlass.repeatDisorder (gsPad p (gsTorusStep d n) ω)) =
      gsPad p (gsLatticeStep d) (ω ∘ SpinGlass.residue n)

def GSDeletedStatement : Prop :=
  GSShortStatement →
  ∀ (p : Parameters) (d : Dim) (n : ℕ), 0 < n →
  ∀ (ω : Disorder d (SpinGlass.Torus d.val n)) (S : Finset (SpinGlass.Torus d.val n)),
    SpinGlass.torusDeletedBondMass S 1 (gsPad p (gsTorusStep d n) ω) = 0

def GSRangeStatement : Prop :=
  GSAdmissibleStatement ∧
  (∀ (p : Parameters) (d : Dim) (n : ℕ) (w : SpinGlass.Disorder (SpinGlass.Torus d.val n)),
    gsRead p (gsLatticeStep d) (SpinGlass.repeatDisorder w) =
      gsRead p (gsTorusStep d n) w ∘ SpinGlass.residue n) ∧
  ∀ (p : Parameters) (d : Dim) (n : ℕ), 0 < n →
  ∀ ω : Disorder d (SpinGlass.Torus d.val n),
    SpinGlass.cutoffDisorder SpinGlass.latticeRadius 1
        (SpinGlass.repeatDisorder (gsPad p (gsTorusStep d n) ω)) =
      gsPad p (gsLatticeStep d) (ω ∘ SpinGlass.residue n) ∧
    ∀ S, SpinGlass.torusDeletedBondMass S 1 (gsPad p (gsTorusStep d n) ω) = 0

end Parisi
