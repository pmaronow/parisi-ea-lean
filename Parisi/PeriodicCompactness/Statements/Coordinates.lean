module
public import Parisi.PeriodicCompactness.Statements.Kernels

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped NNReal
namespace Parisi
open Contracts

variable {d : Dim} {V : Type} [AddCommGroup V]

def pcPair (s : Axis d → V) (b : V × Axis d) : Sym2 V :=
  Sym2.mk b.1 (b.1 + s b.2)

structure PcDirections (s : Axis d → V) (K : V → ℝ) : Prop where
  off : ∀ x i, ¬(pcPair s (x, i)).IsDiag
  inj : Function.Injective (pcPair s)
  pos : ∀ i, K (s i) = (2 * (d.val : ℝ))⁻¹
  neg : ∀ i, K (-s i) = (2 * (d.val : ℝ))⁻¹

def pcLatticeSteps (d : Dim) : Axis d → Lattice d := fun i => axis i

def pcTorusSteps (d : Dim) (L : Side) : Axis d → Torus d L := fun i => axis i

def pcTorusDirectionsStatement : Prop :=
  GeometryStatement → ∀ (d : Dim) (L : Side),
    PcDirections (pcTorusSteps d L) (torusK d L 0)

def pcLatticeDirectionsStatement : Prop :=
  ∀ d : Dim, PcDirections (pcLatticeSteps d) (pcK d)

def pcIndex {s : Axis d → V} {K : V → ℝ} (h : PcDirections s K) :
    V × Option (Axis d) → SpinGlass.Bond V ⊕ V
  | (x, none) => .inr x
  | (x, some i) => .inl ⟨pcPair s (x, i), h.off x i⟩

def pcScale (p : Parameters) (d : Dim) : Option (Axis d) → ℝ → ℝ
  | none => id
  | some _ => fun a => a / coupling p d

def pcRead (p : Parameters) (s : Axis d → V) (ω : SpinGlass.Disorder V) :
    Disorder d V := fun x j => pcScale p d j (match j with
    | none => SpinGlass.fieldValue ω x
    | some i => SpinGlass.bondValue ω (pcPair s (x, i)))

def pcVar (p : Parameters) (K : V → ℝ) (a : SpinGlass.Bond V ⊕ V) : ℝ≥0 :=
  Real.toNNReal <| match a with
    | Sum.inl e => p.t * K (e.val.out.2 - e.val.out.1)
    | Sum.inr _ => p.γ

def pcIndexStatement : Prop :=
  ∀ (p : Parameters) (d : Dim) (V : Type) [AddCommGroup V]
    (s : Axis d → V) (K : V → ℝ) (h : PcDirections s K),
    Function.Injective (pcIndex h) ∧ ∀ ω : SpinGlass.Disorder V,
      pcRead p s ω = fun x j => pcScale p d j (ω (pcIndex h (x, j)))

def pcReadContinuousStatement : Prop :=
  ∀ (p : Parameters) (d : Dim) (V : Type) [AddCommGroup V] (s : Axis d → V),
    Continuous (pcRead p s)

def pcBondVarStatement : Prop :=
  ∀ (p : Parameters) (d : Dim) (V : Type) [AddCommGroup V]
    (s : Axis d → V) (K : V → ℝ) (h : PcDirections s K) (x : V) (i : Axis d),
    pcVar p K (pcIndex h (x, some i)) = (p.t / (2 * d.val)).toNNReal

def pcScaleLawStatement : Prop :=
  ∀ (p : Parameters) (d : Dim),
    (gaussianReal 0 (p.t / (2 * d.val)).toNNReal).map (· / coupling p d) =
      gaussianReal 0 1

def pcGroupLawStatement : Prop :=
  ∀ (p : Parameters) (d : Dim) (V I : Type) (v : I → ℝ≥0)
    (e : V × Option (Axis d) → I), Function.Injective e →
    (∀ x j, (gaussianReal 0 (v (e (x, j)))).map (pcScale p d j) =
      gaussianReal 0 (match j with | none => p.γ.toNNReal | some _ => 1)) →
    (Measure.infinitePi (fun i => gaussianReal 0 (v i))).map
      (fun ω x j => pcScale p d j (ω (e (x, j)))) = (disorder p d V).toMeasure

def pcProductLawStatement : Prop :=
  ∀ (p : Parameters) (d : Dim) (V : Type) [AddCommGroup V]
    (s : Axis d → V) (K : V → ℝ), PcDirections s K →
    (SpinGlass.disorderLaw K p.t p.γ).map (pcRead p s) = (disorder p d V).toMeasure

def pcLatticeLawStatement : Prop :=
  ∀ (p : Parameters) (d : Dim),
    (SpinGlass.disorderLaw (pcK d) p.t p.γ).map (pcRead p (pcLatticeSteps d)) =
      (disorder p d (Lattice d)).toMeasure

def pcTorusLawStatement : Prop :=
  ∀ (p : Parameters) (d : Dim) (n : ℕ),
    (SpinGlass.disorderLaw (pcB d (n+1)) p.t p.γ).map
      (pcRead p (pcTorusSteps d (pcSide n))) = (disorder p d (Torus d (pcSide n))).toMeasure

end Parisi
