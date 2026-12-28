module
public import Parisi.GibbsSpecification.Statements.Coordinates
public import Parisi.Vendor.Volume.SpinGlassOrder.TorusSpecification

@[expose] public section
noncomputable section
open MeasureTheory Set
namespace Parisi
open Contracts

variable {d : Dim} {V : Type} [AddCommGroup V] {e : Axis d → V}

def gsBond (e : Axis d → V) (h : gsDirections e) (x : V) (i : Axis d) :
    SpinGlass.Bond V :=
  ⟨gsPair e (x,i), fun hd => h.2.1 i (add_left_cancel
    ((Sym2.mk_isDiag_iff.mp hd).symm.trans (add_zero x).symm))⟩

def gsTerm (w : SpinGlass.Disorder V) (σ : Spin V) (b : SpinGlass.Bond V) : ℝ :=
  w (.inl b) * SpinGlass.spin σ b.val.out.1 * SpinGlass.spin σ b.val.out.2

open scoped Classical in
def gsInteraction (A : Finset V) (f : SpinGlass.Bond V → ℝ) : ℝ :=
  ∑' b, if ∃ x ∈ A, x ∈ b.val then f b else 0

def GSIncidentSumStatement : Prop :=
  ∀ (d : Dim) (V : Type) [AddCommGroup V] [DecidableEq V] (e : Axis d → V)
    (h : gsDirections e) (A : Finset V) (f : SpinGlass.Bond V → ℝ),
    (∀ b, b.val ∉ range (gsPair e) → f b = 0) →
    gsInteraction A f =
      ∑ x ∈ A, ∑ i, (f (gsBond e h x i) +
        if x - e i ∈ A then 0 else f (gsBond e h (x - e i) i))

def GSBondTermStatement : Prop :=
  ∀ (p : Parameters) (d : Dim) (V : Type) [AddCommGroup V] (e : Axis d → V)
    (h : gsDirections e) (ω : Disorder d V) (σ : Spin V) (x : V) (i : Axis d),
    gsTerm (gsPad p e ω) σ (gsBond e h x i) =
      coupling p d * ω x (some i) * sign (σ x) * sign (σ (x + e i))

def GSExpandedStatement : Prop :=
  ∀ (p : Parameters) (d : Dim) (V : Type) [AddCommGroup V] [DecidableEq V]
    (e : Axis d → V) (_h : gsDirections e) (A : Finset V) (ω : Disorder d V) (σ : Spin V),
    SpinGlass.localExponent A (gsPad p e ω) σ =
      (∑ x ∈ A, ∑ i, (coupling p d * ω x (some i) * sign (σ x) * sign (σ (x + e i)) +
        if x - e i ∈ A then 0 else
          coupling p d * ω (x - e i) (some i) * sign (σ (x - e i)) * sign (σ x))) +
        ∑ x ∈ A, ω x none * sign (σ x)

def GSRegroupStatement : Prop :=
  GSExpandedStatement → GSDirectionsStatement →
  (∀ (p : Parameters) (d : Dim) (A : Finset (Lattice d)) (ω : Disorder d (Lattice d)) σ,
    SpinGlass.localExponent A (gsPad p (gsLatticeStep d) ω) σ = localEnergy p ω A σ) ∧
  ∀ (p : Parameters) (d : Dim) (n : ℕ) (hn : 0 < n)
    (ω : Disorder d (Torus d (gsSide n hn))) σ,
    SpinGlass.finiteExponent (gsPad p (gsTorusStep d n) ω) σ = energy p ω σ

def GSLatticeEnergyStatement : Prop :=
  ∀ (p : Parameters) (d : Dim) (A : Finset (Lattice d)) (ω : Disorder d (Lattice d)) σ,
    SpinGlass.localExponent A (gsPad p (gsLatticeStep d) ω) σ = localEnergy p ω A σ

def GSTorusEnergyStatement : Prop :=
  ∀ (p : Parameters) (d : Dim) (n : ℕ) (hn : 0 < n)
    (ω : Disorder d (Torus d (gsSide n hn))) σ,
    SpinGlass.finiteExponent (gsPad p (gsTorusStep d n) ω) σ = energy p ω σ

def GSFiniteMassStatement : Prop :=
  SpinKernelStatement → GSTorusEnergyStatement →
  ∀ (p : Parameters) (d : Dim) (n : ℕ) (hn : 0 < n)
    (ω : Disorder d (Torus d (gsSide n hn))),
    SpinGlass.finiteGibbsState (gsPad p (gsTorusStep d n) ω) = gibbs p ω

def GSRepeatedStatement : Prop :=
  ∀ (p : Parameters) (d : Dim) (n : ℕ) (hn : 0 < n)
    (ω : Disorder d (Torus d (gsSide n hn))),
    SpinGlass.repeatedGibbs (gsPad p (gsTorusStep d n) ω) =
      (gibbs p ω).map (fun σ => σ ∘ reduceSide (gsSide n hn))

def GSEnergyStatement : Prop := GSLatticeEnergyStatement ∧ GSRepeatedStatement

end Parisi
