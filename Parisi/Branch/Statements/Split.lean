module
public import Parisi.Branch.Statements.Field

@[expose] public section
noncomputable section
open MeasureTheory
namespace Parisi
open Local
namespace Branch

variable {V : Type}
def oldEdge (i : V) (e : Edge (Outside i)) : Edge V :=
  ⟨e.val.map Subtype.val, fun h => e.property ((Sym2.isDiag_map Subtype.val_injective).mp h)⟩

def newEdge (i : V) (j : Outside i) : Edge V :=
  ⟨s(i,j.val), fun h => j.property (Sym2.mk_isDiag_iff.mp h).symm⟩

def index (i : V) : Features (Outside i) ⊕ (Outside i ⊕ Unit) → Features V :=
  Sum.elim (Sum.elim (fun j => Sum.inl j.val) (fun e => Sum.inr (oldEdge i e)))
    (Sum.elim (fun j => Sum.inr (newEdge i j)) (fun _ => Sum.inl i))

def extend [DecidableEq V] (i : V) (v : Spin (Outside i) × Bool) : Spin V :=
  fun j => if h : j ≠ i then v.1 ⟨j,h⟩ else v.2

def dropSite (i : V) (σ : Spin V) : Spin (Outside i) := fun j => σ j.val

def splitNoise {I J T : Type} (p : Parameters) (e : I ⊕ (J ⊕ Unit) → T)
    (z : T → ℝ) : (I → ℝ) × (J → ℝ) × ℝ :=
  (fun i => z (e (.inl i)), fun j => z (e (.inr (.inl j))),
    Real.sqrt p.γ * z (e (.inr (.inr ()))))

namespace Site
variable {n : ℕ} (x : Site n)
abbrev Z := Noise x.D.V
abbrev μZ := (iid (Features x.D.V)).toMeasure
def parts : x.Z → x.A × x.G × ℝ := splitNoise x.d.p (index x.i)
def H (z : x.Z) : ℝ := Real.sqrt x.d.p.γ * z (.inl x.i)
def energy (z : x.Z) := profileEnergy x.d.p x.D.K z
def localY (z : x.Z) := fieldAtSite x.d.p x.D.K x.i z
def splitLaw : Prop :=
  MeasurePreserving x.parts x.μZ (x.μA.prod (x.μG.prod (gauss x.d.p)))
def energyLaw : Prop :=
  ∀ z τ b, x.energy z (extend x.i (τ,b)) =
    x.U (x.parts z).1 τ + sign b * (x.H z + x.Y (x.parts z).2.1 τ)
def agrees : Prop :=
  (∀ z σ, x.localY z σ = x.Y (x.parts z).2.1 (dropSite x.i σ)) ∧
  ∀ σ, x.fullTest σ = x.outsideTest (fun j => dropSite x.i (σ j))
end Site
end Branch
open Branch

def BranchEdgeStatement : Prop :=
  ∀ (V : Type) (i : V),
    Function.Bijective (Sum.elim (oldEdge i) (newEdge i))

def BranchIndexStatement : Prop :=
  ∀ (V : Type) (i : V),
    Function.Bijective (Sum.elim (oldEdge i) (newEdge i)) → Function.Bijective (index i)

def BranchLayoutStatement : Prop := ∀ (V : Type) (i : V), Function.Bijective (index i)

def BranchReindexStatement : Prop :=
  ∀ (I J : Type) [Fintype I] [Fintype J] (e : I → J), Function.Bijective e →
    MeasurePreserving (fun z : J → ℝ => fun j => z (e j)) (iid J).toMeasure (iid I).toMeasure

def BranchBlocksStatement : Prop :=
  ∀ (I J : Type) [Fintype I] [Fintype J],
    MeasurePreserving (fun z : I ⊕ J → ℝ =>
      (fun i => z (.inl i), fun j => z (.inr j)))
      (iid (I ⊕ J)).toMeasure ((iid I).toMeasure.prod (iid J).toMeasure)

def BranchScaleStatement : Prop :=
  ∀ p : Parameters,
    MeasurePreserving (fun z : Unit → ℝ => Real.sqrt p.γ * z ()) (iid Unit).toMeasure (gauss p)

def BranchSplitStatement : Prop := ∀ (n : ℕ) (x : Site n), x.splitLaw

def BranchSplitIntegralStatement : Prop :=
  ∀ (n : ℕ) (x : Site n), x.splitLaw →
    ∀ (f : x.A × x.G × ℝ → ℂ) (C : ℝ), Measurable f → (∀ z, ‖f z‖ ≤ C) →
    Integrable (fun z => f (x.parts z)) x.μZ ∧
    x.goodField (fun a g h => f (a,g,h)) ∧
    (∫ z, f (x.parts z) ∂x.μZ) =
      x.iter (fun a g => ∫ h, f (a,g,h) ∂gauss x.d.p)

def BranchWeightsOnEdgeStatement : Prop :=
  ∀ (V : Type) (K : Profile V) (i : V), ValidProfile K →
    (∀ e, edgeEntry K (oldEdge i e) = edgeEntry (cavityProfile K i) e) ∧
    (∀ j, edgeEntry K (newEdge i j) = K i j.val) ∧
    ∀ σ : Spin V, (∀ e, edgeSign σ (oldEdge i e) = edgeSign (dropSite i σ) e) ∧
      ∀ j, edgeSign σ (newEdge i j) = sign (σ i) * sign (σ j.val)

def BranchEnergySumStatement : Prop :=
  ∀ (n : ℕ) (x : Site n), Function.Bijective (index x.i) →
    (∀ e, edgeEntry x.D.K (oldEdge x.i e) = edgeEntry (cavityProfile x.D.K x.i) e) →
    (∀ j, edgeEntry x.D.K (newEdge x.i j) = x.D.K x.i j.val) →
    (∀ σ : Spin x.D.V, (∀ e, edgeSign σ (oldEdge x.i e) = edgeSign (dropSite x.i σ) e) ∧
      ∀ j, edgeSign σ (newEdge x.i j) = sign (σ x.i) * sign (σ j.val)) →
    ∀ z σ, x.energy z σ = x.U (x.parts z).1 (dropSite x.i σ) +
      sign (σ x.i) * (x.H z + x.Y (x.parts z).2.1 (dropSite x.i σ))

def BranchExtensionStatement : Prop :=
  ∀ (V : Type) [DecidableEq V] (i : V), Function.Bijective (extend i) ∧
    ∀ τ b, dropSite i (extend i (τ,b)) = τ ∧ extend i (τ,b) i = b

def BranchEnergyStatement : Prop := ∀ (n : ℕ) (x : Site n), x.energyLaw

def BranchAgreeStatement : Prop := ∀ (n : ℕ) (x : Site n), x.agrees

end Parisi
