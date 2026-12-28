module
public import Parisi.Local.Profile

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal
namespace Parisi.Local

variable {V : Type} [Fintype V] [DecidableEq V]

def retained (K : Profile V) (α : ℝ) (s : Finset V) : Profile s :=
  fun i j => K i.val j.val / α

def restored (K : Profile V) (α : ℝ) (s : Finset V) : Profile V :=
  fun i j => if i ∈ s ∧ j ∈ s then K i j / α else 0

def bernoulliMass (α : ℝ) (s : Finset V) : ℝ :=
  α ^ s.card * (1 - α) ^ (Fintype.card V - s.card)

def distinguished (α : ℝ) (f : Finset V → ℝ) : ℝ :=
  ∑ s : Finset V, if s.Nonempty then
    bernoulliMass α s * s.card / (α * Fintype.card V) * f s else 0

def scaledPressure (p : Parameters) (K : Profile V) (α : ℝ) : ℝ :=
  (∑ s : Finset V, bernoulliMass α s *
    ∫ z, Real.log (partition (profileEnergy p (retained K α s) z))
      ∂(iid (Features s)).toMeasure) / Fintype.card V

def meanIncrement (p : Parameters) (K : Profile V) (α : ℝ) : ℝ :=
  distinguished α (fun s => increment p (retained K α s))

def meanGap (p : Parameters) (K : Profile V) (α : ℝ) : ℝ :=
  distinguished α (fun s => |increment p (retained K α s) - optimum p|)

def closeCost (p : Parameters) (D : ℕ → System)
    (K' : ∀ n, Profile (D n).V) : Prop :=
  Tendsto (fun n => amplitudeCost p (D n).K (K' n) / Fintype.card (D n).V) atTop (𝓝 0)

def changed (D : ℕ → System) (K' : ∀ n, Profile (D n).V)
    (h : ∀ n, ValidProfile (K' n)) : ℕ → System :=
  fun n => (D n).change (K' n) (h n)

def shiftedPair {I : Type} (γ : ℝ) (v : I → ℝ) (z : (I ⊕ I) → ℝ) : (I → ℝ) × (I → ℝ) :=
  let J := fun j => Real.sqrt (v j) * z (Sum.inr j)
  (fun j => Real.sqrt γ * z (Sum.inl j) + J j, J)

def regressedPair {I : Type} (γ : ℝ) (v : I → ℝ) (z : (I ⊕ I) → ℝ) :
    (I → ℝ) × (I → ℝ) :=
  let H := fun j => Real.sqrt (γ + v j) * z (Sum.inl j)
  (H, fun j => v j / (γ + v j) * H j +
    Real.sqrt (γ * v j / (γ + v j)) * z (Sum.inr j))

def scaledMean {I : Type} (v : I → ℝ) (f : (I → ℝ) → ℝ) : ℝ :=
  ∫ z, f (fun j => Real.sqrt (v j) * z j) ∂(iid I).toMeasure

end Parisi.Local
