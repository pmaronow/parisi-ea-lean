module
public import Parisi.RetentionIdentity.Statements.Addition
public import Parisi.RetentionIdentity.Statements.Scale

@[expose] public section
noncomputable section
open Set
namespace Parisi
open Local

def riProductSumStatement : Prop :=
  riMassDerivStatement → riScaleDerivativeStatement →
  ∀ (p : Parameters) (V : Type) [Fintype V] [DecidableEq V] [Nonempty V]
    (K : Profile V), ValidProfile K → ∀ a : ℝ, 0 < a →
    HasDerivAt (scaledPressure p K)
      ((∑ s, riSlope a s * riD p (retained K a s)) / Fintype.card V +
       (∑ s : Finset V, bernoulliMass a s *
        (-(s.card : ℝ) * correction p (retained K a s) / a)) / Fintype.card V) a

def riNegativeScaleStatement : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] [Nonempty V] (a : ℝ), 0 < a →
    ∀ f g : Finset V → ℝ, distinguished a f +
      (∑ s, bernoulliMass a s * (-(s.card : ℝ) * g s / a)) / Fintype.card V =
      distinguished a (fun s => f s - g s)

def riDerivativeStatement : Prop :=
  ∀ (p : Parameters) (V : Type) [Fintype V] [DecidableEq V] [Nonempty V]
    (K : Profile V), ValidProfile K → ∀ a ∈ Ioo (0 : ℝ) 1,
      HasDerivAt (scaledPressure p K) (meanIncrement p K a) a

end Parisi
