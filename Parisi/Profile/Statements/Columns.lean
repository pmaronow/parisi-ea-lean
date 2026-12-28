module
public import Parisi.Local.Profile
public import Parisi.Core.Interface

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
namespace Parisi
open Local Contracts

variable {V : Type}

abbrev ProfileParts (i : V) := Unit ⊕ (Features (Outside i) ⊕ Outside i)
abbrev ProfileEnv (i : V) := Noise (Outside i) × (Outside i → ℝ)

def profileKeep (i : V) : Features (Outside i) → Features V :=
  Sum.elim (fun j => Sum.inl j.val) fun e =>
    Sum.inr ⟨e.val.map Subtype.val, fun h => e.property ((Sym2.isDiag_map Subtype.val_injective).mp h)⟩

def profileBond (i : V) (j : Outside i) : Features V :=
  Sum.inr ⟨s(i,j.val), fun h => j.property (Sym2.mk_isDiag_iff.mp h).symm⟩

def profileColumn (i : V) : ProfileParts i → Features V :=
  Sum.elim (fun _ => Sum.inl i) (Sum.elim (profileKeep i) (profileBond i))

def profileRead (p : Parameters) (i : V) (z : Noise V) : ℝ × ProfileEnv i :=
  (Real.sqrt p.γ * z (Sum.inl i), z ∘ profileKeep i, z ∘ profileBond i)

abbrev profileEnvMeasure (i : V) : Measure (ProfileEnv i) :=
  (iid (Features (Outside i))).toMeasure.prod (iid (Outside i)).toMeasure

def profileExtend [DecidableEq V] (i : V) (s : Spin (Outside i) × Bool) : Spin V :=
  fun j => if h : j ≠ i then s.1 ⟨j,h⟩ else s.2

def profileColumnInjectiveStatement : Prop :=
  ∀ (V : Type) (i : V), Function.Injective (profileColumn i)

def profileColumnSurjectiveStatement : Prop :=
  ∀ (V : Type) (i : V), Function.Surjective (profileColumn i)

def profileColumnBijectiveStatement : Prop :=
  ∀ (V : Type) (i : V), Function.Bijective (profileColumn i)

def profileExtendBijectiveStatement : Prop :=
  ∀ (V : Type) [DecidableEq V] (i : V), Function.Bijective (profileExtend i)

def profileColumnSumStatement : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (i : V), Function.Bijective (profileColumn i) →
    ∀ f : Features V → ℝ, (∑ e, f e) =
      f (Sum.inl i) + ((∑ e, f (profileKeep i e)) + ∑ j, f (profileBond i j))

def profileKeepTermsStatement : Prop :=
  ∀ (p : Parameters) (V : Type) [DecidableEq V] (K : Profile V) (i : V)
    (τ : Spin (Outside i)) (b : Bool) (e : Features (Outside i)),
    amplitudes p K (profileKeep i e) = amplitudes p (cavityProfile K i) e ∧
    feature (profileExtend i (τ,b)) (profileKeep i e) = feature τ e

def profileBondTermsStatement : Prop :=
  ∀ (p : Parameters) (V : Type) [DecidableEq V] (K : Profile V) (i : V),
    ValidProfile K → ∀ (τ : Spin (Outside i)) (b : Bool) (j : Outside i),
    amplitudes p K (profileBond i j) = Real.sqrt (p.t * K i j.val) ∧
    feature (profileExtend i (τ,b)) (profileBond i j) = sign b * sign (τ j)

def profileEnergySplitStatement : Prop :=
  ∀ (p : Parameters) (V : Type) [Fintype V] [DecidableEq V] (K : Profile V) (i : V),
    ValidProfile K → ∀ (z : Noise V) (τ : Spin (Outside i)) (b : Bool),
    profileEnergy p K z (profileExtend i (τ,b)) =
      profileEnergy p (cavityProfile K i) (profileRead p i z).2.1 τ +
      sign b * ((profileRead p i z).1 + incident p K i (profileRead p i z).2.2 τ)

def profileReindexStatement : Prop :=
  ∀ (I J : Type) [Fintype I] [Fintype J] (e : I → J), Function.Bijective e →
    MeasurePreserving (fun z : J → ℝ => z ∘ e) (iid J).toMeasure (iid I).toMeasure

def profileGroupLawStatement : Prop :=
  ∀ (I J : Type) [Fintype I] [Fintype J],
    MeasurePreserving (fun z : (Unit ⊕ (I ⊕ J)) → ℝ =>
      (z (Sum.inl ()), (fun i => z (Sum.inr (Sum.inl i))), fun j => z (Sum.inr (Sum.inr j))))
      (iid (Unit ⊕ (I ⊕ J))).toMeasure
      ((gaussianReal 0 1).prod ((iid I).toMeasure.prod (iid J).toMeasure))

def profileScaleFieldStatement : Prop :=
  ∀ p : Parameters, MeasurePreserving (fun z => Real.sqrt p.γ * z) (gaussianReal 0 1)
    (gaussianReal 0 p.γ.toNNReal)

def profileReadLawStatement : Prop :=
  ∀ (p : Parameters) (V : Type) [Fintype V] [DecidableEq V] (i : V),
    MeasurePreserving (profileRead p i) (iid (Features V)).toMeasure
      ((gaussianReal 0 p.γ.toNNReal).prod (profileEnvMeasure i))

end Parisi
