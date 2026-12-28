module
public import Parisi.Local.Retention
public import Parisi.Core.Interface

@[expose] public section
noncomputable section
open MeasureTheory
namespace Parisi
open Local Contracts

variable {U W V : Type}

def nfLeft (e : U ⊕ W ≃ V) : U ↪ V :=
  Function.Embedding.inl.trans e.toEmbedding

def nfRight (e : U ⊕ W ≃ V) : W ↪ V :=
  Function.Embedding.inr.trans e.toEmbedding

def nfEdges (f : U ↪ V) : Edge U ↪ Edge V where
  toFun d := ⟨d.val.map f, fun h => d.property ((Sym2.isDiag_map f.injective).mp h)⟩
  inj' := fun _ _ h => Subtype.ext (Sym2.map.injective f.injective (congrArg Subtype.val h))

def nfCols (f : U ↪ V) : Features U ↪ Features V := f.sumMap (nfEdges f)

def nfNoise (f : U ↪ V) (z : Noise V) : Noise U := z ∘ nfCols f

def nfBlock (e : U ⊕ W ≃ V) (A : Profile U) (B : Profile V) : Prop :=
  (∀ i j, B (nfLeft e i) (nfLeft e j) = A i j) ∧
    (∀ k j, B (nfRight e k) j = 0) ∧ (∀ i k, B i (nfRight e k) = 0)

def nfOffEdgeStatement : Prop :=
  ∀ (U W V : Type) (e : U ⊕ W ≃ V) (A : Profile U) (B : Profile V),
    nfBlock e A B → ∀ d ∉ Set.range (nfEdges (nfLeft e)), edgeEntry B d = 0

def nfNoiseStatement : Prop :=
  ∀ (U V : Type) (f : U ↪ V), MeasurePreserving (nfNoise f)
    (iid (Features V)).toMeasure (iid (Features U)).toMeasure

variable [Fintype U] [DecidableEq U] [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V]

def nfBonds (p : Parameters) (A : Profile U) (z : Noise U) (σ : Spin U) : ℝ :=
  ∑ d : Edge U, Real.sqrt (p.t * edgeEntry A d) * z (.inr d) * edgeSign σ d

def nfBondSumStatement : Prop :=
  ∀ (p : Parameters) (U V : Type) [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V]
    (f : U ↪ V) (A : Profile U) (B : Profile V),
    (∀ i j, B (f i) (f j) = A i j) →
    (∀ d ∉ Set.range (nfEdges f), edgeEntry B d = 0) →
    ∀ (z : Noise V) (σ : Spin V),
      nfBonds p B z σ = nfBonds p A (nfNoise f z) (σ ∘ f)

def nfEnergySplit (e : U ⊕ W ≃ V) (H : Spin V → ℝ) (F : Spin U → ℝ) (G : Spin W → ℝ) : Prop :=
  ∀ σ, H σ = F (σ ∘ nfLeft e) + G (σ ∘ nfRight e)

def nfFieldEnergy {W : Type} [Fintype W] (p : Parameters) (z : Noise W) (τ : Spin W) : ℝ :=
  ∑ j, Real.sqrt p.γ * z (.inl j) * sign (τ j)

def nfZeroEnergyStatement : Prop :=
  ∀ (p : Parameters) (W : Type) [Fintype W] [DecidableEq W] (z : Noise W),
    profileEnergy p (0 : Profile W) z = nfFieldEnergy p z

def nfIsolates {W : Type} [Fintype W] [DecidableEq W] (p : Parameters) (z : Noise W) : Prop :=
  ∀ τ : Spin W, (boltzmann (profileEnergy p (0 : Profile W) z)).toMeasure.real {τ} =
    ∏ j, Real.exp (Real.sqrt p.γ * z (.inl j) * sign (τ j)) /
      (2 * Real.cosh (Real.sqrt p.γ * z (.inl j)))

def nfIsolatesStatement : Prop :=
  SpinKernelStatement → ∀ (p : Parameters) (W : Type) [Fintype W] [DecidableEq W] (z : Noise W),
    profileEnergy p (0 : Profile W) z = nfFieldEnergy p z → nfIsolates p z

def nfFieldSplitStatement : Prop :=
  ∀ (p : Parameters) (U W V : Type) [Fintype U] [DecidableEq U] [Fintype W] [DecidableEq W]
    [Fintype V] [DecidableEq V] (e : U ⊕ W ≃ V) (A : Profile U) (B : Profile V) (z : Noise V),
    profileEnergy p (0 : Profile W) (nfNoise (nfRight e) z) =
      nfFieldEnergy p (nfNoise (nfRight e) z) →
    (∀ σ, nfBonds p B z σ = nfBonds p A (nfNoise (nfLeft e) z) (σ ∘ nfLeft e)) →
    nfEnergySplit e (profileEnergy p B z) (profileEnergy p A (nfNoise (nfLeft e) z))
      (profileEnergy p (0 : Profile W) (nfNoise (nfRight e) z))

def nfEnergyStatement : Prop :=
  ∀ (p : Parameters) (U W V : Type) [Fintype U] [DecidableEq U] [Fintype W] [DecidableEq W]
    [Fintype V] [DecidableEq V] (e : U ⊕ W ≃ V) (A : Profile U) (B : Profile V),
    nfBlock e A B → ∀ z,
    nfEnergySplit e (profileEnergy p B z) (profileEnergy p A (nfNoise (nfLeft e) z))
      (profileEnergy p (0 : Profile W) (nfNoise (nfRight e) z))

def nfPartitionStatement : Prop :=
  ∀ (U W V : Type) [Fintype U] [DecidableEq U] [Fintype W] [DecidableEq W]
    [Fintype V] [DecidableEq V] (e : U ⊕ W ≃ V) (H : Spin V → ℝ) (F : Spin U → ℝ)
    (G : Spin W → ℝ), nfEnergySplit e H F G → partition H = partition F * partition G

def nfProduct (e : U ⊕ W ≃ V) (H : Spin V → ℝ) (F : Spin U → ℝ) (G : Spin W → ℝ) : Prop :=
  ∀ σ : Spin V, (boltzmann H).toMeasure.real {σ} =
    (boltzmann F).toMeasure.real {σ ∘ nfLeft e} * (boltzmann G).toMeasure.real {σ ∘ nfRight e}

def nfProductStatement : Prop :=
  SpinKernelStatement →
  ∀ (U W V : Type) [Fintype U] [DecidableEq U] [Fintype W] [DecidableEq W]
    [Fintype V] [DecidableEq V] (e : U ⊕ W ≃ V) (H : Spin V → ℝ) (F : Spin U → ℝ)
    (G : Spin W → ℝ), nfEnergySplit e H F G → partition H = partition F * partition G →
    nfProduct e H F G

def nfFactorStatement : Prop :=
  SpinKernelStatement →
  ∀ (p : Parameters) (U W V : Type) [Fintype U] [DecidableEq U] [Fintype W] [DecidableEq W]
    [Fintype V] [DecidableEq V] (e : U ⊕ W ≃ V) (A : Profile U) (B : Profile V),
    nfBlock e A B →
    MeasurePreserving (nfNoise (nfLeft e)) (iid (Features V)).toMeasure (iid (Features U)).toMeasure ∧
    MeasurePreserving (nfNoise (nfRight e)) (iid (Features V)).toMeasure (iid (Features W)).toMeasure ∧
    ∀ z, let F := profileEnergy p A (nfNoise (nfLeft e) z)
         let G := profileEnergy p (0 : Profile W) (nfNoise (nfRight e) z)
         partition (profileEnergy p B z) = partition F * partition G ∧
         nfProduct e (profileEnergy p B z) F G ∧
         nfIsolates p (nfNoise (nfRight e) z)

end Parisi
