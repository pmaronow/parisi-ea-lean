module
public import Parisi.Permutations.Statements.Gibbs

@[expose] public section
noncomputable section
namespace Parisi
open Local MeasureTheory

def permRelabel {V : Type} (K : Profile V) (π : Equiv.Perm V) : Profile V :=
  fun i j => K (π i) (π j)

def PermEdgeActionStatement : Prop :=
  ∀ (V : Type) (π : Equiv.Perm V),
    ∃ ρ : Equiv.Perm (Edge V), ∀ e, (ρ e).val = Sym2.map π e.val

def PermEnergyRelabelStatement : Prop :=
  ∀ (p : Parameters) (V : Type) [Fintype V] [DecidableEq V]
      (K : Profile V) (π : Equiv.Perm V) (ρ : Equiv.Perm (Edge V)),
    (∀ e, (ρ e).val = Sym2.map π e.val) → ∀ (z : Noise V) (σ : Spin V),
    profileEnergy p (permRelabel K π) (z ∘ Equiv.sumCongr π ρ) (σ ∘ π) =
      profileEnergy p K z σ

def PermPartitionRelabelStatement : Prop :=
  ∀ (p : Parameters) (V : Type) [Fintype V] [DecidableEq V]
      (K : Profile V) (π : Equiv.Perm V),
    ∃ τ : Equiv.Perm (Features V), ∀ z : Noise V,
      partition (profileEnergy p (permRelabel K π) (z ∘ τ)) =
      partition (profileEnergy p K z)

def PermNoiseStatement : Prop :=
  ∀ (I : Type) (τ : Equiv.Perm I),
    MeasurePreserving (fun z : I → ℝ => z ∘ τ) (iid I).toMeasure (iid I).toMeasure

def PermLinearEnvelopeStatement : Prop :=
  ∀ (I : Type) [Fintype I] (c : ℝ) (a : I → ℝ),
    Integrable (fun z : I → ℝ => c + ∑ i, |a i| * |z i|) (iid I).toMeasure

def PermEnergyBoundStatement : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (a : Noise V),
    (∀ σ, Measurable (fun z => amplitudeEnergy a z σ)) ∧
    ∀ z σ, |amplitudeEnergy a z σ| ≤ ∑ i, |a i| * |z i|

def PermPartitionBoundStatement : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (H : Spin V → ℝ) (B : ℝ),
    (∀ σ, |H σ| ≤ B) →
    |Real.log (partition H)| ≤ Real.log (Fintype.card (Spin V) : ℝ) + B

def PermLogBoundStatement : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (a : Noise V),
    Measurable (fun z => Real.log (partition (amplitudeEnergy a z))) ∧
    ∀ z, |Real.log (partition (amplitudeEnergy a z))| ≤
      Real.log (Fintype.card (Spin V) : ℝ) + ∑ i, |a i| * |z i|

def PermLogIntegrableStatement : Prop :=
  ∀ (p : Parameters) (V : Type) [Fintype V] [DecidableEq V] (K : Profile V),
    Integrable (fun z => Real.log (partition (profileEnergy p K z))) (iid (Features V)).toMeasure

def PermFreeRelabelStatement : Prop :=
  ∀ (p : Parameters) (V : Type) [Fintype V] [DecidableEq V]
      (K : Profile V) (π : Equiv.Perm V),
    free (fun _ : V => p.γ) (permBonds p (permRelabel K π)) =
      free (fun _ : V => p.γ) (permBonds p K)

end Parisi
