module
public import Parisi.TorusProfile.Statements.Disorder

@[expose] public section
noncomputable section
namespace Parisi

def tpEdgeTerm {V : Type} (p : Parameters) (K : Profile V) (z : Noise V)
    (σ : Spin V) (e : Edge V) : ℝ :=
  amplitudes p K (.inr e) * z (.inr e) * feature σ (.inr e)

def tpStepTerm {d : Dim} {L : Side} (p : Parameters) (b : TPBonds d L)
    (z : Noise (Torus d L)) (σ : Spin (Torus d L)) (q : Torus d L × Axis d) : ℝ :=
  coupling p d * (z (.inr (b q)) * sign (σ q.1) * sign (σ (q.1 + axis q.2)))

def tpSplitEnergyStatement : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (p : Parameters) (K : Profile V)
    (z : Noise V) (σ : Spin V),
    profileEnergy p K z σ =
      (∑ x, Real.sqrt p.γ * z (.inl x) * sign (σ x)) + ∑ e, tpEdgeTerm p K z σ e

def tpStepTermStatement : Prop :=
  ∀ (p : Parameters) (d : Dim) (L : Side) (b : TPBonds d L), TPOriented b →
    ∀ q, edgeEntry (torusK d L) (b q) = (2 * (d.val : ℝ))⁻¹ →
    ∀ (z : Noise (Torus d L)) (σ : Spin (Torus d L)),
      tpStepTerm p b z σ q = tpEdgeTerm p (torusK d L) z σ (b q)

def tpSumBondsStatement : Prop :=
  ∀ (p : Parameters) (d : Dim) (L : Side) (b : TPBonds d L), TPBondFacts b →
    ∀ (z : Noise (Torus d L)) (σ : Spin (Torus d L)),
      (∑ q, tpStepTerm p b z σ q) = ∑ e, tpEdgeTerm p (torusK d L) z σ e

def tpGroupEnergyStatement : Prop :=
  ∀ (p : Parameters) (d : Dim) (L : Side) (b : TPBonds d L)
    (z : Noise (Torus d L)) (σ : Spin (Torus d L)),
    energy p (tpCouple p b z) σ =
      (∑ x, Real.sqrt p.γ * z (.inl x) * sign (σ x)) + ∑ q, tpStepTerm p b z σ q

def tpEnergyStatement : Prop :=
  ∀ (p : Parameters) (d : Dim) (L : Side) (b : TPBonds d L), TPBondFacts b →
    ∀ z σ, profileEnergy p (torusK d L) z σ = energy p (tpCouple p b z) σ

def tpRealizationStatement : Prop :=
  ∀ (p : Parameters) (d : Dim) (L : Side) (b : TPBonds d L), TPBondFacts b →
    Measurable (profileKernel p (torusK d L)).realized ∧
    Measurable (gibbs (d := d) (L := L) p) ∧
    (profileKernel p (torusK d L)).realized = gibbs p ∘ tpCouple p b

def tpEnsembleStatement : Prop :=
  ∀ (p : Parameters) d L, profileEnsemble p (torusK d L) = finite p d L

end Parisi
