module
public import Parisi.Concavity.Statements.Model

namespace Parisi.Concavity.Proofs

open Parisi

private theorem ccFeatures_edge {V : Type} [DecidableEq V] (σ : Spin V) (a : Sym2 V)
    (ha : ¬ a.IsDiag) :
    ∏ x ∈ a.toFinset, SpinGlass.spin σ x = edgeSign σ ⟨a, ha⟩ := by
  revert ha
  induction a using Sym2.inductionOn with
  | _ x y =>
    intro ha
    have hxy : x ≠ y := fun h => ha (Sym2.mk_isDiag_iff.mpr h)
    rw [Sym2.toFinset_mk_eq, Finset.prod_pair hxy]
    rfl

public theorem CcFeatures : Parisi.CcFeaturesStatement := by
  unfold CcFeaturesStatement
  intro V _ σ k
  rcases k with i | ⟨a, ha⟩
  · show ∏ x ∈ ({i} : Finset V), SpinGlass.spin σ x = sign (σ i)
    rw [Finset.prod_singleton]
    rfl
  · exact ccFeatures_edge σ a ha

end Parisi.Concavity.Proofs
