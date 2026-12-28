module
public import Parisi.RetentionIdentity.Statements.Scale

@[expose] public section
noncomputable section
namespace Parisi.RetentionIdentity.Proofs

open Parisi

private theorem riVarianceSign_sym2_lift_nonneg {V : Type} {K : Profile V} (hK : ValidProfile K)
    (s : Sym2 V) :
    0 ≤ Sym2.lift ⟨fun i j => (K i j + K j i) / 2, fun _ _ => by simp only [add_comm]⟩ s := by
  induction s using Sym2.ind with
  | _ i j =>
    rw [Sym2.lift_mk]
    exact div_nonneg (add_nonneg (hK.2.1 i j) (hK.2.1 j i)) zero_le_two

private theorem riVarianceSign_edgeEntry_nonneg {V : Type} {K : Profile V} (hK : ValidProfile K)
    (e : Edge V) : 0 ≤ edgeEntry K e :=
  riVarianceSign_sym2_lift_nonneg hK e.val

public theorem riVarianceSign : Parisi.riVarianceSignStatement := by
  intro V p K hK e
  unfold riVariance
  exact mul_nonneg p.ht.le (riVarianceSign_edgeEntry_nonneg hK e)

end Parisi.RetentionIdentity.Proofs
