module
public import Parisi.RetentionIdentity.Statements.Sampling

namespace Parisi.RetentionIdentity.Proofs

open Parisi Parisi.Local

private theorem bernoulliMass_eq_prod_ite (V : Type) [Fintype V] [DecidableEq V]
    (a : ℝ) (s : Finset V) :
    bernoulliMass a s = ∏ i : V, if i ∈ s then a else 1 - a := by
  have h1 : Finset.univ.filter (fun i : V => i ∈ s) = s := by
    ext i
    simp
  have h2 : Finset.univ.filter (fun i : V => ¬ (i ∈ s)) = sᶜ := by
    ext i
    simp
  rw [Finset.prod_ite, h1, h2, Finset.prod_const, Finset.prod_const, Finset.card_compl]
  unfold bernoulliMass
  rfl

public theorem riMassProduct : Parisi.riMassProductStatement := by
  unfold Parisi.riMassProductStatement
  intro V _ _ a s
  exact bernoulliMass_eq_prod_ite V a s

end Parisi.RetentionIdentity.Proofs
