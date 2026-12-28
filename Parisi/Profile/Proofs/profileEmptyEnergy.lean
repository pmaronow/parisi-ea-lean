module
public import Parisi.Profile.Statements.Addition

@[expose] public section
noncomputable section
namespace Parisi.Profile.Proofs
open Parisi

private theorem edge_empty_of_isEmpty {V : Type} [IsEmpty V] (e : Edge V) : False := by
  obtain ⟨s, _⟩ := e
  induction s using Sym2.ind with
  | h x _ => exact isEmptyElim x

private theorem features_isEmpty {V : Type} [IsEmpty V] (e : Features V) : False := by
  rcases e with v | f
  · exact isEmptyElim v
  · exact edge_empty_of_isEmpty f

public theorem profileEmptyEnergy : Parisi.profileEmptyEnergyStatement := by
  unfold Parisi.profileEmptyEnergyStatement
  intro p V _ _ K hV z σ
  unfold Parisi.profileEnergy Parisi.amplitudeEnergy
  exact Finset.sum_eq_zero fun e _ => (features_isEmpty e).elim

end Parisi.Profile.Proofs
