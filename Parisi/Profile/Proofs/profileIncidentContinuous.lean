module
public import Parisi.Profile.Statements.Addition

namespace Parisi.Profile.Proofs

open Parisi.Local

private theorem continuous_sign_bool : Continuous Parisi.sign :=
  continuous_of_discreteTopology

private theorem continuous_incident_term {V : Type} [Fintype V] [DecidableEq V]
    (p : Parisi.Parameters) (K : Parisi.Profile V) (i : V) (j : Outside i) :
    Continuous (fun x : (Outside i → ℝ) × Parisi.Spin (Outside i) =>
      Real.sqrt (p.t * K i j.val) * x.1 j * Parisi.sign (x.2 j)) := by
  have h1 : Continuous (fun x : (Outside i → ℝ) × Parisi.Spin (Outside i) => x.1 j) :=
    (continuous_apply j).comp continuous_fst
  have h2 : Continuous (fun x : (Outside i → ℝ) × Parisi.Spin (Outside i) => Parisi.sign (x.2 j)) :=
    continuous_sign_bool.comp ((continuous_apply j).comp continuous_snd)
  exact (continuous_const.mul h1).mul h2

public theorem profileIncidentContinuous : Parisi.profileIncidentContinuousStatement := by
  intro p V _ _ K i
  unfold Parisi.Local.incident
  exact continuous_finsetSum Finset.univ (fun j _ => continuous_incident_term p K i j)

end Parisi.Profile.Proofs
