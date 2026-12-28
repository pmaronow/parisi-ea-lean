module
public import Parisi.Factor.Statements.Law

namespace Parisi.Factor.Proofs

open MeasureTheory
open Parisi

private theorem faX_feature_measurable {V : Type} [Fintype V] [DecidableEq V]
    (j : Features V) : Measurable (fun σ : Spin V => feature σ j) :=
  measurable_of_countable _

private theorem faX_first_spin_measurable {V : Type} :
    Measurable (fun ω : FaSample V => ω.2 0) :=
  (measurable_pi_apply 0).comp measurable_snd

private theorem faX_disorder_coord_measurable {V : Type} (j : Features V) :
    Measurable (fun ω : FaSample V => ω.1 j) :=
  (measurable_pi_apply j).comp measurable_fst

public theorem faXMeas : Parisi.faXMeasStatement := by
  intro V _ _
  refine measurable_pi_iff.mpr fun j => ?_
  have h2 : Measurable (fun ω : FaSample V => feature (ω.2 0) j) :=
    (faX_feature_measurable j).comp faX_first_spin_measurable
  exact h2.mul (faX_disorder_coord_measurable j)

end Parisi.Factor.Proofs
