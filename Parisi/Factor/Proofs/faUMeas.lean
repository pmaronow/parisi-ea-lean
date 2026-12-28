module
public import Parisi.Factor.Statements.Observables

namespace Parisi.Factor.Proofs

open MeasureTheory

private theorem faU_coord_measurable {V : Type} (n : ℕ) (r : Parisi.Local.Pairs n × V) :
    Measurable (fun σ : ℕ → Parisi.Spin V =>
      decide (σ r.1.val.1.val r.2 = σ r.1.val.2.val r.2)) := by
  have h1 : Measurable (fun σ : ℕ → Parisi.Spin V => σ r.1.val.1.val r.2) :=
    (measurable_pi_apply r.2).comp (measurable_pi_apply r.1.val.1.val)
  have h2 : Measurable (fun σ : ℕ → Parisi.Spin V => σ r.1.val.2.val r.2) :=
    (measurable_pi_apply r.2).comp (measurable_pi_apply r.1.val.2.val)
  have h3 : Measurable (fun p : Bool × Bool => decide (p.1 = p.2)) :=
    measurable_of_finite _
  exact h3.comp (h1.prodMk h2)

public theorem faUMeas : Parisi.faUMeasStatement := by
  intro V _ _ n
  refine measurable_pi_iff.mpr (fun r => ?_)
  exact faU_coord_measurable n r

end Parisi.Factor.Proofs
