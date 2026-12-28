module
public import Parisi.PinProducts.Statements.Observables

namespace Parisi.PinProducts.Proofs

open scoped Classical
open Parisi Parisi.Spatial Parisi.PP

variable {d : Dim} {L : Side}

private theorem atomSum_term {k : ℕ} (T : Fin k → Finset (Torus d L))
    (last : Finset (Torus d L)) (g : Law (Spin (Torus d L)))
    (σ : Fin k → Spin (Torus d L)) :
    (∏ l, character (T l) (σ l)) * PP.tupleMass last σ g =
      avg g last * ∏ l, (mass g (σ l) * character (T l) (σ l)) := by
  unfold PP.tupleMass
  rw [Finset.prod_mul_distrib]
  ring

private theorem prod_avg {k : ℕ} (T : Fin k → Finset (Torus d L))
    (g : Law (Spin (Torus d L))) :
    (∑ σ : Fin k → Spin (Torus d L), ∏ l, (mass g (σ l) * character (T l) (σ l))) =
      ∏ l, avg g (T l) := by
  unfold avg
  exact (Fintype.prod_sum (fun (l : Fin k) (s : Spin (Torus d L)) =>
    mass g s * character (T l) s)).symm

public theorem PPAtomSum : Parisi.PPAtomSumStatement := by
  intro d L k T last g
  unfold PP.means
  rw [Finset.sum_congr rfl (fun σ _ => atomSum_term T last g σ), ← Finset.mul_sum,
    prod_avg T g]

end Parisi.PinProducts.Proofs
