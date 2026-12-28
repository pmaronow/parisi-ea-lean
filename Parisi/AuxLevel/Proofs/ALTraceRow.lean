module
public import Parisi.AuxLevel.Statements.Observables

namespace Parisi.AuxLevel.Proofs

open Parisi Parisi.Spatial

private theorem centered_symm_of_isProjection (d : Dim) (L : Side)
    (hD : IsProjection (centered d L)) :
    ∀ x y, centered d L x y = centered d L y x :=
  hD.1

private theorem centered_sum_mul_eq (d : Dim) (L : Side)
    (hD : IsProjection (centered d L)) (y z : Torus d L) :
    ∑ x, centered d L x y * centered d L x z = centered d L y z := by
  have h : ∑ w, centered d L y w * centered d L w z = centered d L y z :=
    congrFun (congrFun hD.2.1 y) z
  rw [← h]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [centered_symm_of_isProjection d L hD x y]

private theorem trace_row_eq (d : Dim) (L : Side) (hD : IsProjection (centered d L))
    (σ : Spin (Torus d L)) (M : Mat d L) :
    projectedTrace σ M = ∑ x, ip (alRow σ x) (act M (alRow σ x)) := by
  have hR : ∀ x, ip (alRow σ x) (act M (alRow σ x)) =
      ∑ y, ∑ z, sign (σ y) * sign (σ z) * M y z * (centered d L x y * centered d L x z) := by
    intro x
    show ∑ y, (sign (σ y) * centered d L x y) *
        (∑ z, M y z * (sign (σ z) * centered d L x z)) = _
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    ring
  have hstep : ∑ x, ∑ y, ∑ z,
      sign (σ y) * sign (σ z) * M y z * (centered d L x y * centered d L x z)
      = ∑ y, ∑ z, sign (σ y) * sign (σ z) * M y z * centered d L y z := by
    conv_lhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    conv_lhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [← Finset.mul_sum, centered_sum_mul_eq d L hD y z]
  have hL : projectedTrace σ M =
      ∑ y, ∑ z, sign (σ y) * sign (σ z) * M y z * centered d L y z := by
    show ∑ x, ∑ y, centered d L x y * sign (σ y) * M y x * sign (σ x) = _
    conv_lhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [centered_symm_of_isProjection d L hD z y]
    ring
  rw [hL, ← hstep]
  exact Finset.sum_congr rfl fun x _ => (hR x).symm

public theorem ALTraceRow : Parisi.ALTraceRowStatement := by
  unfold Parisi.ALTraceRowStatement Parisi.alTraceRule
  intro d L hS σ M
  exact trace_row_eq d L hS.2.2.2.2.2.1 σ M

end Parisi.AuxLevel.Proofs
