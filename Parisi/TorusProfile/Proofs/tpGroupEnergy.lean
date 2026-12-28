module
public import Parisi.TorusProfile.Statements.Energy

namespace Parisi.TorusProfile.Proofs

open Parisi

private theorem tpCouple_none_apply {d : Dim} {L : Side} (p : Parameters)
    (b : TPBonds d L) (z : Noise (Torus d L)) (x : Torus d L) :
    tpCouple p b z x none = Real.sqrt p.γ * z (.inl x) :=
  rfl

private theorem tpCouple_some_apply {d : Dim} {L : Side} (p : Parameters)
    (b : TPBonds d L) (z : Noise (Torus d L)) (x : Torus d L) (i : Axis d) :
    tpCouple p b z x (some i) = z (.inr (b (x, i))) :=
  rfl

public theorem tpGroupEnergy : Parisi.tpGroupEnergyStatement := by
  intro p d L b z σ
  unfold energy tpStepTerm
  simp only [tpCouple_none_apply, tpCouple_some_apply]
  rw [Finset.sum_add_distrib, Fintype.sum_prod_type]
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.mul_sum]

end Parisi.TorusProfile.Proofs
