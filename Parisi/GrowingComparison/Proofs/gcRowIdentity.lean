module
public import Parisi.GrowingComparison.Statements.High

namespace Parisi.GrowingComparison.Proofs

open Parisi

private theorem gradHi_zero_expand (d : Dim) (L : Side) (σ : Spatial.Config d L) :
    Spatial.gradHi d L σ 0 =
      ∑ y, ∑ z, Spatial.high d L 0 y *
        ((torusK d L y z - torusK d L (y + Spatial.unit d L) z) * u σ 0 1 z) := by
  simp only [Spatial.gradHi, Spatial.highField, Spatial.act, Spatial.raw, Spatial.diff]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  ring

private theorem gcRow_expand (d : Dim) (L : Side) (y : Torus d L) :
    gcRow d L y =
      ∑ z, Spatial.high d L 0 z * (torusK d L z y - torusK d L (z + Spatial.unit d L) y) :=
  rfl

public theorem gcRowIdentity : Parisi.gcRowIdentityStatement := by
  unfold Parisi.gcRowIdentityStatement
  intro d L σ
  rw [show Parisi.gcH d L σ = Spatial.gradHi d L σ 0 from rfl, gradHi_zero_expand]
  simp only [gcRow_expand, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun z _ => ?_
  ring

end Parisi.GrowingComparison.Proofs
