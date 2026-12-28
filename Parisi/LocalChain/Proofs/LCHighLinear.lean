module
public import Parisi.LocalChain.Statements.High

namespace Parisi.LocalChain.Proofs

private theorem lcHigh_sum_swap {T : Type} [Fintype T] [AddCommGroup T]
    (H K : T → T → ℝ) (s c : T) (v : T → ℝ) :
    ∑ w, H c w * (∑ y, K w y * v y - ∑ y, K (w + s) y * v y)
      = ∑ y, (∑ z, H c z * (K z y - K (z + s) y)) * v y := by
  have h1 : ∀ w, H c w * (∑ y, K w y * v y - ∑ y, K (w + s) y * v y)
      = ∑ y, H c w * ((K w y - K (w + s) y) * v y) := by
    intro w
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    ring
  have h2 : ∀ y, (∑ z, H c z * (K z y - K (z + s) y)) * v y
      = ∑ z, H c z * ((K z y - K (z + s) y) * v y) := by
    intro y
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun z _ => ?_
    ring
  simp only [h1, h2]
  exact Finset.sum_comm

public theorem LCHighLinear : Parisi.LCHighLinearStatement := by
  intro d L S σ x
  simp only [Parisi.Spatial.Shift.field, Parisi.Spatial.highField, Parisi.Spatial.raw,
    Parisi.Spatial.act, Parisi.Spatial.diff, Parisi.lcHighMatrix, Parisi.Spatial.mul,
    Parisi.Spatial.ip]
  exact lcHigh_sum_swap (Parisi.Spatial.high d L) (Parisi.torusK d L) S.s (x + S.b)
    (Parisi.u σ S.a S.a')

end Parisi.LocalChain.Proofs

public theorem Parisi.LCHighLinear : Parisi.LCHighLinearStatement :=
  Parisi.LocalChain.Proofs.LCHighLinear
