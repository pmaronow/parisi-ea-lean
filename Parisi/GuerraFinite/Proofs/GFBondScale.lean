module
public import Parisi.GuerraFinite.Statements.Covariance

namespace Parisi.GuerraFinite.Proofs

private theorem gfBondScale_edge (V : Type) [Fintype V] [DecidableEq V] (p : Parameters)
    (σ τ : Spin V) :
    (∑ e : Edge V, Parisi.gfBondRow p σ (Sum.inl e) * Parisi.gfBondRow p τ (Sum.inl e)) =
      p.t / Fintype.card V * (∑ e : Edge V, Parisi.edgeSign σ e * Parisi.edgeSign τ e) := by
  have hA : Real.sqrt (p.t / Fintype.card V) * Real.sqrt (p.t / Fintype.card V) =
      p.t / Fintype.card V :=
    Real.mul_self_sqrt (div_nonneg p.ht.le (Nat.cast_nonneg _))
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  simp only [Parisi.gfBondRow, Sum.elim_inl]
  calc _ = (Real.sqrt (p.t / Fintype.card V) * Real.sqrt (p.t / Fintype.card V)) *
        (Parisi.edgeSign σ e * Parisi.edgeSign τ e) := by ring
    _ = _ := by rw [hA]

private theorem gfBondScale_unit (V : Type) [Fintype V] (p : Parameters) (σ τ : Spin V) :
    (∑ u : Unit, Parisi.gfBondRow p σ (Sum.inr u) * Parisi.gfBondRow p τ (Sum.inr u)) =
      p.t / 2 := by
  have hB : Real.sqrt (p.t / 2) * Real.sqrt (p.t / 2) = p.t / 2 :=
    Real.mul_self_sqrt (div_nonneg p.ht.le (by norm_num))
  rw [Fintype.sum_unique]
  simp only [Parisi.gfBondRow, Sum.elim_inr]
  exact hB

public theorem GFBondScale : Parisi.GFBondScaleStatement := by
  unfold Parisi.GFBondScaleStatement
  intro V instF instD p σ τ
  rw [Fintype.sum_sum_type, gfBondScale_edge V p σ τ, gfBondScale_unit V p σ τ]

end Parisi.GuerraFinite.Proofs
