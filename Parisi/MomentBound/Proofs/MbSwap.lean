module
public import Parisi.MomentBound.Statements.Rows

namespace Parisi.MomentBound.Proofs

private theorem swap_sum_aux {T : Type} [Fintype T] [DecidableEq T]
    (f g : T → ℝ) (a b : T) :
    ∑ z, f z * g z - ∑ z, f z * g (Equiv.swap a b z) = (f a - f b) * (g a - g b) := by
  rw [← Finset.sum_sub_distrib]
  by_cases hab : a = b
  · subst hab
    simp
  · rw [Finset.sum_eq_add_of_mem a b (Finset.mem_univ _) (Finset.mem_univ _) hab]
    · simp only [Equiv.swap_apply_left, Equiv.swap_apply_right]
      ring
    · intro c _ hc
      simp only [Equiv.swap_apply_of_ne_of_ne hc.1 hc.2, sub_self]

public theorem MbSwap : Parisi.MbSwapStatement := by
  intro d L hrep σ x s y
  have hsecond : Parisi.Spatial.swapTest y (y + s) (fun τ => Parisi.mbX d L τ x) σ
      = ∑ z, Parisi.mbCoeff x z * Parisi.u σ 0 1 (Equiv.swap y (y + s) z) :=
    hrep (fun i => σ i ∘ Equiv.swap y (y + s)) x
  rw [Parisi.mbChange, hsecond, hrep σ x]
  exact swap_sum_aux (Parisi.mbCoeff x) (Parisi.u σ 0 1) y (y + s)

end Parisi.MomentBound.Proofs
