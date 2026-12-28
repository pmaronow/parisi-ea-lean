module
public import Parisi.LocalChain.Statements.High

namespace Parisi.LocalChain.Proofs

public theorem LCHighSwap : Parisi.LCHighSwapStatement := by
  intro d L c v x y
  by_cases h : x = y
  · subst h
    simp [Parisi.Spatial.ip, Equiv.swap_self]
  · unfold Parisi.Spatial.ip
    rw [← Finset.sum_sub_distrib]
    rw [Finset.sum_eq_add x y h]
    · simp only [Function.comp_apply, Equiv.swap_apply_left, Equiv.swap_apply_right]
      ring
    · intro z _ hz
      simp only [Function.comp_apply]
      rw [Equiv.swap_apply_of_ne_of_ne hz.1 hz.2]
      ring
    · intro hx
      exact absurd (Finset.mem_univ x) hx
    · intro hy
      exact absurd (Finset.mem_univ y) hy

end Parisi.LocalChain.Proofs

public theorem _root_.Parisi.LCHighSwap : Parisi.LCHighSwapStatement :=
  Parisi.LocalChain.Proofs.LCHighSwap
