module
public import Parisi.Support.Statements.Recurrence

namespace Parisi.Support.Proofs

private theorem supportSwap_lt (n k : ℕ) (hk : k < 2 * n + 1) :
    supportSwap n k < 2 * n + 1 := by
  unfold supportSwap
  rw [Equiv.swap_apply_def]
  split_ifs <;> omega

private theorem supportSwap_invol (n k : ℕ) :
    supportSwap n (supportSwap n k) = k := by
  unfold supportSwap
  exact Equiv.swap_apply_self _ _ _

private def pivotFst (n : ℕ) (j : Fin n) : Fin (2 * n + 1) :=
  ⟨supportSwap n (2 * j.val), supportSwap_lt n _ (by have := j.isLt; omega)⟩

private def pivotSnd (n : ℕ) (j : Fin n) : Fin (2 * n + 1) :=
  ⟨supportSwap n (2 * j.val + 1), supportSwap_lt n _ (by have := j.isLt; omega)⟩

public theorem SupportPivotProduct : Parisi.SupportPivotProductStatement := by
  intro f n
  refine ⟨⟨fun B => ∏ j : Fin n, (1 - f (B (pivotFst n j) (pivotSnd n j))), ?_⟩, ?_⟩
  · show Continuous (fun B : Block 1 (2 * n + 1) =>
      ∏ j : Fin n, (1 - f (B (pivotFst n j) (pivotSnd n j))))
    refine continuous_finsetProd Finset.univ (fun j _ => ?_)
    refine continuous_const.sub (f.continuous.comp ?_)
    exact ((continuous_apply (pivotSnd n j)).comp (continuous_apply (pivotFst n j)))
  · intro R
    unfold supportPairs
    simp only [Parisi.block, Parisi.supportRelabel, pivotFst, pivotSnd, ContinuousMap.coe_mk,
      supportSwap_invol]

end Parisi.Support.Proofs
