module
public import Parisi.GramDuplication.Statements.Pivot

namespace Parisi.GramDuplication.Proofs

public theorem SwapSum : Parisi.GramDuplication.SwapSumStatement := by
  intro n hn i g
  let s : Equiv.Perm ℕ := Equiv.swap 0 i.val
  have hslt (j : ℕ) (hj : j < n) : s j < n := by
    change Equiv.swap 0 i.val j < n
    rw [Equiv.swap_apply_def]
    split_ifs <;> omega
  refine Finset.sum_bij'
    (fun j hj => (⟨s j, hslt j (Finset.mem_Ico.mp hj).2⟩ : Fin n))
    (fun k _ => s k.val) ?_ ?_ ?_ ?_ ?_
  · intro j hj
    have hj' : 1 ≤ j ∧ j < n := Finset.mem_Ico.mp hj
    apply Finset.mem_erase.mpr
    constructor
    · intro hji
      have h0 : s 0 = i.val := Equiv.swap_apply_left 0 i.val
      have hj0 : j = 0 := s.injective ((congrArg Fin.val hji).trans h0.symm)
      omega
    · exact Finset.mem_univ _
  · intro k hk
    have hk' : k ≠ i := (Finset.mem_erase.mp hk).1
    have hne : s k.val ≠ 0 := by
      intro hz
      have hsi : s i.val = 0 := Equiv.swap_apply_right 0 i.val
      have hki : k.val = i.val := s.injective (hz.trans hsi.symm)
      exact hk' (Fin.ext hki)
    have hlt : s k.val < n := hslt k.val k.isLt
    apply Finset.mem_Ico.mpr
    exact ⟨by omega, hlt⟩
  · intro j hj
    change s (s j) = j
    exact Equiv.swap_apply_self 0 i.val j
  · intro k hk
    apply Fin.ext
    exact Equiv.swap_apply_self 0 i.val k.val
  · intro j hj
    rfl

end Parisi.GramDuplication.Proofs
