module
public import Parisi.Susceptibility.Statements.Estimates

namespace Parisi.Susceptibility.Proofs

private theorem chiException_rest {V : Type} [Fintype V] [DecidableEq V] (o : V) (g : V → ℝ) (δ : ℝ)
    (hδ : 0 ≤ δ) (hz : ∀ z, z ≠ o → |g z| ≤ δ) :
    |∑ z ∈ Finset.univ.erase o, g z| ≤ (Fintype.card V : ℝ) * δ := by
  have hsum : ∑ z ∈ Finset.univ.erase o, |g z| ≤
      ((Finset.univ.erase o).card : ℝ) * δ := by
    have h := Finset.sum_le_card_nsmul (Finset.univ.erase o) (fun z => |g z|) δ
      (fun z hz' => hz z (Finset.ne_of_mem_erase hz'))
    rwa [nsmul_eq_mul] at h
  have hcard : ((Finset.univ.erase o).card : ℝ) ≤ (Fintype.card V : ℝ) := by
    exact_mod_cast Finset.card_le_univ (Finset.univ.erase o)
  exact (Finset.abs_sum_le_sum_abs _ _).trans
    (hsum.trans (mul_le_mul_of_nonneg_right hcard hδ))

public theorem chiException : Parisi.chiExceptionStatement := by
  intro V _ o g δ B hδ hB hz
  classical
  have hsplit : ∑ z, g z = g o + ∑ z ∈ Finset.univ.erase o, g z :=
    (Finset.add_sum_erase Finset.univ g (Finset.mem_univ o)).symm
  rw [hsplit]
  calc |g o + ∑ z ∈ Finset.univ.erase o, g z|
      ≤ |g o| + |∑ z ∈ Finset.univ.erase o, g z| := abs_add_le _ _
    _ ≤ B + (Fintype.card V : ℝ) * δ :=
        add_le_add hB (chiException_rest o g δ hδ hz)

end Parisi.Susceptibility.Proofs
