module
public import Parisi.Sensitivity.Statements.Energy

namespace Parisi.Sensitivity.Proofs

private theorem sensBonds_line_apply {V : Type} (a d : Parisi.Noise V)
    (hd : ∀ i, d (Sum.inl i) = 0) (r s : ℝ) (j : Parisi.Features V) :
    Parisi.sensBonds (Parisi.sensLine a d r) j =
      Parisi.sensBonds (Parisi.sensLine a d s) j + (r - s) * d j := by
  cases j with
  | inl i => simp [Parisi.sensBonds, hd i]
  | inr e =>
    simp only [Parisi.sensBonds, Parisi.sensLine, Sum.elim_inr]
    ring

private theorem sensEnergyAt_eq_sum (hIBP : Parisi.SensLinearIBPStatement)
    {V : Type} [Fintype V] [DecidableEq V] (a d : Parisi.Noise V)
    (hd : ∀ i, d (Sum.inl i) = 0) (s r : ℝ) :
    Parisi.sensEnergyAt (Parisi.sensLine a d r) =
      ∑ j, (Parisi.sensBonds (Parisi.sensLine a d s) j + (r - s) * d j) *
        Parisi.sensLine a d r j * (1 - Parisi.sensQ (Parisi.sensLine a d r) j) := by
  unfold Parisi.sensEnergyAt
  rw [hIBP V (Parisi.sensLine a d r) (Parisi.sensBonds (Parisi.sensLine a d r))]
  apply Finset.sum_congr rfl
  intro j _
  rw [sensBonds_line_apply a d hd r s j]

public theorem SensAffine : Parisi.SensAffineStatement := by
  intro hIBP V _ _ a d hd s r
  rw [sensEnergyAt_eq_sum hIBP a d hd s r]
  rw [hIBP V (Parisi.sensLine a d r) (Parisi.sensBonds (Parisi.sensLine a d s)),
    hIBP V (Parisi.sensLine a d r) d, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  ring

end Parisi.Sensitivity.Proofs
