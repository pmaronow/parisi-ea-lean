module
public import Parisi.PoissonWeights.Statements.Moments

namespace Parisi.PoissonWeights.Proofs

private lemma pad_eq_of_lt {r : ℕ} (m : Fin r → ℝ) {i : ℕ} (hi : i < r) :
    Parisi.PoissonWeights.pad m i = m ⟨i, hi⟩ := by
  simp [Parisi.PoissonWeights.pad, hi]

public theorem Exponents : Parisi.PoissonWeights.ExponentsStatement := by
  unfold Parisi.PoissonWeights.ExponentsStatement
  intro r m hm
  unfold Parisi.Cascade.ValidLevels at hm
  obtain ⟨hmono, hmem⟩ := hm
  unfold OAI.IsingPerceptron.CascadeExponents
  refine ⟨fun i hi => ?_, fun i j hij hj => ?_⟩
  · rw [pad_eq_of_lt m hi]
    exact Set.mem_Ioo.mp (hmem _)
  · rw [pad_eq_of_lt m (Nat.lt_trans hij hj), pad_eq_of_lt m hj]
    exact hmono (Fin.mk_lt_mk.mpr hij)

end Parisi.PoissonWeights.Proofs
