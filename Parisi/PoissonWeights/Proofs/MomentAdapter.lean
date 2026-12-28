module
public import Parisi.PoissonWeights.Statements.Moments

namespace Parisi.PoissonWeights.Proofs

private lemma lt_pad_of_forall {r : ℕ} (m : Fin r → ℝ) (b : ℝ) (hbm : ∀ i, b < m i) :
    ∀ i < r, b < pad m i := by
  intro i hi
  have h : pad m i = m ⟨i, hi⟩ := by simp [pad, hi]
  rw [h]
  exact hbm ⟨i, hi⟩

public theorem MomentAdapter : Parisi.PoissonWeights.MomentAdapterStatement := by
  intro r m hm
  obtain ⟨h1, h2, h3⟩ := OAI.IsingPerceptron.rawCascade_total_moments r (pad m) hm
  refine ⟨h1, fun b hb hbm => ?_, fun b hb => h3 b hb⟩
  exact h2 b hb (lt_pad_of_forall m b hbm)

end Parisi.PoissonWeights.Proofs
