module
public import Parisi.CascadeSamples.Statements.Array

namespace Parisi.CascadeSamples.Proofs

open Parisi.Cascade OAI.IsingPerceptron

private lemma truncateB_extendB {r : ℕ} (m : Fin r → ℝ) :
    truncateB r (extendB m) = m := by
  funext i
  simp [truncateB, extendB, i.isLt]

private lemma extendB_of_lt {r : ℕ} (m : Fin r → ℝ) (i : ℕ) (h : i < r) :
    extendB m i = m ⟨i, h⟩ := by
  simp [extendB, h]

public theorem Exponents : Parisi.CascadeSamples.ExponentsStatement := by
  unfold Parisi.CascadeSamples.ExponentsStatement
  intro r m hm
  unfold ValidLevels at hm
  obtain ⟨hmono, hint⟩ := hm
  refine ⟨truncateB_extendB m, ?_⟩
  unfold CascadeExponents
  constructor
  · intro i hi
    rw [extendB_of_lt m i hi]
    exact hint ⟨i, hi⟩
  · intro i j hij hj
    rw [extendB_of_lt m i (Nat.lt_trans hij hj), extendB_of_lt m j hj]
    exact hmono (show (⟨i, Nat.lt_trans hij hj⟩ : Fin r) < ⟨j, hj⟩ from hij)

end Parisi.CascadeSamples.Proofs
