module
public import Parisi.Sensitivity.Statements.Energy

namespace Parisi.Sensitivity.Proofs

private theorem sensExplicit_term {V : Type} [Fintype V] [DecidableEq V]
    (a d : Parisi.Noise V) (hd : ∀ i, d (Sum.inl i) = 0)
    (hQ : ∀ j : Parisi.Features V, 0 ≤ Parisi.sensQ a j ∧ Parisi.sensQ a j ≤ 1)
    (j : Parisi.Features V) :
    |d j * a j * (1 - Parisi.sensQ a j)| ≤ |Parisi.sensBonds a j| * |d j| := by
  rcases j with i | e
  · simp [hd i]
  · obtain ⟨h0, h1⟩ := hQ (Sum.inr e)
    have hb : Parisi.sensBonds a (Sum.inr e) = a (Sum.inr e) := rfl
    have h1' : |1 - Parisi.sensQ a (Sum.inr e)| ≤ 1 := by
      rw [abs_le]
      constructor <;> linarith
    rw [hb, abs_mul, abs_mul]
    calc _ ≤ |d (Sum.inr e)| * |a (Sum.inr e)| * 1 :=
          mul_le_mul_of_nonneg_left h1' (by positivity)
      _ = |a (Sum.inr e)| * |d (Sum.inr e)| := by ring

public theorem SensExplicitStep : Parisi.SensExplicitStepStatement := by
  intro hMag hIBP V _ _ a d hd
  have hQ : ∀ j : Parisi.Features V, 0 ≤ Parisi.sensQ a j ∧ Parisi.sensQ a j ≤ 1 := by
    intro j
    obtain ⟨-, -, -, -, h0, h1⟩ := hMag V a j
    exact ⟨h0, h1⟩
  rw [hIBP V a d]
  calc |∑ j, d j * a j * (1 - Parisi.sensQ a j)|
      ≤ ∑ j, |d j * a j * (1 - Parisi.sensQ a j)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j, |Parisi.sensBonds a j| * |d j| :=
        Finset.sum_le_sum fun j _ => sensExplicit_term a d hd hQ j
    _ ≤ Real.sqrt (∑ j, |Parisi.sensBonds a j| ^ 2) * Real.sqrt (∑ j, |d j| ^ 2) :=
        Real.sum_mul_le_sqrt_mul_sqrt _ _ _
    _ = Real.sqrt (Parisi.Local.sqNorm (Parisi.sensBonds a)) *
          Real.sqrt (Parisi.Local.sqNorm d) := by
        simp only [sq_abs, Parisi.Local.sqNorm]

end Parisi.Sensitivity.Proofs
