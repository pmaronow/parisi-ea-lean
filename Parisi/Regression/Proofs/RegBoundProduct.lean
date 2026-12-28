module
public import Parisi.Regression.Statements.Tests

namespace Parisi.Regression.Proofs

open MeasureTheory

private lemma regBounded_mul_aux {X : Type} [MeasurableSpace X] (c w : X → ℂ) (M N : ℝ)
    (hc : Parisi.regBounded c M) (hw : Parisi.regBounded w N) :
    Parisi.regBounded (fun x => c x * w x) (M * N) := by
  obtain ⟨hcm, hM, hcb⟩ := hc
  obtain ⟨hwm, hN, hwb⟩ := hw
  refine ⟨hcm.mul hwm, mul_nonneg hM hN, fun x => ?_⟩
  rw [norm_mul]
  exact mul_le_mul (hcb x) (hwb x) (norm_nonneg _) hM

public theorem RegBoundProduct : Parisi.RegBoundProductStatement := by
  intro p C s n F ω M hc hw
  have h := regBounded_mul_aux _ _ (2 * M) (2 * (n : ℝ)) hc hw
  have e : (2 * M) * (2 * (n : ℝ)) = 4 * (n : ℝ) * M := by ring
  rw [e] at h
  exact h

end Parisi.Regression.Proofs
