module
public import Parisi.CavityApproximation.Statements.Moments

namespace Parisi.CavityApproximation.Proofs

private lemma caU_pos_aux (h x : ℝ) : 0 < Parisi.caU h x := by
  unfold Parisi.caU
  exact div_pos (Real.cosh_pos _) (Real.cosh_pos _)

private lemma caM_pos_aux {n : ℕ} (hn : 0 < n) (h : ℝ) (y : Parisi.CaVec n) :
    0 < Parisi.caM h y := by
  unfold Parisi.caM Parisi.caAvg
  have hsum : 0 < ∑ i, Parisi.caU h (y i) :=
    Finset.sum_pos (fun i _ => caU_pos_aux h (y i)) ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  have hn' : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  exact div_pos hsum hn'

private lemma caM_mul_aux {n : ℕ} (hn : 0 < n) (h : ℝ) (y : Parisi.CaVec n) :
    Parisi.caM h y * (2 * Real.cosh h) = (∑ i, 2 * Real.cosh (h + y i)) / n := by
  have hc : Real.cosh h ≠ 0 := (Real.cosh_pos h).ne'
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  unfold Parisi.caM Parisi.caAvg Parisi.caU
  rw [← Finset.sum_div, ← Finset.mul_sum]
  field_simp

public theorem caFactorLog : Parisi.caFactorLogStatement := by
  intro n hn h y
  have hM : Parisi.caM h y ≠ 0 := (caM_pos_aux hn h y).ne'
  have h2c : (2 * Real.cosh h) ≠ 0 := by
    have := Real.cosh_pos h
    positivity
  have hA : (∑ i, 2 * Real.cosh (h + y i)) / n = Parisi.caM h y * (2 * Real.cosh h) :=
    (caM_mul_aux hn h y).symm
  unfold Parisi.caF Parisi.Cascade.terminal
  rw [hA, Real.log_mul hM h2c]
  ring

end Parisi.CavityApproximation.Proofs
