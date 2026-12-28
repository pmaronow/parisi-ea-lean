module
public import Parisi.CavityApproximation.Statements.Continuity

namespace Parisi.CavityApproximation.Proofs

private lemma caFSum_continuous {n : ℕ} (h : ℝ) :
    Continuous (fun y : Parisi.CaVec n => ∑ i, 2 * Real.cosh (h + y i)) := by
  refine continuous_finsetSum _ (fun i _ => ?_)
  exact continuous_const.mul
    (Real.continuous_cosh.comp (continuous_const.add (continuous_apply i)))

private lemma caFSum_pos {n : ℕ} (hn : 0 < n) (h : ℝ) (y : Parisi.CaVec n) :
    0 < ∑ i, 2 * Real.cosh (h + y i) :=
  Finset.sum_pos (fun _ _ => mul_pos two_pos (Real.cosh_pos _))
    ⟨⟨0, hn⟩, Finset.mem_univ _⟩

public theorem caFContinuous : Parisi.caFContinuousStatement := by
  intro n hn h
  have hn' : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hdiv : Continuous (fun y : Parisi.CaVec n =>
      (∑ i, 2 * Real.cosh (h + y i)) / (n : ℝ)) :=
    (caFSum_continuous (n := n) h).div_const _
  have hne : ∀ y : Parisi.CaVec n, (∑ i, 2 * Real.cosh (h + y i)) / (n : ℝ) ≠ 0 :=
    fun y => (div_pos (caFSum_pos hn h y) hn').ne'
  unfold Parisi.caF
  exact hdiv.log hne

end Parisi.CavityApproximation.Proofs
