module
public import Parisi.Retention.Statements.Integration

namespace Parisi.Retention.Proofs

private lemma abs_sub_eq_affine (a P : ℝ) :
    |a - P| = 2 * max (P - a) 0 + 1 * a + (-P) := by
  rcases le_total a P with h | h
  · rw [abs_of_nonpos (show a - P ≤ 0 by linarith),
      max_eq_left (show (0 : ℝ) ≤ P - a by linarith)]
    ring
  · rw [abs_of_nonneg (show 0 ≤ a - P by linarith),
      max_eq_right (show P - a ≤ 0 by linarith)]
    ring

private lemma distinguished_affine {V : Type} [Fintype V] [DecidableEq V]
    (α a b c : ℝ) (f g : Finset V → ℝ) :
    Parisi.Local.distinguished α (fun s => a * f s + b * g s + c) =
      a * Parisi.Local.distinguished α f + b * Parisi.Local.distinguished α g +
        c * Parisi.Local.distinguished α (fun _ : Finset V => 1) := by
  unfold Parisi.Local.distinguished
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  split_ifs <;> ring

public theorem retentionGapBalance : Parisi.retentionGapBalanceStatement := by
  intro p X α hmass
  have key : ∀ s : Finset X.V,
      |Parisi.Local.increment p (Parisi.Local.retained X.K α s) - Parisi.Local.optimum p| =
        2 * max (Parisi.Local.optimum p - Parisi.Local.increment p (Parisi.Local.retained X.K α s)) 0
          + 1 * Parisi.Local.increment p (Parisi.Local.retained X.K α s)
          + (-Parisi.Local.optimum p) :=
    fun s => abs_sub_eq_affine _ _
  calc Parisi.Local.meanGap p X.K α
      = Parisi.Local.distinguished α (fun s =>
          2 * max (Parisi.Local.optimum p - Parisi.Local.increment p (Parisi.Local.retained X.K α s)) 0
            + 1 * Parisi.Local.increment p (Parisi.Local.retained X.K α s)
            + (-Parisi.Local.optimum p)) := by
        unfold Parisi.Local.meanGap
        simp only [key]
    _ = 2 * Parisi.Local.distinguished α (fun s =>
          max (Parisi.Local.optimum p - Parisi.Local.increment p (Parisi.Local.retained X.K α s)) 0)
        + 1 * Parisi.Local.distinguished α (fun s =>
          Parisi.Local.increment p (Parisi.Local.retained X.K α s))
        + (-Parisi.Local.optimum p) * Parisi.Local.distinguished α (fun _ : Finset X.V => 1) :=
        distinguished_affine _ _ _ _ _ _
    _ = 2 * Parisi.retentionMeanDeficit p X.K α + Parisi.Local.meanIncrement p X.K α
        - Parisi.Local.optimum p := by
        rw [hmass]
        simp only [Parisi.retentionMeanDeficit, Parisi.Local.meanIncrement]
        ring

end Parisi.Retention.Proofs
