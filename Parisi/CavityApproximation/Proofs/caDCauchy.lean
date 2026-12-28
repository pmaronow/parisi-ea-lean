module
public import Parisi.CavityApproximation.Statements.LimitDerivative

namespace Parisi.CavityApproximation.Proofs

open Filter Set Topology

private lemma caDCauchy_pair (D : ℕ → ℝ → ℝ) (r : ℕ → ℝ)
    (hD : ∀ m n : ℕ, 0 < n → n < m → ∀ x u : ℝ, 0 < u →
      |D n x - D m x| ≤ u + 2 * r n / u)
    (ε : ℝ) (hε : 0 < ε) (N : ℕ) (hN : ∀ k : ℕ, N ≤ k → r k < ε ^ 2 / 8)
    (n m : ℕ) (x : ℝ) (hn : 0 < n) (hnm : n < m) (hnN : N ≤ n) :
    |D n x - D m x| < ε := by
  have hu : (0 : ℝ) < ε / 2 := by linarith
  have h1 : |D n x - D m x| ≤ ε / 2 + 2 * r n / (ε / 2) := hD m n hn hnm x (ε / 2) hu
  have h2 : r n < ε ^ 2 / 8 := hN n hnN
  have h3 : 2 * r n / (ε / 2) < ε / 2 := by
    rw [div_lt_iff₀ hu]
    nlinarith
  linarith

public theorem caDCauchy : Parisi.caDCauchyStatement := by
  unfold Parisi.caDCauchyStatement
  intro D r hr hD
  rw [Metric.uniformCauchySeqOn_iff]
  intro ε hε
  have hev : ∀ᶠ k in atTop, r k < ε ^ 2 / 8 :=
    hr.eventually (gt_mem_nhds (by positivity))
  obtain ⟨N, hN⟩ := eventually_atTop.1 hev
  refine ⟨max N 1, fun m hm n hn x _ => ?_⟩
  have hmN : N ≤ m := le_trans (le_max_left _ _) hm
  have hnN : N ≤ n := le_trans (le_max_left _ _) hn
  have hm1 : 0 < m := lt_of_lt_of_le one_pos (le_trans (le_max_right _ _) hm)
  have hn1 : 0 < n := lt_of_lt_of_le one_pos (le_trans (le_max_right _ _) hn)
  rcases lt_trichotomy m n with h | h | h
  · rw [Real.dist_eq]
    exact caDCauchy_pair D r hD ε hε N hN m n x hm1 h hmN
  · subst h
    rw [dist_self]
    exact hε
  · rw [Real.dist_eq, abs_sub_comm]
    exact caDCauchy_pair D r hD ε hε N hN n m x hn1 h hnN

end Parisi.CavityApproximation.Proofs
