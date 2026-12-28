module
public import Parisi.CavityApproximation.Statements.Continuity

namespace Parisi.CavityApproximation.Proofs

private lemma caU_bounds_of_abs_le (h d x : ℝ) (hR : Parisi.caRatioStatement)
    (hx : |x| ≤ d) :
    Real.exp (-d) ≤ Parisi.caU h x ∧ Parisi.caU h x ≤ Real.exp d := by
  obtain ⟨h1, h2⟩ := hR h x
  constructor
  · exact le_trans (Real.exp_le_exp.mpr (by linarith)) h1
  · exact le_trans h2 (Real.exp_le_exp.mpr hx)

private lemma caM_bounds_of_ratio {n : ℕ} (hn : 0 < n) (h d : ℝ) (y : Parisi.CaVec n)
    (hU : ∀ i, Real.exp (-d) ≤ Parisi.caU h (y i) ∧ Parisi.caU h (y i) ≤ Real.exp d) :
    Real.exp (-d) ≤ Parisi.caM h y ∧ Parisi.caM h y ≤ Real.exp d := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsum_lo : ∑ _i : Fin n, Real.exp (-d) ≤ ∑ i, Parisi.caU h (y i) :=
    Finset.sum_le_sum fun i _ => (hU i).1
  have hsum_hi : ∑ i, Parisi.caU h (y i) ≤ ∑ _i : Fin n, Real.exp d :=
    Finset.sum_le_sum fun i _ => (hU i).2
  have hc_lo : ∑ _i : Fin n, Real.exp (-d) = (n : ℝ) * Real.exp (-d) := by
    simp
  have hc_hi : ∑ _i : Fin n, Real.exp d = (n : ℝ) * Real.exp d := by
    simp
  simp only [Parisi.caM, Parisi.caAvg]
  constructor
  · rw [le_div_iff₀ hn', mul_comm]
    linarith
  · rw [div_le_iff₀ hn', mul_comm]
    linarith

public theorem caLogBox : Parisi.caLogBoxStatement := by
  intro hR hF n hn h d y hy
  have hU : ∀ i, Real.exp (-d) ≤ Parisi.caU h (y i) ∧ Parisi.caU h (y i) ≤ Real.exp d :=
    fun i => caU_bounds_of_abs_le h d (y i) hR (hy i)
  obtain ⟨hlo, hhi⟩ := caM_bounds_of_ratio hn h d y hU
  have hpos : 0 < Parisi.caM h y := lt_of_lt_of_le (Real.exp_pos _) hlo
  have hlog_lo : -d ≤ Real.log (Parisi.caM h y) := by
    have := Real.log_le_log (Real.exp_pos _) hlo
    rwa [Real.log_exp] at this
  have hlog_hi : Real.log (Parisi.caM h y) ≤ d := by
    have := Real.log_le_log hpos hhi
    rwa [Real.log_exp] at this
  have habs : |Real.log (Parisi.caM h y)| ≤ d := abs_le.mpr ⟨hlog_lo, hlog_hi⟩
  have hFe : Parisi.caF h y = Parisi.Cascade.terminal h + Real.log (Parisi.caM h y) :=
    hF n hn h y
  rw [hFe]
  calc |Parisi.Cascade.terminal h + Real.log (Parisi.caM h y)|
      ≤ |Parisi.Cascade.terminal h| + |Real.log (Parisi.caM h y)| := abs_add_le _ _
    _ ≤ |Parisi.Cascade.terminal h| + d := by linarith

end Parisi.CavityApproximation.Proofs
