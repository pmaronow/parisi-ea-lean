module
public import Parisi.ExchangeScore.Statements.Finite

namespace Parisi.ExchangeScore.Proofs

open scoped Classical

private lemma energy_line {d : Parisi.Dim} {L : Parisi.Side} (h : Parisi.XsH d L)
    (y : Parisi.XsY d L) (j : Parisi.XsJ d L) (r : ℝ) (c : Parisi.XsSpin d L) :
    Parisi.xsEnergy h (Parisi.xsLine y j r) c
      = Parisi.xsEnergy h y c + r * Parisi.feature c j := by
  have hs : ∀ k : Parisi.XsJ d L,
      Parisi.xsLine y j r k * Parisi.feature c k
        = y k * Parisi.feature c k + r * (if k = j then Parisi.feature c j else 0) := by
    intro k
    unfold Parisi.xsLine
    by_cases hk : k = j
    · subst hk
      simp only [Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, ↓reduceIte]
      ring
    · simp [hk]
  have hsum : ∑ k : Parisi.XsJ d L, r * (if k = j then Parisi.feature c j else 0)
      = r * Parisi.feature c j := by
    rw [← Finset.mul_sum]
    simp
  unfold Parisi.xsEnergy
  simp only [hs]
  rw [Finset.sum_add_distrib, hsum]
  ring

public theorem XsWeightLine : Parisi.XsWeightLineStatement := by
  unfold Parisi.XsWeightLineStatement
  intro d L B h y j c
  by_cases hc : c ∈ Parisi.pinEvent B
  · have e1 : (fun r : ℝ => Parisi.xsWeight B (Parisi.xsEnergy h (Parisi.xsLine y j r)) c)
        = fun r : ℝ => Real.exp (Parisi.xsEnergy h y c + r * Parisi.feature c j) := by
      funext r
      simp only [Parisi.xsWeight, hc, ↓reduceIte, energy_line]
    have e2 : Parisi.xsWeight B (Parisi.xsEnergy h y) c
        = Real.exp (Parisi.xsEnergy h y c) := by
      simp only [Parisi.xsWeight, hc, ↓reduceIte]
    rw [e1, e2]
    have h1 := (((hasDerivAt_id' (0 : ℝ)).mul_const (Parisi.feature c j)).const_add
      (Parisi.xsEnergy h y c)).exp
    exact h1.congr_deriv (by simp)
  · have e1 : (fun r : ℝ => Parisi.xsWeight B (Parisi.xsEnergy h (Parisi.xsLine y j r)) c)
        = fun _ : ℝ => (0 : ℝ) := by
      funext r
      simp only [Parisi.xsWeight, hc, ↓reduceIte]
    have e2 : Parisi.xsWeight B (Parisi.xsEnergy h y) c * Parisi.feature c j = 0 := by
      simp only [Parisi.xsWeight, hc, ↓reduceIte, zero_mul]
    rw [e1, e2]
    exact hasDerivAt_const _ _

end Parisi.ExchangeScore.Proofs
