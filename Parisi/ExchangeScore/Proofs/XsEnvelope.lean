module
public import Parisi.ExchangeScore.Statements.Finite

namespace Parisi.ExchangeScore.Proofs

open MeasureTheory Parisi Parisi.Spatial

private theorem xsMean_abs_le_of_bound {d : Dim} {L : Side} (G : Law (XsSpin d L))
    (F : Test d L) {M : ℝ} (hF : ∀ σ, |F σ| ≤ M) : |xsMean G F| ≤ M := by
  have hb : ∀ᵐ σ ∂(replicas G).toMeasure, ‖F σ‖ ≤ M :=
    ae_of_all _ fun σ => by rw [Real.norm_eq_abs]; exact hF σ
  have h := norm_integral_le_of_norm_le_const hb
  rw [Real.norm_eq_abs] at h
  simpa [xsMean] using h

private theorem xsEval_abs_le_of_bound {d : Dim} {L : Side} (B : Finset (Torus d L))
    (h : XsH d L) (F : Test d L) {M : ℝ} (hF : ∀ σ, |F σ| ≤ M) (y : XsY d L) :
    |xsEval B h F y| ≤ M :=
  xsMean_abs_le_of_bound (xsCond B (xsEnergy h y)) F hF

private theorem le_envelope_of_le {I : Type} [Fintype I] {C X : ℝ} (hC : 0 ≤ C) (hX : X ≤ C)
    (x : I → ℝ) : X ≤ Parisi.Local.envelope C x := by
  have hS : 0 ≤ ∑ i, |x i| := Finset.sum_nonneg fun i _ => abs_nonneg _
  have h1 : C ≤ C * (1 + ∑ i, |x i|) := by
    rw [mul_add, mul_one]
    linarith [mul_nonneg hC hS]
  have h2 : Real.exp C ≤ Real.exp (C * (1 + ∑ i, |x i|)) := Real.exp_le_exp.mpr h1
  have h3 : C + 1 ≤ Real.exp C := Real.add_one_le_exp C
  unfold Parisi.Local.envelope
  linarith

public theorem XsEnvelope : Parisi.XsEnvelopeStatement := by
  unfold Parisi.XsEnvelopeStatement
  intro d L B h n U hU hJ hIns
  unfold xsNice at hU
  obtain ⟨_, ⟨M, hM0, hMb⟩, _⟩ := hU
  unfold xsJets at hJ
  have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have hA : 0 ≤ 2 * (n : ℝ) * M + 4 * (n : ℝ) * ((n : ℝ) + 1) * M := by
    nlinarith [mul_nonneg hn hM0, mul_nonneg (mul_nonneg hn hn) hM0]
  have hC : 0 < 1 + M + (2 * (n : ℝ) * M + 4 * (n : ℝ) * ((n : ℝ) + 1) * M) := by
    linarith
  unfold Parisi.Local.heatDomination
  refine ⟨1 + M + (2 * (n : ℝ) * M + 4 * (n : ℝ) * ((n : ℝ) + 1) * M), hC,
    fun x => ⟨?_, fun i => ?_⟩⟩
  · refine le_envelope_of_le hC.le ?_ x
    have e0 := xsEval_abs_le_of_bound B h U hMb x
    linarith
  · refine le_envelope_of_le hC.le ?_ x
    rw [(hJ x i).1, (hJ x i).2]
    have e1 := xsEval_abs_le_of_bound B h (xsInsert n i U) (hIns n i U M hMb) x
    have e2 := xsEval_abs_le_of_bound B h (xsInsert (n + 1) i (xsInsert n i U))
      (hIns (n + 1) i (xsInsert n i U) (M * (2 * (n : ℝ))) (hIns n i U M hMb)) x
    push_cast at e2
    linarith

end Parisi.ExchangeScore.Proofs
