module
public import Parisi.WindowTransfer.Statements.Bound

namespace Parisi.WindowTransfer.Proofs

open Parisi

private lemma wt_abs_sub_le_two_norm {X : Type} [TopologicalSpace X] [CompactSpace X]
    (f : C(X, ℝ)) (y z : X) : |f y - f z| ≤ 2 * ‖f‖ := by
  have hy : |f y| ≤ ‖f‖ := by
    have := f.norm_coe_le_norm y
    rwa [Real.norm_eq_abs] at this
  have hz : |f z| ≤ ‖f‖ := by
    have := f.norm_coe_le_norm z
    rwa [Real.norm_eq_abs] at this
  have hy' := abs_le.mp hy
  have hz' := abs_le.mp hz
  rw [abs_le]
  constructor <;> linarith [hy'.1, hy'.2, hz'.1, hz'.2]

private lemma wt_const_nonneg {X : Type} [TopologicalSpace X] [CompactSpace X]
    (f : C(X, ℝ)) {δ : ℝ} (hδ : 0 < δ) : 0 ≤ 2 * ‖f‖ / δ ^ 2 :=
  div_nonneg (mul_nonneg zero_le_two (norm_nonneg _)) (pow_pos hδ 2).le

public theorem WTCompactTest : Parisi.WTCompactTestStatement := by
  intro X instM instC f ε hε
  obtain ⟨δ, hδ, hcont⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous f.continuous) ε hε
  have hδ2 : 0 < δ ^ 2 := pow_pos hδ 2
  refine ⟨2 * ‖f‖ / δ ^ 2, wt_const_nonneg f hδ, ?_⟩
  intro y z D hD hrad
  by_cases h : D < δ ^ 2
  ·
    have hlt : dist y z < δ := hrad δ hδ h
    have h1 : dist (f y) (f z) < ε := hcont hlt
    rw [Real.dist_eq] at h1
    have hCD : 0 ≤ (2 * ‖f‖ / δ ^ 2) * D :=
      mul_nonneg (wt_const_nonneg f hδ) hD
    linarith
  ·
    have h' : δ ^ 2 ≤ D := not_lt.mp h
    have hC := wt_const_nonneg f hδ
    have hmul : (2 * ‖f‖ / δ ^ 2) * δ ^ 2 ≤ (2 * ‖f‖ / δ ^ 2) * D :=
      mul_le_mul_of_nonneg_left h' hC
    have hcancel : (2 * ‖f‖ / δ ^ 2) * δ ^ 2 = 2 * ‖f‖ :=
      div_mul_cancel₀ (2 * ‖f‖) hδ2.ne'
    have hb := wt_abs_sub_le_two_norm f y z
    have hε' : 0 ≤ ε := hε.le
    linarith

end Parisi.WindowTransfer.Proofs
