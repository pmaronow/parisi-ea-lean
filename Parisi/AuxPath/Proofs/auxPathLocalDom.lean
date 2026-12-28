module
public import Parisi.AuxPath.Statements.Tilt

namespace Parisi.AuxPath.Proofs

open Set

private theorem abs_sub_le_of_deriv_bound {F G : ℝ → ℝ} {b : ℝ}
    (hF : ∀ s, HasDerivAt F (G s) s) (hG : ∀ s, |G s| ≤ b) (u v : ℝ) :
    |F u - F v| ≤ b * |u - v| := by
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := F) (f' := G) (s := univ)
    (C := b) (fun x _ => (hF x).hasDerivWithinAt)
    (fun x _ => by rw [Real.norm_eq_abs]; exact hG x) convex_univ (mem_univ v) (mem_univ u)
  rw [Real.norm_eq_abs, Real.norm_eq_abs] at h
  exact h

private theorem exp_le_const_mul_exp_zero {m b : ℝ} {F G : ℝ → ℝ} {t u : ℝ}
    (hm : 0 < m) (hb : 0 ≤ b) (hF : ∀ s, HasDerivAt F (G s) s) (hG : ∀ s, |G s| ≤ b)
    (hu : |u - t| ≤ 1) :
    Real.exp (m * F u) ≤ Real.exp (m * (b * (|t| + 1))) * Real.exp (m * F 0) := by
  have hdiff : |F u - F 0| ≤ b * |u - 0| := abs_sub_le_of_deriv_bound hF hG u 0
  rw [sub_zero] at hdiff
  have habs : |u| ≤ |t| + 1 := by
    have := abs_sub_abs_le_abs_sub u t
    linarith
  have h3 : b * |u| ≤ b * (|t| + 1) := mul_le_mul_of_nonneg_left habs hb
  have h4 : F u - F 0 ≤ b * (|t| + 1) :=
    le_trans (le_abs_self _) (le_trans hdiff h3)
  have h5 : m * (F u - F 0) ≤ m * (b * (|t| + 1)) :=
    mul_le_mul_of_nonneg_left h4 hm.le
  have h6 : m * F u ≤ m * F 0 + m * (b * (|t| + 1)) := by
    have hexp : m * (F u - F 0) = m * F u - m * F 0 := by ring
    linarith
  calc Real.exp (m * F u)
      ≤ Real.exp (m * F 0 + m * (b * (|t| + 1))) := Real.exp_le_exp.mpr h6
    _ = Real.exp (m * (b * (|t| + 1))) * Real.exp (m * F 0) := by
      rw [Real.exp_add]
      exact mul_comm _ _

public theorem auxPathLocalDom : Parisi.auxPathLocalDomStatement := by
  intro A _ μ m b c f g h hfam t
  have hm : 0 < m := hfam.1
  have hb : 0 ≤ b := hfam.2.2.1
  have hreg : Measurable (f 0) ∧ MeasureTheory.Integrable
      (fun y => Real.exp (m * f 0 y)) μ.toMeasure := hfam.2.2.2.2.1
  have hjet : ∀ y, ∀ s, HasDerivAt (fun x => f x y) (g s y) s ∧
      |g s y| ≤ b := fun y s => ⟨(hfam.2.2.2.2.2.2 y s).1, (hfam.2.2.2.2.2.2 y s).2.2.1⟩
  refine ⟨fun y => Real.exp (m * (b * (|t| + 1))) * Real.exp (m * f 0 y), ?_, ?_⟩
  · exact hreg.2.const_mul _
  · intro u hu y
    exact exp_le_const_mul_exp_zero (F := fun x => f x y) (G := fun x => g x y) hm hb
      (fun s => (hjet y s).1) (fun s => (hjet y s).2) hu

end Parisi.AuxPath.Proofs
