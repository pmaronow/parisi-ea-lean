module
public import Parisi.AuxKernel.Statements.Cuts

namespace Parisi.AuxKernel.Proofs

open MeasureTheory Metric Filter

public theorem AKApplyWindow : Parisi.AKApplyWindowStatement := by
  intro h X _ _ _ w T F C t _hC hF h1 h2
  have hmeas : ∀ f : X → ℝ, AEStronglyMeasurable f w.toMeasure :=
    fun f => (measurable_of_countable f).aestronglyMeasurable
  have hb : Integrable (fun x => (Real.exp ((t + 2) * T x) + Real.exp ((t - 2) * T x)) * C)
      w.toMeasure := (h1.add h2).mul_const C
  have pw : ∀ s : ℝ, |s - t| ≤ 1 → ∀ x : X,
      |Real.exp (s * T x) * F x| ≤ (Real.exp ((t + 2) * T x) + Real.exp ((t - 2) * T x)) * C ∧
      |Real.exp (s * T x) * T x * F x| ≤ (Real.exp ((t + 2) * T x) + Real.exp ((t - 2) * T x)) * C :=
    fun s hs x => h s t (T x) (F x) C hs (hF x)
  have i1 : Integrable (fun x => Real.exp (t * T x) * F x) w.toMeasure :=
    hb.mono' (hmeas _) (ae_of_all _ fun x => by
      rw [Real.norm_eq_abs]; exact (pw t (by simp) x).1)
  have i2 : Integrable (fun x => Real.exp (t * T x) * T x * F x) w.toMeasure :=
    hb.mono' (hmeas _) (ae_of_all _ fun x => by
      rw [Real.norm_eq_abs]; exact (pw t (by simp) x).2)
  have hev : ∀ᶠ s in nhds t, AEStronglyMeasurable (fun x => Real.exp (s * T x) * F x) w.toMeasure :=
    Filter.Eventually.of_forall fun s => hmeas _
  have hbd : ∀ᵐ x ∂w.toMeasure, ∀ s ∈ ball t 1,
      ‖Real.exp (s * T x) * T x * F x‖ ≤
        (Real.exp ((t + 2) * T x) + Real.exp ((t - 2) * T x)) * C :=
    ae_of_all _ fun x s hs => by
      have hs' : |s - t| ≤ 1 := by
        rw [← Real.dist_eq]; exact (mem_ball.mp hs).le
      rw [Real.norm_eq_abs]; exact (pw s hs' x).2
  have hdf : ∀ᵐ x ∂w.toMeasure, ∀ s ∈ ball t 1,
      HasDerivAt (fun s => Real.exp (s * T x) * F x) (Real.exp (s * T x) * T x * F x) s :=
    ae_of_all _ fun x s _ => by
      have h0 : HasDerivAt (fun s : ℝ => s * T x) (T x) s := by
        simpa using (hasDerivAt_id s).mul_const (T x)
      exact (h0.exp).mul_const (F x)
  have hD := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun s x => Real.exp (s * T x) * F x)
    (F' := fun s x => Real.exp (s * T x) * T x * F x)
    (bound := fun x => (Real.exp ((t + 2) * T x) + Real.exp ((t - 2) * T x)) * C)
    (x₀ := t) (μ := w.toMeasure) (s := ball t 1) (ball_mem_nhds t one_pos)
    hev i1 (hmeas _) hbd hb hdf
  exact ⟨i1, i2, hD.2⟩

end Parisi.AuxKernel.Proofs
