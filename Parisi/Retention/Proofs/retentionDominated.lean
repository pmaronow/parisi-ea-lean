module
public import Parisi.Retention.Statements.Integration

namespace Parisi.Retention.Proofs

open MeasureTheory Filter Set Topology

private lemma bound_ae_of_bounded (F : ℕ → ℝ → ℝ) (B : ℝ)
    (hF : ∀ n, ∀ α ∈ Ioo (0 : ℝ) 1, 0 ≤ F n α ∧ F n α ≤ B) (n : ℕ) :
    ∀ᵐ α ∂(volume.restrict (Ioo (0 : ℝ) 1)), ‖F n α‖ ≤ B := by
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with α hα
  rw [Real.norm_eq_abs, abs_of_nonneg (hF n α hα).1]
  exact (hF n α hα).2

private lemma lim_ae_of_pointwise (F : ℕ → ℝ → ℝ)
    (hlim : ∀ α ∈ Ioo (0 : ℝ) 1, Tendsto (fun n => F n α) atTop (𝓝 0)) :
    ∀ᵐ α ∂(volume.restrict (Ioo (0 : ℝ) 1)),
      Tendsto (fun n => F n α) atTop (𝓝 ((fun _ : ℝ => (0 : ℝ)) α)) := by
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with α hα
  exact hlim α hα

private lemma const_integrableOn (B : ℝ) :
    IntegrableOn (fun _ : ℝ => B) (Ioo (0 : ℝ) 1) := by
  exact integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)

public theorem retentionDominated : Parisi.retentionDominatedStatement := by
  intro F B hint hbd hlim
  have hmeas : ∀ n, AEStronglyMeasurable (F n) (volume.restrict (Ioo (0 : ℝ) 1)) :=
    fun n => (hint n).aestronglyMeasurable
  have key : Tendsto (fun n => ∫ α, F n α ∂(volume.restrict (Ioo (0 : ℝ) 1))) atTop
      (𝓝 (∫ α, (fun _ : ℝ => (0 : ℝ)) α ∂(volume.restrict (Ioo (0 : ℝ) 1)))) :=
    tendsto_integral_of_dominated_convergence (fun _ : ℝ => B) hmeas
      (const_integrableOn B) (bound_ae_of_bounded F B hbd)
      (lim_ae_of_pointwise F hlim)
  have h0 : ∫ α, (fun _ : ℝ => (0 : ℝ)) α ∂(volume.restrict (Ioo (0 : ℝ) 1)) = 0 :=
    integral_zero _ _
  rw [h0] at key
  exact key

end Parisi.Retention.Proofs
