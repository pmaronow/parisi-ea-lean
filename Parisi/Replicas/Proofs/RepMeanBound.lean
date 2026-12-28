module
public import Parisi.Replicas.Statements.Continuity

namespace Parisi.Replicas.Proofs

open MeasureTheory

private theorem integrable_continuous_replicas {V : Type} [Countable V]
    (G : Law (Spin V)) (f : (ℕ → Spin V) → ℝ) (hf : Continuous f) :
    Integrable f (replicas G).toMeasure :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

private theorem abs_repMean_sub_le {V : Type} [Countable V]
    (G : Law (Spin V)) (f g : (ℕ → Spin V) → ℝ) (δ : ℝ)
    (hfg : ∀ σ, |f σ - g σ| ≤ δ)
    (hfi : Integrable f (replicas G).toMeasure)
    (hgi : Integrable g (replicas G).toMeasure) :
    |Parisi.repMean f G - Parisi.repMean g G| ≤ δ := by
  unfold Parisi.repMean
  rw [← integral_sub hfi hgi]
  have key := norm_integral_le_of_norm_le_const (μ := (replicas G).toMeasure)
    (f := fun σ => f σ - g σ) (C := δ)
    (ae_of_all _ fun σ => by rw [Real.norm_eq_abs]; exact hfg σ)
  rw [Real.norm_eq_abs, probReal_univ, mul_one] at key
  exact key

public theorem RepMeanBound : Parisi.RepMeanBoundStatement := by
  intro V _ f g hf hg δ hfg G
  have hfi := integrable_continuous_replicas G f hf
  have hgi := integrable_continuous_replicas G g hg
  exact ⟨hfi, hgi, abs_repMean_sub_le G f g δ hfg hfi hgi⟩

end Parisi.Replicas.Proofs
