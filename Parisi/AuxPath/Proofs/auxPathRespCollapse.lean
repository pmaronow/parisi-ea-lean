module
public import Parisi.AuxPath.Statements.Response

namespace Parisi.AuxPath.Proofs

open MeasureTheory

private lemma integral_partition_pair {d : Parisi.Dim} {L : Parisi.Side}
    (τ : Parisi.Spatial.Tree d L) (H : Parisi.Spin (Parisi.Torus d L) → ℝ)
    (x y : Parisi.Torus d L) (t : ℝ)
    (hint : ∀ σ, Integrable
      (fun α => Real.exp (Parisi.Spatial.twist (fun _ => 1) (Parisi.Spatial.leafField τ α) σ))
      τ.1.toMeasure) :
    ∫ α, Parisi.partition (fun σ => H σ + t * (Parisi.sign (σ x) * Parisi.sign (σ y))
        + Parisi.Spatial.twist (fun _ => 1) (Parisi.Spatial.leafField τ α) σ)
      ∂τ.1.toMeasure =
    ∑ σ, Real.exp (H σ + t * (Parisi.sign (σ x) * Parisi.sign (σ y)))
      * Parisi.Spatial.extra (fun _ => 1) τ σ := by
  have hpt : ∀ α, Parisi.partition (fun σ => H σ + t * (Parisi.sign (σ x) * Parisi.sign (σ y))
      + Parisi.Spatial.twist (fun _ => 1) (Parisi.Spatial.leafField τ α) σ)
      = ∑ σ, Real.exp (H σ + t * (Parisi.sign (σ x) * Parisi.sign (σ y)))
        * Real.exp (Parisi.Spatial.twist (fun _ => 1) (Parisi.Spatial.leafField τ α) σ) := by
    intro α
    unfold Parisi.partition
    apply Finset.sum_congr rfl
    intro σ _
    rw [Real.exp_add]
  simp only [hpt]
  rw [integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro σ _
    rw [integral_const_mul]
    rfl
  · intro σ _
    exact (hint σ).const_mul _

public theorem auxPathRespCollapse : Parisi.auxPathRespCollapseStatement := by
  intro d L τ hτ H x y t
  have hpos : ∀ σ, 0 < Parisi.Spatial.extra (fun _ => 1) τ σ := fun σ => (hτ σ).2
  unfold Parisi.AuxPath.pairLog
  rw [integral_partition_pair τ H x y t (fun σ => (hτ σ).1)]
  congr 1
  unfold Parisi.partition
  apply Finset.sum_congr rfl
  intro σ _
  simp only [Real.exp_add, Real.exp_log (hpos σ)]
  ring

end Parisi.AuxPath.Proofs
