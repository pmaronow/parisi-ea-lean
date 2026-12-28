module
public import Parisi.SingleTransfer.Statements.Endpoints

namespace Parisi.SingleTransfer.Proofs

open MeasureTheory

private lemma one_slot_integral {α : Type} [MeasurableSpace α] [Fintype α]
    [MeasurableSingletonClass α] (G : Parisi.Law α) (f : α → ℝ) :
    ∫ x, f (x 0) ∂(Parisi.replicas G).toMeasure =
      ∑ τ, G.toMeasure.real {τ} * f τ := by
  have hmap : (Parisi.replicas G).toMeasure.map (fun x : ℕ → α => x 0) = G.toMeasure := by
    change (Measure.infinitePi fun _ : ℕ => G.toMeasure).map (fun x : ℕ → α => x 0) = G.toMeasure
    exact Measure.infinitePi_map_eval (fun _ : ℕ => G.toMeasure) 0
  have hφ : AEMeasurable (fun x : ℕ → α => x 0) (Parisi.replicas G).toMeasure :=
    (measurable_pi_apply 0).aemeasurable
  have hfm : AEStronglyMeasurable f
      ((Parisi.replicas G).toMeasure.map (fun x : ℕ → α => x 0)) := by
    rw [hmap]
    exact (measurable_of_finite f).aestronglyMeasurable
  have hint : Integrable f G.toMeasure := Integrable.of_finite
  calc ∫ x, f (x 0) ∂(Parisi.replicas G).toMeasure
      = ∫ y, f y ∂((Parisi.replicas G).toMeasure.map (fun x : ℕ → α => x 0)) :=
        (integral_map hφ hfm).symm
    _ = ∫ y, f y ∂G.toMeasure := by rw [hmap]
    _ = ∑ τ, G.toMeasure.real {τ} • f τ := integral_fintype hint
    _ = ∑ τ, G.toMeasure.real {τ} * f τ := by simp [smul_eq_mul]

public theorem StFirstLaw : Parisi.StFirstLawStatement := by
  unfold Parisi.StFirstLawStatement
  intro d L G U hU

  have hslot : ∀ σ : ℕ → Parisi.Spin (Parisi.Torus d L),
      U σ = U (fun _ => σ 0) := by
    intro σ
    apply hU σ (fun _ => σ 0)
    intro i hi
    obtain rfl : i = 0 := by omega
    rfl
  have hrep : ∫ σ, U σ ∂(Parisi.replicas G).toMeasure =
      ∫ σ, (fun s => U (fun _ => s)) (σ 0) ∂(Parisi.replicas G).toMeasure :=
    integral_congr_ae (Filter.Eventually.of_forall hslot)
  rw [hrep]
  exact one_slot_integral G (fun s => U (fun _ => s))

end Parisi.SingleTransfer.Proofs
