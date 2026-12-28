module
public import Parisi.FiniteRecursion.Statements.Blocks

namespace Parisi.FiniteRecursion.Proofs

open MeasureTheory ProbabilityTheory
open Parisi.Cascade Parisi.Contracts

private theorem leading_map_draws {r n : ℕ} (hR : ReplicasStatement) (w : Law (Branches r)) :
    (replicas w).toMeasure.map (fun α : ℕ → Branches r => leading n α) = draws n w := by
  have h := (hR.1 (Branches r)).2 w n Fin.val Fin.val_injective
  rw [← ProbabilityMeasure.toMeasure_map]
  exact h

private theorem measurable_leading {r n : ℕ} :
    Measurable (fun α : ℕ → Branches r => leading n α) :=
  measurable_pi_iff.mpr fun i : Fin n => measurable_pi_apply (i : ℕ)

private theorem measurable_frozen {r n : ℕ} (p : Parameters) (q : Grid r)
    (s : Set (Fin n → ℝ)) :
    Measurable (fun a : Labels r n => frozen p q a s) :=
  measurable_of_countable _

public theorem Leading : Parisi.FiniteRecursion.LeadingStatement := by
  intro hR hF p r n q hq s w
  have hpt : ∀ α : ℕ → Branches r,
      blockKernel p n (leafArray q α) s = frozen p q (leading n α) s :=
    fun α => by rw [hF p r n q hq α]
  calc (∫⁻ α, blockKernel p n (leafArray q α) s ∂(replicas w).toMeasure)
      = ∫⁻ α, frozen p q (leading n α) s ∂(replicas w).toMeasure :=
        lintegral_congr fun α => hpt α
    _ = ∫⁻ a, frozen p q a s ∂((replicas w).toMeasure.map
          (fun α : ℕ → Branches r => leading n α)) :=
        (lintegral_map (measurable_frozen p q s) measurable_leading).symm
    _ = ∫⁻ a, frozen p q a s ∂draws n w := by
        rw [leading_map_draws hR w]

end Parisi.FiniteRecursion.Proofs
