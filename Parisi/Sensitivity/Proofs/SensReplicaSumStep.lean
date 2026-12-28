module
public import Parisi.Sensitivity.Statements.Row

namespace Parisi.Sensitivity.Proofs

open MeasureTheory

public theorem SensReplicaSumStep : Parisi.SensReplicaSumStepStatement := by
  unfold Parisi.SensReplicaSumStepStatement
  intro hsite hR hlaw hsigns
  unfold Parisi.SensReplicaSiteStatement at hsite
  unfold Parisi.SensLawSqStatement at hlaw
  unfold Parisi.SensReplicaSumStatement
  intro V _ _ P w

  have hinner : ∀ G : Parisi.Law (Parisi.Spin V),
      ∫ σ, Parisi.weighted w σ 0 1 ∂(Parisi.replicas G).toMeasure =
        ∑ j, w j * Parisi.sensLawSq (Sum.inl j) G := by
    intro G
    have hint : ∀ j ∈ (Finset.univ : Finset V),
        Integrable (fun σ : ℕ → Parisi.Spin V => w j * Parisi.u σ 0 1 j)
          (Parisi.replicas G).toMeasure :=
      fun j _ => ((hsite hR V G j).1).const_mul (w j)
    simp only [Parisi.weighted]
    rw [integral_finsetSum _ hint]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_const_mul, (hsite hR V G j).2]

  have hint2 : ∀ j ∈ (Finset.univ : Finset V),
      Integrable (fun G : Parisi.Law (Parisi.Spin V) => w j * Parisi.sensLawSq (Sum.inl j) G)
        P.toMeasure :=
    fun j _ => ((hlaw hsigns V (Sum.inl j)).2 P).const_mul (w j)
  simp only [Parisi.average, hinner]
  rw [integral_finsetSum _ hint2]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_const_mul]

end Parisi.Sensitivity.Proofs
