module
public import Parisi.AuxPath.Statements.Project

namespace Parisi.AuxPath.Proofs

open MeasureTheory

private lemma integral_sq_eq_varOf_of_mean_zero {X : Type} [MeasurableSpace X]
    (P : Parisi.Law X) (f : X → ℝ) (h : ∫ x, f x ∂P.toMeasure = 0) :
    ∫ x, (f x) ^ 2 ∂P.toMeasure = Parisi.varOf P f := by
  unfold Parisi.varOf
  rw [h]
  simp

private lemma sizeSq_eq_sum_sq {d : Parisi.Dim} {L : Parisi.Side}
    (v : Parisi.Spatial.Vec d L) : Parisi.Spatial.sizeSq v = ∑ x, (v x) ^ 2 := rfl

public theorem auxPathProjSum : Parisi.auxPathProjSumStatement := by
  intro d L Q k hmean hsq
  have hint : Integrable
      (fun z => ∑ x, (Parisi.Spatial.projectedDifference k z
        (Parisi.Local.allPlus (Parisi.Torus d L)) x) ^ 2) Q.toMeasure :=
    integrable_finsetSum Finset.univ (fun x _ => (hsq x).1)
  have hsum :
      (∫ z, ∑ x, (Parisi.Spatial.projectedDifference k z
        (Parisi.Local.allPlus (Parisi.Torus d L)) x) ^ 2 ∂Q.toMeasure) =
      ∑ x, ∫ z, (Parisi.Spatial.projectedDifference k z
        (Parisi.Local.allPlus (Parisi.Torus d L)) x) ^ 2 ∂Q.toMeasure :=
    integral_finsetSum Finset.univ (fun x _ => (hsq x).1)
  have hvar : ∀ x : Parisi.Torus d L,
      ∫ z, (Parisi.Spatial.projectedDifference k z
        (Parisi.Local.allPlus (Parisi.Torus d L)) x) ^ 2 ∂Q.toMeasure ≤
        2 * Parisi.Spatial.rho d L := by
    intro x
    have hkey := integral_sq_eq_varOf_of_mean_zero Q
      (fun z => Parisi.Spatial.projectedDifference k z
        (Parisi.Local.allPlus (Parisi.Torus d L)) x) (hmean x)
    rw [hkey]
    exact (hsq x).2
  refine ⟨?_, ?_⟩
  · simpa only [sizeSq_eq_sum_sq] using hint
  · simp only [sizeSq_eq_sum_sq]
    rw [hsum]
    calc
      ∑ x, ∫ z, (Parisi.Spatial.projectedDifference k z
        (Parisi.Local.allPlus (Parisi.Torus d L)) x) ^ 2 ∂Q.toMeasure ≤
          ∑ _x : Parisi.Torus d L, 2 * Parisi.Spatial.rho d L :=
        Finset.sum_le_sum (fun x _ => hvar x)
      _ = 2 * Fintype.card (Parisi.Torus d L) * Parisi.Spatial.rho d L := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        ring

end Parisi.AuxPath.Proofs
