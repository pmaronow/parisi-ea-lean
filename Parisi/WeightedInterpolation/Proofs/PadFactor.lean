module
public import Parisi.WeightedInterpolation.Statements.Endpoints

namespace Parisi.WeightedInterpolation.Proofs

private noncomputable def padRow {S : Type} [Fintype S] (R : S → S → ℝ) (i : S) :
    Parisi.WeightedInterpolation.Draw (Fintype.card S) :=
  Fin.cons (0 : ℝ) (fun k => R i ((Fintype.equivFin S).symm k))

private lemma padRow_lin {S : Type} [Fintype S] (R : S → S → ℝ) (i j : S) :
    Parisi.Local.lin (padRow R i) (padRow R j) = ∑ k, R i k * R j k := by
  unfold padRow Parisi.Local.lin
  rw [Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ, zero_mul, zero_add]
  exact Equiv.sum_comp (Fintype.equivFin S).symm (fun k => R i k * R j k)

public theorem PadFactor : Parisi.WeightedInterpolation.PadFactorStatement := by
  intro S _ R
  refine ⟨fun i => padRow R i, ?_⟩
  intro i j
  simp only [Parisi.WeightedInterpolation.gram, Matrix.of_apply]
  exact padRow_lin R i j

end Parisi.WeightedInterpolation.Proofs
