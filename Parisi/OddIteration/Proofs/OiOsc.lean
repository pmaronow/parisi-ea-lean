module
public import Parisi.OddIteration.Statements.Free

namespace Parisi.OddIteration.Proofs

open MeasureTheory

private theorem mean_nonneg_of_forall {V : Type} [Fintype V] (a : V → ℝ)
    (h : ∀ x, 0 ≤ a x) : 0 ≤ Parisi.mean a := by
  unfold Parisi.mean
  apply div_nonneg
  · exact Finset.sum_nonneg fun x _ => h x
  · exact Nat.cast_nonneg _

private theorem expect_nonneg_of_forall (p : Parisi.Parameters) (i : Parisi.Spatial.System)
    {d : Parisi.Dim} {L : Parisi.Side} (B : Finset (Parisi.Torus d L))
    (F : Parisi.Spatial.Test d L) (h : ∀ σ, 0 ≤ F σ) :
    0 ≤ Parisi.Spatial.expect p i B F := by
  unfold Parisi.Spatial.expect Parisi.Spatial.markedAverage
  apply integral_nonneg
  intro ω
  apply integral_nonneg
  intro σ
  exact h σ

public theorem OiOsc : Parisi.oiOscStatement := by
  intro p d L i n F _hF
  unfold Parisi.Spatial.osc
  refine Finset.le_sup'_of_le _ (Finset.mem_univ (0 : Parisi.Torus d L)) ?_
  apply mean_nonneg_of_forall
  intro x
  apply expect_nonneg_of_forall
  intro σ
  exact Real.sqrt_nonneg _

end Parisi.OddIteration.Proofs
