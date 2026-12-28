module
public import Parisi.WeightedInterpolation.Statements.Arc

namespace Parisi.WeightedInterpolation.Proofs

private theorem arc_hasDerivAt (u : ℝ) (hu0 : 0 < u) (hu1 : 0 < 1 - u) (a b : ℝ) :
    HasDerivAt (fun x : ℝ => Real.sqrt x * a + Real.sqrt (1 - x) * b)
      (Parisi.WeightedInterpolation.scale u * a - Parisi.WeightedInterpolation.scale (1 - u) * b) u := by
  have h1 : HasDerivAt (fun x : ℝ => Real.sqrt x) (1 / (2 * Real.sqrt u)) u :=
    Real.hasDerivAt_sqrt hu0.ne'
  have h2 : HasDerivAt (fun x : ℝ => Real.sqrt (1 - x)) (-1 / (2 * Real.sqrt (1 - u))) u :=
    ((hasDerivAt_id' u).const_sub 1).sqrt hu1.ne'
  exact ((h1.mul_const a).add (h2.mul_const b)).congr_deriv (by
    simp only [Parisi.WeightedInterpolation.scale]
    ring)

public theorem ArcCalculus : Parisi.WeightedInterpolation.ArcCalculusStatement := by
  intro S _ X Y u hu
  dsimp only
  have hu0 : 0 < u := hu.1
  have hu1 : 0 < 1 - u := sub_pos.mpr hu.2
  refine ⟨fun i => arc_hasDerivAt u hu0 hu1 (X i) (Y i), ?_⟩
  intro r
  simp only [Parisi.WeightedInterpolation.avg, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

end Parisi.WeightedInterpolation.Proofs
