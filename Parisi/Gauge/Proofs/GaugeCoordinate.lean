module
public import Parisi.Gauge.Statements.Measures

namespace Parisi.Gauge.Proofs

open MeasureTheory

private theorem abs_coord_le_envelope {I : Type} [Fintype I] (j : I) (z : I → ℝ) :
    |z j| ≤ Parisi.Local.envelope (1 : ℝ) z := by
  have h1 : |z j| ≤ ∑ i, |z i| :=
    Finset.single_le_sum (f := fun i => |z i|) (fun i _ => abs_nonneg (z i))
      (Finset.mem_univ j)
  have hs : 0 ≤ ∑ i, |z i| := Finset.sum_nonneg (fun i _ => abs_nonneg (z i))
  have h2 : (1 + ∑ i, |z i|) + 1 ≤ Real.exp (1 + ∑ i, |z i|) :=
    Real.add_one_le_exp _
  unfold Parisi.Local.envelope
  rw [one_mul]
  linarith

public theorem GaugeCoordinate : Parisi.GaugeCoordinateStatement := by
  unfold Parisi.GaugeCoordinateStatement
  intro hG I _ j
  unfold Parisi.Contracts.GaussianStatement at hG
  have henv : Integrable (Parisi.Local.envelope (I := I) (1 : ℝ)) (Parisi.iid I).toMeasure :=
    hG.2.1 I 1
  refine henv.mono' (measurable_pi_apply j).aestronglyMeasurable ?_
  refine ae_of_all _ (fun z => ?_)
  rw [Real.norm_eq_abs]
  exact abs_coord_le_envelope j z

end Parisi.Gauge.Proofs
