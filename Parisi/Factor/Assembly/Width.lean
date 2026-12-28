module
public import Parisi.Factor.Statements.Width

@[expose] public section
namespace Parisi
open Local

theorem faPathMax_of_transpose (slice : faRowSliceStatement) (swap : faTransposeStatement)
    (signs : faSignMaxStatement) : faPathMaxStatement := by
  intro V _ _ n K A hK hA g
  have h (v : FaSigns n V) : lin (faHeight K A v) g =
      A * ∑ r, sign (v r) * lin (faRowVector K r) g := by
    rw [swap V n K A v g hK]
    simp only [(slice V n K _).2 g]
  unfold faGaussianPeak
  simp_rw [h]
  exact signs (Pairs n × V) A (fun r => lin (faRowVector K r) g) hA

theorem faRowMoment_of_square (slice : faRowSliceStatement) (normal : faNormalSqStatement)
    (moment : faAbsMomentStatement) : faRowMomentStatement := by
  intro hG V _ n K r
  obtain ⟨h, he⟩ := normal hG _ (faRowVector K r)
  have hm := moment _ (iid (Pairs n × V)) (lin (faRowVector K r)) h
  rw [he, (slice V n K r).1] at hm
  exact hm

theorem faWidth_of_rows (path : faPathMaxStatement) (rows : faRowMomentStatement)
    (rms : faRmsStatement) (total : faIntegrateRowsStatement) : faWidthStatement := by
  intro hG V _ _ _ n K A hK hA
  rw [funext (path V n K A hK hA)]
  exact total V (Pairs n) _ (iid (Pairs n × V)) (fun r g => |lin (faRowVector K r) g|)
    (fun i => Real.sqrt (rowSq K i)) A _ hA (rms V K) (rows hG V n K)

end Parisi
