module
public import Parisi.TorusSpectrum.Statements.Bounds

namespace Parisi.TorusSpectrum.Proofs

open Parisi.Spatial

private theorem tsRow_sizeSq_eq {d : Dim} {L : Side} {P : Mat d L}
    (hs : ∀ x y, P x y = P y x) (hm : Parisi.Spatial.mul P P = P) (x : Torus d L) :
    Parisi.Spatial.sizeSq (P x) = P x x := by
  have h : ∑ z, P x z * P z x = P x x := by
    have h0 := congrFun (congrFun hm x) x
    simpa [Parisi.Spatial.mul] using h0
  rw [← h]
  unfold Parisi.Spatial.sizeSq
  apply Finset.sum_congr rfl
  intro z _
  rw [hs z x, sq]

public theorem TSProjectionRows : Parisi.TSProjectionRowsStatement := by
  unfold Parisi.TSProjectionRowsStatement
  intro d L P r hP hdiag
  unfold Parisi.Spatial.IsProjection at hP
  have hs : ∀ x y, P x y = P y x := hP.1
  have hm : Parisi.Spatial.mul P P = P := hP.2.1
  have hrow : ∀ x, Parisi.Spatial.sizeSq (P x) = r := fun x => by
    rw [tsRow_sizeSq_eq hs hm x, hdiag x]
  have hr : 0 ≤ r := by
    have h0 : Parisi.Spatial.sizeSq (P 0) = r := hrow 0
    rw [← h0]
    unfold Parisi.Spatial.sizeSq
    exact Finset.sum_nonneg fun z _ => sq_nonneg _
  unfold Parisi.Spatial.RowBound
  refine ⟨Real.sqrt_nonneg r, fun x => ?_⟩
  rw [Real.sq_sqrt hr, hrow x]

end Parisi.TorusSpectrum.Proofs
