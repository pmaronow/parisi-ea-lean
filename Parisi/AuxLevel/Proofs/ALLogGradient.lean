module
public import Parisi.AuxLevel.Statements.Regularity

namespace Parisi.AuxLevel.Proofs

open Parisi Parisi.Spatial

private theorem alLine_hasDerivAt {d : Dim} {L : Side} (x : Vec d L) (i : Torus d L) :
    HasDerivAt (fun t : ℝ => alLine x i t) (Pi.single i (1 : ℝ)) 0 := by
  have h := ((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single i (1 : ℝ) : Vec d L)).const_add x
  simpa [alLine] using h

private theorem alLine_zero {d : Dim} {L : Side} (x : Vec d L) (i : Torus d L) :
    alLine x i 0 = x := by
  simp [alLine]

public theorem ALLogGradient : Parisi.ALLogGradientStatement := by
  unfold Parisi.ALLogGradientStatement
  intro d L a f ha hC hfin hZD i x
  have hZne : alZ a f x ≠ 0 := (hfin x).2.ne'
  have hZ0ne : alZ a f (alLine x i 0) ≠ 0 := by
    simpa [alLine] using (hfin x).2.ne'
  have hdiff : Differentiable ℝ (alNext a f) := hC.differentiable (by norm_num)
  have hg : HasFDerivAt (alNext a f) (fderiv ℝ (alNext a f) (alLine x i 0))
      (alLine x i 0) := (hdiff (alLine x i 0)).hasFDerivAt
  have hder : HasDerivAt (fun t : ℝ => alNext a f (alLine x i t))
      (fderiv ℝ (alNext a f) (alLine x i 0) (Pi.single i (1 : ℝ))) 0 :=
    hg.comp_hasDerivAt 0 (alLine_hasDerivAt x i)
  have hlog : HasDerivAt (fun t : ℝ => alNext a f (alLine x i t))
      ((a * alT a f i x / alZ a f (alLine x i 0)) / a) 0 := by
    unfold alNext
    exact ((hZD i x).log hZ0ne).div_const a
  have hu := hder.unique hlog
  rw [alLine_zero] at hu
  unfold alD
  rw [hu]
  field_simp [ha.ne', hZne]

end Parisi.AuxLevel.Proofs
