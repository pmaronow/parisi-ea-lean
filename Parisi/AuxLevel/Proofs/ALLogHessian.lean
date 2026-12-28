module
public import Parisi.AuxLevel.Statements.Regularity

noncomputable section
open scoped ContDiff
namespace Parisi.AuxLevel.Proofs
open Parisi Parisi.Spatial

variable {d : Dim} {L : Side}

private lemma alLine_zero_eq (x : Vec d L) (j : Torus d L) : alLine x j 0 = x := by
  simp [alLine]

private lemma hasDerivAt_alD_line (f : Vec d L → ℝ) (hf : ContDiff ℝ ∞ f)
    (i j : Torus d L) (x : Vec d L) :
    HasDerivAt (fun t : ℝ => alD f i (alLine x j t)) (alDD f i j x) 0 := by
  have h1 : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (m := 1) (by simp)
  have h2 : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (h1.differentiable (by simp)).differentiableAt
  have h3 : HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) x) x := h2.hasFDerivAt
  have h4 : HasFDerivAt (fun y => fderiv ℝ f y (Pi.single i (1 : ℝ)))
      ((fderiv ℝ (fderiv ℝ f) x).flip (Pi.single i (1 : ℝ))) x := by
    have h := h3.clm_apply (hasFDerivAt_const (Pi.single i (1 : ℝ)) x)
    simpa using h
  have h4' : HasFDerivAt (fun y => fderiv ℝ f y (Pi.single i (1 : ℝ)))
      ((fderiv ℝ (fderiv ℝ f) x).flip (Pi.single i (1 : ℝ))) (alLine x j 0) := by
    rw [alLine_zero_eq]
    exact h4
  have h5 : HasDerivAt (fun t : ℝ => alLine x j t) (Pi.single j (1 : ℝ)) 0 := by
    have h := ((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single j (1 : ℝ))).const_add x
    simpa [alLine] using h
  have h6 := h4'.comp_hasDerivAt (0 : ℝ) h5
  simpa [alD, alDD, Function.comp_def, ContinuousLinearMap.flip_apply] using h6

public theorem ALLogHessian : Parisi.ALLogHessianStatement := by
  intro d L a f hC hF hZ hT hG i j x
  have hpos : 0 < alZ a f x := (hF x).2
  have hz : alZ a f x ≠ 0 := hpos.ne'
  have hne : alZ a f (alLine x j 0) ≠ 0 := by
    rw [alLine_zero_eq]
    exact hz
  have hT' : HasDerivAt (fun t => alT a f i (alLine x j t)) (alU a f i j x) 0 := hT i j x
  have hZ' : HasDerivAt (fun t => alZ a f (alLine x j t)) (a * alT a f j x) 0 := hZ j x
  have hq : HasDerivAt (fun t => alT a f i (alLine x j t) / alZ a f (alLine x j t))
      ((alU a f i j x * alZ a f x - alT a f i x * (a * alT a f j x)) / alZ a f x ^ 2) 0 := by
    have key := hT'.div hZ' hne
    simp only [alLine_zero_eq] at key
    exact key
  have hd := hasDerivAt_alD_line (alNext a f) hC i j x
  have hfun : (fun t : ℝ => alD (alNext a f) i (alLine x j t))
      = fun t : ℝ => alT a f i (alLine x j t) / alZ a f (alLine x j t) :=
    funext fun t => hG i _
  rw [hfun] at hd
  have key : alDD (alNext a f) i j x
      = (alU a f i j x * alZ a f x - alT a f i x * (a * alT a f j x)) / alZ a f x ^ 2 :=
    hd.unique hq
  rw [key, hG i x, hG j x]
  field_simp

end Parisi.AuxLevel.Proofs
