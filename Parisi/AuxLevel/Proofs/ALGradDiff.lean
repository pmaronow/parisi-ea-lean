module
public import Parisi.AuxLevel.Statements.Derivatives

namespace Parisi.AuxLevel.Proofs

open Parisi Parisi.Spatial

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma affine_slice_hasDerivAt (F : E → ℝ) (hF : ContDiff ℝ 2 F)
    (P a e : E) (c : ℝ → ℝ) (α β : ℝ)
    (hc : ∀ u, c u = α * u + β) (t : ℝ) :
    HasDerivAt (fun u => fderiv ℝ F (P + c u • a) e)
      (α * fderiv ℝ (fderiv ℝ F) (P + c t • a) a e) t := by
  have hF1 : ContDiff ℝ 1 (fderiv ℝ F) := hF.fderiv_right (by norm_num)
  have hl : HasFDerivAt (fderiv ℝ F) (fderiv ℝ (fderiv ℝ F) (P + c t • a))
      (P + c t • a) :=
    (hF1.differentiable one_ne_zero _).hasFDerivAt
  have hcd : HasDerivAt c α t := by
    have hfun : c = fun u => α * u + β := funext hc
    rw [hfun]
    simpa using ((hasDerivAt_id' t).const_mul α).add_const β
  have hf : HasDerivAt (fun u => P + c u • a) (α • a) t :=
    (hcd.smul_const a).const_add P
  have hG : HasDerivAt (fderiv ℝ F ∘ fun u => P + c u • a)
      (fderiv ℝ (fderiv ℝ F) (P + c t • a) (α • a)) t :=
    hl.comp_hasDerivAt t hf
  have he : HasDerivAt (fun _ : ℝ => e) (0 : E) t := hasDerivAt_const t e
  have hev : HasDerivAt (fun y => (fderiv ℝ F ∘ fun u => P + c u • a) y e)
      (fderiv ℝ (fderiv ℝ F) (P + c t • a) (α • a) e +
        (fderiv ℝ F ∘ fun u => P + c u • a) t 0) t :=
    hG.clm_apply he
  refine hev.congr_deriv ?_
  simp only [Function.comp_apply, map_zero, add_zero, map_smul, smul_apply, smul_eq_mul]

private lemma affine_slice_contDiff (F : E → ℝ) (hF : ContDiff ℝ 2 F)
    (P a e : E) (c : ℝ → ℝ) (α β : ℝ)
    (hc : ∀ u, c u = α * u + β) :
    ContDiff ℝ 1 (fun u => fderiv ℝ F (P + c u • a) e) := by
  have hF1 : ContDiff ℝ 1 (fderiv ℝ F) := hF.fderiv_right (by norm_num)
  have hline : ContDiff ℝ 1 (fun u => P + c u • a) := by
    have hfun : (fun u => P + c u • a) = fun u => P + (α * u + β) • a := by
      funext u
      rw [hc u]
    rw [hfun]
    fun_prop
  exact (hF1.comp hline).clm_apply (contDiff_const : ContDiff ℝ 1 (fun _ : ℝ => e))

public theorem ALGradDiff : Parisi.ALGradDiffStatement := by
  unfold ALGradDiffStatement alGradDiff
  intro p d L hpf hP z i x m hm y
  have hF2 : ContDiff ℝ 2 (levelFun p z 1 m) :=
    (hpf.2.1 m hm z).1.of_le (by simp)

  have hinv : ∀ u : ℝ, levelFun p (alAt z i x u) 1 m = levelFun p z 1 m := by
    intro u
    unfold levelFun
    rw [(hP z i x m u).1]

  have hfun : (fun u : ℝ => levelGradient p (alAt z i x u) m y) = fun u : ℝ =>
      fderiv ℝ (levelFun p z 1 m)
        (pathAt (pathPart z) m + (if i.val + 1 ≤ m then
          Real.sqrt (Parisi.Spatial.delta d) * (u - z (alIndex i x)) else 0) • Pi.single x 1)
        (Pi.single y 1) := by
    funext u
    simp only [levelGradient]
    rw [hinv u, (hP z i x m u).2]

  have hhess : ∀ t : ℝ, levelHessian p (alAt z i x t) m y x =
      fderiv ℝ (fderiv ℝ (levelFun p z 1 m))
        (pathAt (pathPart z) m + (if i.val + 1 ≤ m then
          Real.sqrt (Parisi.Spatial.delta d) * (t - z (alIndex i x)) else 0) • Pi.single x 1)
        (Pi.single x 1) (Pi.single y 1) := by
    intro t
    simp only [levelHessian]
    rw [hinv t, (hP z i x m t).2]
  rw [hfun]
  by_cases h : i.val + 1 ≤ m
  · have hc : ∀ u : ℝ, (fun u : ℝ => if i.val + 1 ≤ m then
        Real.sqrt (Parisi.Spatial.delta d) * (u - z (alIndex i x)) else 0) u =
        Real.sqrt (Parisi.Spatial.delta d) * u +
          (-(Real.sqrt (Parisi.Spatial.delta d) * z (alIndex i x))) := by
      intro u
      simp only [h, ↓reduceIte]
      ring
    refine ⟨affine_slice_contDiff (levelFun p z 1 m) hF2 (pathAt (pathPart z) m)
      (Pi.single x 1) (Pi.single y 1) _ _ _ hc, fun t => ?_⟩
    have hd := affine_slice_hasDerivAt (levelFun p z 1 m) hF2 (pathAt (pathPart z) m)
      (Pi.single x 1) (Pi.single y 1) _ _ _ hc t
    have hz : (if i.val + 1 ≤ m then
        Real.sqrt (Parisi.Spatial.delta d) * levelHessian p (alAt z i x t) m y x else 0) =
        Real.sqrt (Parisi.Spatial.delta d) * levelHessian p (alAt z i x t) m y x := by
      simp [h]
    rw [hz, hhess t]
    exact hd
  · have hc : ∀ u : ℝ, (fun u : ℝ => if i.val + 1 ≤ m then
        Real.sqrt (Parisi.Spatial.delta d) * (u - z (alIndex i x)) else 0) u =
        (0 : ℝ) * u + 0 := by
      intro u
      simp only [h, ↓reduceIte]
      ring
    refine ⟨affine_slice_contDiff (levelFun p z 1 m) hF2 (pathAt (pathPart z) m)
      (Pi.single x 1) (Pi.single y 1) _ _ _ hc, fun t => ?_⟩
    have hd := affine_slice_hasDerivAt (levelFun p z 1 m) hF2 (pathAt (pathPart z) m)
      (Pi.single x 1) (Pi.single y 1) _ _ _ hc t
    have hz : (if i.val + 1 ≤ m then
        Real.sqrt (Parisi.Spatial.delta d) * levelHessian p (alAt z i x t) m y x else 0) =
        (0 : ℝ) := by
      simp [h]
    rw [hz]
    rw [zero_mul] at hd
    exact hd

end Parisi.AuxLevel.Proofs
