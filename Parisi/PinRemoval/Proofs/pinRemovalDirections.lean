module
public import Parisi.PinRemoval.Statements.Finite

namespace Parisi.PinRemoval.Proofs

private theorem pdLine {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (x e : E) :
    HasDerivAt (fun s : ℝ => x + s • e) e 0 := by
  have h := ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add x
  simpa using h

private theorem pdLineDeriv {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {x : E} (e : E) (hf : DifferentiableAt ℝ f x) :
    HasDerivAt (fun s : ℝ => f (x + s • e)) (fderiv ℝ f x e) 0 := by
  have hx : HasFDerivAt f (fderiv ℝ f x) (x + (0 : ℝ) • e) := by
    rw [zero_smul, add_zero]
    exact hf.hasFDerivAt
  exact hx.comp_hasDerivAt (0 : ℝ) (pdLine x e)

private theorem pdEvalConst {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {c : E → (E →L[ℝ] ℝ)} {x : E} (e : E) (hc : DifferentiableAt ℝ c x) :
    fderiv ℝ (fun y => c y e) x e = fderiv ℝ c x e e := by
  have h : fderiv ℝ (fun y => c y e) x =
      (c x).comp (0 : E →L[ℝ] E) + (fderiv ℝ c x).flip e :=
    (hc.hasFDerivAt.clm_apply (hasFDerivAt_const e x)).fderiv
  rw [h]
  simp

public theorem pinRemovalDirections : Parisi.pinRemovalDirectionsStatement := by
  unfold Parisi.pinRemovalDirectionsStatement
  intro I _ H J K e hH hyp x
  have hD : Differentiable ℝ H := hH.differentiable (by norm_num)
  have hF : Differentiable ℝ (fderiv ℝ H) :=
    (hH.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)

  have hJ : ∀ y, J y = fderiv ℝ H y e := fun y =>
    ((pdLineDeriv e (hD y)).unique (hyp y).1).symm
  have hJeq : J = fun y => fderiv ℝ H y e := funext hJ
  have hG : Differentiable ℝ (fun y => fderiv ℝ H y e) :=
    hF.clm_apply (differentiable_const e)
  have h1 : fderiv ℝ H x e = J x := (pdLineDeriv e (hD x)).unique (hyp x).1
  have h2' : HasDerivAt (fun s : ℝ => fderiv ℝ H (x + s • e) e) (K x) 0 := by
    have h := (hyp x).2
    rw [hJeq] at h
    exact h
  have h2 : fderiv ℝ (fun y => fderiv ℝ H y e) x e = K x :=
    (pdLineDeriv e (hG x)).unique h2'
  have h3 : fderiv ℝ (fun y => fderiv ℝ H y e) x e = Parisi.Local.secondDir H x e :=
    pdEvalConst e (hF x)
  exact ⟨h1, h3.symm.trans h2⟩

end Parisi.PinRemoval.Proofs
