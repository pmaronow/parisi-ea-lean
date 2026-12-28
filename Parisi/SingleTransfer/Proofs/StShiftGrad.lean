module
public import Parisi.SingleTransfer.Statements.Orbit

namespace Parisi.SingleTransfer.Proofs

open scoped ContDiff
open Parisi Parisi.ST Parisi.Local

private def reindexL {I : Type} [Fintype I] (e : I → I) : (I → ℝ) →L[ℝ] (I → ℝ) where
  toFun v i := v (e i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := continuous_pi fun i => continuous_apply (e i)

private lemma reindexL_apply {I : Type} [Fintype I] (e : I → I) (v : I → ℝ) :
    reindexL e v = fun i => v (e i) := rfl

private lemma smooth_reindex {I : Type} [Fintype I] (e : I → I) (g : (I → ℝ) → ℝ)
    (hg : ContDiff ℝ ∞ g) : ContDiff ℝ ∞ fun v : I → ℝ => g (fun i => v (e i)) :=
  hg.comp (reindexL e).contDiff

private lemma energy_reindex {I : Type} [Fintype I] [DecidableEq I] (e : I → I)
    (he : Function.Bijective e) (g : (I → ℝ) → ℝ) (hg : ContDiff ℝ ∞ g) (w : I → ℝ) :
    energyGrad (fun v : I → ℝ => g (fun i => v (e i))) w = energyGrad g (fun i => w (e i)) := by
  have hdiff : DifferentiableAt ℝ g (reindexL e w) :=
    (hg.differentiable (by simp)).differentiableAt
  have hcomp : HasFDerivAt (g ∘ reindexL e)
      ((fderiv ℝ g (reindexL e w)).comp (reindexL e : (I → ℝ) →L[ℝ] (I → ℝ))) w :=
    hdiff.hasFDerivAt.comp w (reindexL e).hasFDerivAt
  have hfd : ∀ i, fderiv ℝ (fun v : I → ℝ => g (fun j => v (e j))) w (Pi.single i 1) =
      fderiv ℝ g (reindexL e w) (reindexL e (Pi.single i 1)) := by
    intro i
    have h1 : (fun v : I → ℝ => g (fun j => v (e j))) = g ∘ reindexL e := rfl
    rw [h1, hcomp.fderiv]
    rfl
  have hsingle : ∀ i, reindexL e (Pi.single i 1) =
      Pi.single ((Equiv.ofBijective e he).symm i) 1 := by
    intro i
    funext j
    have hiff : e j = i ↔ j = (Equiv.ofBijective e he).symm i :=
      ((Equiv.ofBijective e he).eq_symm_apply).symm
    simp only [reindexL_apply, Pi.single_apply, hiff]
  calc energyGrad (fun v : I → ℝ => g (fun i => v (e i))) w
      = ∑ i, (fderiv ℝ g (reindexL e w) (Pi.single ((Equiv.ofBijective e he).symm i) 1)) ^ 2 := by
        unfold energyGrad
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hfd, hsingle]
    _ = ∑ j, (fderiv ℝ g (reindexL e w) (Pi.single j 1)) ^ 2 :=
        Equiv.sum_comp (Equiv.ofBijective e he).symm
          (fun j => (fderiv ℝ g (reindexL e w) (Pi.single j 1)) ^ 2)
    _ = energyGrad g (fun i => w (e i)) := rfl

public theorem StShiftGrad : Parisi.StShiftGradStatement := by
  unfold Parisi.StShiftGradStatement
  intro d L f b hf a hbij
  unfold Parisi.ST.SmoothBound at hf ⊢
  obtain ⟨hsm, hgrad⟩ := hf
  refine ⟨fun σ => ?_, fun w σ => ?_⟩
  · exact smooth_reindex (shiftCol a) (fun u => f u (shiftX a σ)) (hsm (shiftX a σ))
  · refine (energy_reindex (shiftCol a) hbij (fun u => f u (shiftX a σ))
      (hsm (shiftX a σ)) w).le.trans ?_
    exact hgrad (shiftW a w) (shiftX a σ)

end Parisi.SingleTransfer.Proofs
