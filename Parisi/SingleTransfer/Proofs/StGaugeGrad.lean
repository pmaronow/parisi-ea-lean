module
public import Parisi.SingleTransfer.Statements.Orbit

namespace Parisi.SingleTransfer.Proofs

open scoped ContDiff
open Parisi.Local

private theorem stgg_sign_sq (b : Bool) : Parisi.sign b ^ 2 = 1 := by
  cases b <;> simp [Parisi.sign]

private theorem stgg_feature_sq {V : Type} (τ : Parisi.Spin V) (j : Parisi.Features V) :
    Parisi.feature τ j ^ 2 = 1 := by
  rcases j with i | e
  · exact stgg_sign_sq (τ i)
  · obtain ⟨s, hs⟩ := e
    induction s using Sym2.ind with
    | h i j =>
      show (Parisi.sign (τ i) * Parisi.sign (τ j)) ^ 2 = 1
      rw [mul_pow, stgg_sign_sq, stgg_sign_sq, one_mul]

private def stgg_signMap {I : Type} [DecidableEq I] (ε : I → ℝ) : (I → ℝ) →L[ℝ] (I → ℝ) :=
  ContinuousLinearMap.pi fun i => ε i • ContinuousLinearMap.proj i

private theorem stgg_signMap_apply {I : Type} [DecidableEq I] (ε : I → ℝ) (x : I → ℝ)
    (i : I) : stgg_signMap ε x i = ε i * x i := by
  simp [stgg_signMap]

private theorem stgg_signMap_single {I : Type} [DecidableEq I] (ε : I → ℝ) (i : I) :
    stgg_signMap ε (Pi.single i 1) = ε i • Pi.single i 1 := by
  funext j
  rw [stgg_signMap_apply, Pi.smul_apply, smul_eq_mul]
  by_cases h : j = i
  · subst h
    simp
  · simp [h]

private theorem stgg_fderiv_signMap {I : Type} [Fintype I] [DecidableEq I] (ε : I → ℝ)
    (F : (I → ℝ) → ℝ) (hF : ContDiff ℝ ∞ F) (w : I → ℝ) (i : I) :
    fderiv ℝ (fun v => F (stgg_signMap ε v)) w (Pi.single i 1) =
      ε i * fderiv ℝ F (stgg_signMap ε w) (Pi.single i 1) := by
  have hFd : HasFDerivAt F (fderiv ℝ F (stgg_signMap ε w)) (stgg_signMap ε w) :=
    ((hF.differentiable (by simp)) (stgg_signMap ε w)).hasFDerivAt
  have h1 : HasFDerivAt (fun v => F (stgg_signMap ε v))
      ((fderiv ℝ F (stgg_signMap ε w)).comp (stgg_signMap ε : (I → ℝ) →L[ℝ] (I → ℝ))) w :=
    hFd.comp w (stgg_signMap ε).hasFDerivAt
  rw [h1.fderiv, ContinuousLinearMap.comp_apply, stgg_signMap_single, map_smul, smul_eq_mul]

private theorem stgg_energy_signMap {I : Type} [Fintype I] [DecidableEq I] (ε : I → ℝ)
    (hε : ∀ i, ε i ^ 2 = 1) (F : (I → ℝ) → ℝ) (hF : ContDiff ℝ ∞ F) (w : I → ℝ) :
    energyGrad (fun v => F (stgg_signMap ε v)) w = energyGrad F (stgg_signMap ε w) := by
  unfold energyGrad
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [stgg_fderiv_signMap ε F hF w i, mul_pow, hε i, one_mul]

public theorem StGaugeGrad : Parisi.StGaugeGradStatement := by
  intro d L f b hR τ w σ
  obtain ⟨-, hcd, -, -, hen⟩ := hR
  have hgn : ∀ v : Parisi.Noise (Parisi.Torus d L),
      stgg_signMap (Parisi.feature τ) v = Parisi.Local.gaugeNoise τ v := by
    intro v
    funext j
    rw [stgg_signMap_apply]
    rfl
  have hsm : ContDiff ℝ ∞
      (fun v => f (Parisi.Local.gaugeNoise τ v) (Parisi.Local.spinProduct τ σ)) := by
    have h2 : (fun v => f (Parisi.Local.gaugeNoise τ v) (Parisi.Local.spinProduct τ σ)) =
        (fun u => f u (Parisi.Local.spinProduct τ σ)) ∘ stgg_signMap (Parisi.feature τ) := by
      funext v
      rw [Function.comp_apply, hgn]
    rw [h2]
    exact (hcd _).comp (stgg_signMap (Parisi.feature τ)).contDiff
  have h3 := stgg_energy_signMap (Parisi.feature τ) (stgg_feature_sq τ)
    (fun u => f u (Parisi.Local.spinProduct τ σ))
    (hcd (Parisi.Local.spinProduct τ σ)) w
  simp only [hgn] at h3
  refine ⟨hsm, ?_⟩
  rw [h3]
  exact hen (Parisi.Local.gaugeNoise τ w) (Parisi.Local.spinProduct τ σ)

end Parisi.SingleTransfer.Proofs
