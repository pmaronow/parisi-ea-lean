module
public import Parisi.SingleTransfer.Statements.Orbit

namespace Parisi.SingleTransfer.Proofs

open scoped ContDiff
open Parisi Parisi.Spatial Parisi.ST Parisi.Local

private noncomputable def stlNoiseCLM (d : Dim) (L : Side) :
    (Inputs d L → ℝ) →L[ℝ] (Noise (Torus d L)) :=
  ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (Sum.inl i)

private theorem stlNoiseCLM_eq_noisePart {d : Dim} {L : Side} (z : Inputs d L → ℝ) :
    stlNoiseCLM d L z = noisePart z :=
  rfl

private theorem stl_fderiv_lift {d : Dim} {L : Side} {h : Noise (Torus d L) → ℝ}
    (hh : ContDiff ℝ ∞ h) (z v : Inputs d L → ℝ) :
    fderiv ℝ (fun z => h (stlNoiseCLM d L z)) z v =
      fderiv ℝ h (stlNoiseCLM d L z) (stlNoiseCLM d L v) := by
  have hd : DifferentiableAt ℝ h (stlNoiseCLM d L z) :=
    (hh.differentiable (by simp)).differentiableAt
  have hc : HasFDerivAt (fun z => h (stlNoiseCLM d L z))
      ((fderiv ℝ h (stlNoiseCLM d L z)).comp (stlNoiseCLM d L : (Inputs d L → ℝ) →L[ℝ] _))
      z :=
    hd.hasFDerivAt.comp z (stlNoiseCLM d L).hasFDerivAt
  rw [hc.fderiv]
  rfl

private theorem stl_inl_basis {d : Dim} {L : Side} (j : Features (Torus d L)) :
    stlNoiseCLM d L (Pi.single (Sum.inl j) 1) = Pi.single j 1 := by
  funext i
  simp [stlNoiseCLM, Pi.single_apply]

private theorem stl_inr_basis {d : Dim} {L : Side} (k : Fin (depth d) × Torus d L) :
    stlNoiseCLM d L (Pi.single (Sum.inr k) 1) = 0 := by
  funext i
  simp [stlNoiseCLM]

private theorem stl_energyGrad_lift {d : Dim} {L : Side} {h : Noise (Torus d L) → ℝ}
    (hh : ContDiff ℝ ∞ h) (z : Inputs d L → ℝ) :
    energyGrad (fun z => h (stlNoiseCLM d L z)) z = energyGrad h (stlNoiseCLM d L z) := by
  unfold energyGrad
  rw [Fintype.sum_sum_type]
  simp only [stl_fderiv_lift hh, stl_inl_basis, stl_inr_basis, map_zero, ne_eq,
    OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Finset.sum_const_zero, add_zero]

public theorem StNoiseLift : Parisi.StNoiseLiftStatement := by
  intro d L f u hS hU
  obtain ⟨hsm, hgrad⟩ := hS
  have hh : ContDiff ℝ ∞ (fun v : Noise (Torus d L) => f v (allPlus (Torus d L))) :=
    hsm (allPlus (Torus d L))
  have hEq : plusEval (liftObs f) =
      fun z => (fun v : Noise (Torus d L) => f v (allPlus (Torus d L))) (stlNoiseCLM d L z) :=
    rfl
  unfold Parisi.ST.EnergyControl
  refine ⟨hU, ?_, ?_⟩
  · rw [hEq]
    exact hh.comp (stlNoiseCLM d L).contDiff
  · intro z
    rw [hEq, stl_energyGrad_lift hh z, stlNoiseCLM_eq_noisePart]
    exact hgrad (noisePart z) (allPlus (Torus d L))

end Parisi.SingleTransfer.Proofs
