module
public import Parisi.AuxLevel.Statements.Regularity
public import Mathlib.Analysis.Calculus.FDeriv.Measurable

namespace Parisi.AuxLevel.Proofs

open Parisi Parisi.Spatial

private lemma profileEnergy_noise_continuous (p : Parameters) (d : Dim) (L : Side) :
    Continuous (fun z : ALInput d L => profileEnergy p (torusK d L) (noisePart z)) := by
  apply continuous_pi
  intro σ
  have h : ∀ z : ALInput d L, profileEnergy p (torusK d L) (noisePart z) σ =
      ∑ e, amplitudes p (torusK d L) e * z (Sum.inl e) * feature σ e := fun z => rfl
  simp only [h]
  refine continuous_finsetSum _ fun e _ => ?_
  exact ((continuous_const.mul (continuous_apply (Sum.inl e))).mul continuous_const)

private lemma levelFun_joint_continuous (p : Parameters) (d : Dim) (L : Side) (k : ℕ)
    (hc : alContinuous d L) :
    Continuous (fun q : ALInput d L × Vec d L => levelFun p q.1 1 k q.2) := by
  have hH := profileEnergy_noise_continuous p d L
  have h := hc (depth d - k) (Nat.sub_le _ _)
  exact h.comp ((hH.comp continuous_fst).prodMk continuous_snd)

public theorem ALGradMeas : Parisi.ALGradMeasStatement := by
  intro p d L hc k _hk i
  have hf : Continuous (Function.uncurry fun z : ALInput d L => levelFun p z 1 k) :=
    levelFun_joint_continuous p d L k hc
  exact measurable_fderiv_apply_const_with_param ℝ hf (Pi.single i 1)

end Parisi.AuxLevel.Proofs
