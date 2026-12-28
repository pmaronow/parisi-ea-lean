module
public import Parisi.AuxPath.Statements.Aggregate

namespace Parisi.AuxPath.Proofs

open Parisi Parisi.AuxPath Parisi.Spatial MeasureTheory

private theorem measurable_profileEnergy_aux (p : Parameters) (d : Dim) (L : Side) :
    Measurable (fun ω : Noise (Torus d L) => profileEnergy p (torusK d L) ω) := by
  refine measurable_pi_iff.mpr (fun σ => ?_)
  unfold profileEnergy amplitudeEnergy
  refine Finset.measurable_sum _ (fun e _ => ?_)
  exact ((measurable_pi_apply e).const_mul _).mul_const _

private theorem measurable_pathAt_aux (d : Dim) (L : Side) (k : ℕ) :
    Measurable (fun w : Spatial.Path d L => pathAt w k) := by
  refine measurable_pi_iff.mpr (fun x => ?_)
  unfold pathAt
  refine Measurable.const_mul ?_ _
  refine Finset.measurable_sum _ (fun i _ => ?_)
  by_cases h : i.val < k
  · simp only [h, ↓reduceIte]
    exact (measurable_pi_apply x).comp (measurable_pi_apply i)
  · simp only [h, ↓reduceIte]
    exact measurable_const

public theorem auxPathPrefixJoint : Parisi.auxPathPrefixJointStatement := by
  intro p d L hc B hB k _hk f
  have hdep : depth d - k ≤ depth d := Nat.sub_le _ _
  have hctl := hc B (depth d - k) hdep
  have hΦ : Measurable (fun q : Noise (Torus d L) × Spatial.Path d L =>
      profileEnergy p (torusK d L) q.1) :=
    (measurable_profileEnergy_aux p d L).comp measurable_fst
  have hΨ : Measurable (fun q : Noise (Torus d L) × Spatial.Path d L => pathAt q.2 k) :=
    (measurable_pathAt_aux d L k).comp measurable_snd
  have hmeas : Measurable (fun q : Noise (Torus d L) × Spatial.Path d L =>
      dOne (profileEnergy p (torusK d L) q.1) B (depth d - k) (pathAt q.2 k)) :=
    hctl.1.comp (hΦ.prodMk hΨ)
  refine ⟨hmeas, ?_⟩
  intro ω w
  exact (hctl.2.2 1 zero_le_one hB (profileEnergy p (torusK d L) ω) (pathAt w k)).1

end Parisi.AuxPath.Proofs
