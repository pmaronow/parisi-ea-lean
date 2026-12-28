module
public import Parisi.PinRemoval.Statements.Cut

namespace Parisi.PinRemoval.Proofs

open MeasureTheory
open scoped Classical
open Parisi.Spatial Parisi.Cascade

private theorem measurable_pathAt_coord {d : Dim} {L : Side} (α : Leaves d) (k : ℕ)
    (x : Torus d L) :
    Measurable (fun m : Marks (depth d) (Vec d L) => pathAt (pathMarks α m) k x) := by
  unfold pathAt
  refine Measurable.const_mul ?_ _
  refine Finset.measurable_fun_sum _ (fun i _ => ?_)
  by_cases h : i.val < k
  · simp only [h, ↓reduceIte]
    exact (measurable_pi_apply x).comp
      ((measurable_pi_apply (child α i)).comp (measurable_pi_apply i))
  · simp only [h, ↓reduceIte]
    exact measurable_const

private theorem measurable_gain {d : Dim} {L : Side} (B : Finset (Torus d L))
    (a : Leaves d) (σ : Spin (Torus d L)) :
    Measurable (fun m : Marks (depth d) (Vec d L) => PinRemoval.gain B m a σ) := by
  unfold PinRemoval.gain twist
  refine Finset.measurable_fun_sum _ (fun x _ => ?_)
  exact (measurable_const.mul (measurable_pathAt_coord a (depth d) x)).mul_const _

private theorem measurable_profileEnergy {d : Dim} {L : Side} (p : Parameters)
    (σ : Spin (Torus d L)) :
    Measurable (fun z : Noise (Torus d L) => profileEnergy p (torusK d L) z σ) := by
  unfold profileEnergy amplitudeEnergy
  refine Finset.measurable_fun_sum _ (fun e _ => ?_)
  exact ((measurable_pi_apply e).const_mul _).mul_const _

private theorem measurable_fixedMass {d : Dim} {L : Side} (p : Parameters)
    (P : Finset (Torus d L)) (σ : Spin (Torus d L)) :
    Measurable (fun z : Noise (Torus d L) => fixedMass p P z σ) := by
  unfold fixedMass
  by_cases h : σ ∈ pinEvent P
  · simp only [h, ↓reduceIte]
    exact (measurable_profileEnergy p σ).exp
  · simp only [h, ↓reduceIte]
    exact measurable_const

public theorem pinRemovalMassMeas : Parisi.pinRemovalMassMeasStatement := by
  intro p d L P B S hw u
  have hf : Measurable fun ω : Env d L => fixedMass p P ω.1 u.1 :=
    (measurable_fixedMass p P u.1).comp measurable_fst
  have hc : Measurable fun ω : Env d L => cutWeight S ω.2.1 u.2 :=
    (hw u.2).comp (measurable_fst.comp measurable_snd)
  have hg : Measurable fun ω : Env d L => Real.exp (PinRemoval.gain B ω.2.2 u.2.val u.1) :=
    (measurable_gain B u.2.val u.1).exp.comp (measurable_snd.comp measurable_snd)
  show Measurable fun ω : Env d L =>
    fixedMass p P ω.1 u.1 * cutWeight S ω.2.1 u.2 *
      Real.exp (PinRemoval.gain B ω.2.2 u.2.val u.1)
  exact (hf.mul hc).mul hg

end Parisi.PinRemoval.Proofs
