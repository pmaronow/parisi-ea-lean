module
public import Parisi.SpectralMoments.Statements.Angular
import Mathlib.Tactic.Ring

public section
namespace Parisi
open Spatial

theorem smSignCost_of_phases (hp : SmPowerStatement) (hs : SmShortStatement)
    (hr : SmRealProductStatement) (hb : SmBoolProductStatement)
    (hf : SmFlipWaveStatement) (ha : SmAxisPhaseStatement) : SmSignCostStatement := by
  intro d L k s
  let z := fun j => ZMod.stdAddChar (s j * k j)
  have hnorm (x : ZMod L.val) : ‖ZMod.stdAddChar x‖ = 1 := by
    rw [ZMod.stdAddChar_apply, Circle.norm_coe]
  have hmean :
      mean (fun b : Axis d → Bool => smOsc (permuteAxes (Equiv.refl _) b k) s) =
        2 * (1 - ∏ j, (z j).re) := by
    simp only [smOsc, hf d L k s]
    exact hb d z
  rw [hmean]
  have hprod := hr d (fun j => (z j).re) fun j =>
    (Complex.abs_re_le_norm _).trans (hnorm (s j * k j)).le
  refine (mul_le_mul_of_nonneg_left hprod zero_le_two).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  dsimp only [z]
  rw [ha, hs L (s j) (k j)]
  have hj := hp _ (hnorm (k j)) (min (s j).val (-s j).val)
  rw [mul_left_comm (smAxisCost s j) 2]
  apply mul_le_mul_of_nonneg_left _ zero_le_two
  simpa [smAxisCost] using hj

theorem smReindex_of_signed (hm : SmSignedMapStatement)
    (hc : SmCutoffStatement) : SmReindexStatement := by
  intro d L W hw π b s
  unfold smEnergy
  apply Finset.sum_bijective (permuteAxes π b) (hm d L π b).1
  · intro k
    simp only [highModes, Finset.mem_filter, Finset.mem_univ, hc d L π b k]
  · intro k _
    rw [hw π b k]

theorem smAxes_of_reindex (hr : SmReindexStatement)
    (ha : SmAxisPhaseStatement) : SmAxesStatement := by
  intro d L W hw j
  let i : Axis d := ⟨0, d.property⟩
  refine Eq.trans ?_ (hr d L W hw (Equiv.swap i j) (fun _ => false) (axis i))
  unfold smEnergy
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [ha, ha]
  simp [permuteAxes]

theorem smAngular_of_axes (ha : SmAxisPhaseStatement) (hm : SmMeanSwapStatement)
    (hc : SmAxisMeanStatement) (hr : SmReindexStatement) (hj : SmAxesStatement)
    (hs : SmSignCostStatement) : SmAngularStatement := by
  intro d L W hw hn
  let A := highModes d L
  let r := smEnergy A W (unit d L)
  have he : ∀ j : Axis d, smEnergy A W (axis j) = r := hj d L W hw
  constructor
  · let _ : Nonempty (Axis d) := ⟨⟨0, d.property⟩⟩
    refine (hm (Axis d) _ A W (fun j k => smOsc k (axis j)) r he).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [ha d L k, hc d L k, mul_assoc]
  · intro s
    have h := hm (Axis d → Bool) _ A W
      (fun b k => smOsc (permuteAxes (Equiv.refl _) b k) s) (smEnergy A W s)
      (fun b => hr d L W hw (Equiv.refl _) b s)
    refine h.le.trans ((Finset.sum_le_sum fun k _ =>
      mul_le_mul_of_nonneg_right (hs d L k s) (hn k)).trans ?_)
    change _ ≤ (∑ j, smAxisCost s j) * r
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [← he j]
    unfold smEnergy
    simp only [Finset.mul_sum, mul_assoc, le_refl]

end Parisi
