module
public import Parisi.MomentBound.Statements.Tests

@[expose] public section
namespace Parisi
open Spatial

theorem mbOsc_of_children (rows : MbRowsStatement) (law : MbLawStatement)
    (first : MbFirstStatement) (station : MbAtStatement) (lower : MbJensenStatement)
    (avg : MbOscMeanStatement) (meanLe : MbMeanStatement) : MbOscStatement := by
  intro geo p d L i m facts hm
  have hl := law p d L facts i ∅
  have hf := (first d L).1
  have hr := rows geo d L
  have ha := station geo p d L i m facts hf hr.2.2.2.1
  unfold mbOsc osc
  apply Finset.sup'_le
  intro s _
  apply meanLe d L
  intro x
  have hj := lower p d L i m hl hm (fun σ => mbX d L σ x) (hf x)
  rw [ha x] at hj
  exact le_trans (avg p d L i m hl hf ((first d L).2.1 m) (hr.2.2.2.2 m hm) x s)
    (mul_le_mul_of_nonneg_left (add_le_add hj le_rfl)
      (mul_nonneg (pow_nonneg (by norm_num : (0:ℝ) ≤ 128) m) (Real.rpow_nonneg (Nat.cast_nonneg _) _)))

theorem mbRms_of_children (rows : MbRowsStatement) (law : MbLawStatement)
    (first : MbFirstStatement) (station : MbAtStatement)
    (avg : MbRmsMeanStatement) (meanLe : MbMeanStatement) : MbRmsStatement := by
  intro geo p d L i m facts hm
  have hl := law p d L facts i ∅
  have hf := (first d L).1
  have hr := rows geo d L
  have ha := station geo p d L i m facts hf hr.2.2.2.1
  have h := meanLe d L (fun x => expect p i ∅ (fun σ => (mbPower d L m σ x)^2)) _
    (avg p d L i m hl hf hr.2.2.1 hm ha)
  exact (Real.sqrt_le_sqrt h).trans_eq (by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)])

theorem mbTests_of_children (rows : MbRowsStatement) (law : MbLawStatement)
    (first : MbFirstStatement) (station : MbAtStatement) (lower : MbJensenStatement)
    (avg : MbOscMeanStatement) (meanLe : MbMeanStatement) (avgSq : MbRmsMeanStatement) :
    MbTestsStatement := by
  have ho := mbOsc_of_children rows law first station lower avg meanLe
  have hr := mbRms_of_children rows law first station avgSq meanLe
  intro geo p d L i m facts hm
  have hf := (first d L).1
  have ha := station geo p d L i m facts hf (rows geo d L).2.2.2.1
  refine ⟨ha, ?_, ho geo p d L i m facts hm, hr geo p d L i m facts hm⟩
  obtain ⟨w, hw, _, _, he⟩ := law p d L facts i ∅
  have hu : First 2 (fun σ => |mbX d L σ 0|^(2*m)) := by
    intro σ τ h
    exact congrArg (fun a : ℝ => |a|^(2*m)) (hf 0 σ τ h)
  rw [← ha 0, he _ hu]
  exact Finset.sum_nonneg (fun q _ => mul_nonneg (hw q) (pow_nonneg (abs_nonneg _) _))

end Parisi
