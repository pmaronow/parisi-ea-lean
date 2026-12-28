module
public import Parisi.AuxPath.Statements.Tower

namespace Parisi.AuxPath.Proofs
open Parisi Parisi.Spatial Parisi.AuxPath

variable {d : Dim} {L : Side}

private lemma allowed_curv (H B : Cube d L → ℝ) (k : ℕ) (hB : prefixRegular H B)
    (hk : k ≤ depth d) :
    allowed (fun (w : Hist d L (depth d)) (_ : Cube d L) => prefixCurv H B k w)
      (2 * (depth d + 1 : ℝ)) := by
  obtain ⟨_, _, hmeas, hbd⟩ := hB k hk
  refine ⟨by positivity, ?_, fun w _ => hbd w⟩
  exact hmeas.comp measurable_fst

private lemma allowed_sq (H B : Cube d L → ℝ) (k : ℕ) (hB : prefixRegular H B)
    (hk : k ≤ depth d) :
    allowed (fun (w : Hist d L (depth d)) (_ : Cube d L) => prefixMean H B k w ^ 2) 1 := by
  obtain ⟨⟨hmeas, _, _⟩, hbd1, _, _⟩ := hB k hk
  refine ⟨zero_le_one, ?_, fun w _ => ?_⟩
  · exact (hmeas.pow_const 2).comp measurable_fst
  · have h0 := abs_nonneg (prefixMean H B k w)
    have h2 := sq_abs (prefixMean H B k w)
    have h1 := hbd1 w
    rw [abs_of_nonneg (sq_nonneg (prefixMean H B k w))]
    nlinarith [mul_nonneg h0 (sub_nonneg.2 h1)]

public theorem auxPathRateRec : Parisi.auxPathRateRecStatement := by
  intro d L H B hH hB k hk a hyp
  obtain ⟨-, hlin, -⟩ := hH
  have hk1 : k + 1 ≤ depth d := Nat.succ_le_of_lt hk
  have hL : initial H (fun w _ => prefixCurv H B k w + a * prefixMean H B k w ^ 2)
      = responseAt H B k + a * prefixSquare H B k :=
    hlin _ _ a _ _ (allowed_curv H B k hB hk.le) (allowed_sq H B k hB hk.le)
  have hR : initial H (fun w _ => prefixCurv H B (k+1) w + a * prefixMean H B (k+1) w ^ 2)
      = responseAt H B (k+1) + a * prefixSquare H B (k+1) :=
    hlin _ _ a _ _ (allowed_curv H B (k+1) hB hk1) (allowed_sq H B (k+1) hB hk1)
  linear_combination hR + hyp - hL

end Parisi.AuxPath.Proofs
