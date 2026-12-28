module
public import Parisi.AuxPath.Statements.Tower

namespace Parisi.AuxPath.Proofs

open Parisi Parisi.Spatial Parisi.AuxPath

variable {d : Dim} {L : Side}

private theorem pathAt_zero (z : Path d L) : pathAt z 0 = 0 := by
  funext x
  simp [pathAt]

private theorem responseAt_zero_eq (H B : Cube d L → ℝ) (hL : rootLinear H) :
    responseAt H B 0 = dTwo H B (depth d) 0 := by
  rcases hL with ⟨hc, -, -⟩
  have hfun : (fun (w : Path d L) (_ : Cube d L) => prefixCurv H B 0 w) =
      fun (_ : Path d L) (_ : Cube d L) => dTwo H B (depth d) 0 := by
    funext w σ
    simp only [prefixCurv, Nat.sub_zero, pathAt_zero]
  exact (congrArg (initial H) hfun).trans (hc _)

private theorem firstLaw_const_one (H : Cube d L → ℝ) (x : Vec d L)
    (h : firstLaw H 0 x) : dOne H (fun _ => 1) 0 x = 1 := by
  obtain ⟨w, -, hsum, hB⟩ := h
  rw [hB]
  simp [hsum]

private theorem dTwo_zero_eq (hS : scalarFacts d L) (H B : Cube d L → ℝ)
    (hB : ∀ σ, B σ ^ 2 = 1) (x : Vec d L) :
    dTwo H B 0 x = 1 - dOne H B 0 x ^ 2 := by
  obtain ⟨-, -, hfirst, hterm, -, -⟩ := hS
  have hv := hterm H B x
  have hf := hfirst H 0 (Nat.zero_le _) x
  have hsq : sqTest B = fun _ => 1 := funext fun σ => hB σ
  rw [hv]
  unfold varianceAt
  rw [hsq, firstLaw_const_one H x hf]

private theorem prefixCurv_depth (hS : scalarFacts d L) (H B : Cube d L → ℝ)
    (hB : ∀ σ, B σ ^ 2 = 1) (w : Path d L) :
    prefixCurv H B (depth d) w = 1 - prefixMean H B (depth d) w ^ 2 := by
  unfold prefixCurv prefixMean
  rw [Nat.sub_self]
  exact dTwo_zero_eq hS H B hB (pathAt w (depth d))

private theorem responseAt_depth_eq (hS : scalarFacts d L) (H B : Cube d L → ℝ)
    (hB : ∀ σ, B σ ^ 2 = 1) (hL : rootLinear H) (hR : prefixRegular H B) :
    responseAt H B (depth d) = 1 - prefixSquare H B (depth d) := by
  rcases hL with ⟨hc, hlin, -⟩
  obtain ⟨⟨hm, -, -⟩, hbd, -, -⟩ := hR (depth d) le_rfl
  have hfun : (fun (w : Path d L) (_ : Cube d L) => prefixCurv H B (depth d) w) =
      fun (w : Path d L) (σ : Cube d L) =>
        (fun (_ : Path d L) (_ : Cube d L) => (1 : ℝ)) w σ +
          (-1) * (fun (w : Path d L) (_ : Cube d L) => prefixMean H B (depth d) w ^ 2) w σ := by
    funext w σ
    show prefixCurv H B (depth d) w = 1 + (-1) * prefixMean H B (depth d) w ^ 2
    rw [prefixCurv_depth hS H B hB w]
    ring
  have hF : allowed (fun (_ : Path d L) (_ : Cube d L) => (1 : ℝ)) 1 :=
    ⟨zero_le_one, measurable_const, fun _ _ => by simp⟩
  have hG : allowed (fun (w : Path d L) (_ : Cube d L) => prefixMean H B (depth d) w ^ 2) 1 := by
    refine ⟨zero_le_one, ?_, ?_⟩
    · exact (hm.pow_const 2).comp measurable_fst
    · intro w σ
      show |prefixMean H B (depth d) w ^ 2| ≤ 1
      rw [abs_of_nonneg (sq_nonneg _)]
      nlinarith [sq_abs (prefixMean H B (depth d) w), abs_nonneg (prefixMean H B (depth d) w),
        hbd w]
  have hlin' := hlin (fun (_ : Path d L) (_ : Cube d L) => (1 : ℝ))
    (fun (w : Path d L) (_ : Cube d L) => prefixMean H B (depth d) w ^ 2) (-1) 1 1 hF hG
  have hconst : initial H (fun (_ : Path d L) (_ : Cube d L) => (1 : ℝ)) = 1 := hc 1
  calc responseAt H B (depth d)
      = initial H (fun (w : Path d L) (σ : Cube d L) =>
          (fun (_ : Path d L) (_ : Cube d L) => (1 : ℝ)) w σ +
            (-1) * (fun (w : Path d L) (_ : Cube d L) => prefixMean H B (depth d) w ^ 2) w σ) :=
        congrArg (initial H) hfun
    _ = initial H (fun (_ : Path d L) (_ : Cube d L) => (1 : ℝ)) +
          (-1) * initial H (fun (w : Path d L) (_ : Cube d L) => prefixMean H B (depth d) w ^ 2) :=
        hlin'
    _ = 1 - prefixSquare H B (depth d) := by
        rw [hconst]
        unfold prefixSquare
        ring

public theorem auxPathEndpoints : Parisi.auxPathEndpointsStatement := by
  unfold Parisi.auxPathEndpointsStatement
  intro d L hS H B hB hL hR
  exact ⟨responseAt_zero_eq H B hL, responseAt_depth_eq hS H B hB hL hR⟩

end Parisi.AuxPath.Proofs
