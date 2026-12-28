module
public import Parisi.OddIteration.Statements.Cost

namespace Parisi.OddIteration.Proofs

open Parisi Parisi.Spatial

private lemma oiX_pos_of (C : ℝ) (m n v b : ℕ) (hC : 0 < C) (hn : 1 ≤ n) :
    0 < oiX C m n v b := by
  unfold oiX
  have h1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have h2 : (0:ℝ) ≤ v := by positivity
  have h3 : (0:ℝ) ≤ b := by positivity
  have h4 : (0:ℝ) ≤ 100 * (m:ℝ)^3 := by positivity
  exact mul_pos (by linarith) (by linarith)

private lemma oiG_pos_of (C : ℝ) (m n v b : ℕ) (hC : 0 < C) (hn : 1 ≤ n) :
    0 < oiG C m n v b := by
  have hX := oiX_pos_of C m n v b hC hn
  have hH : 0 < oiH C m n v b := by
    unfold oiH
    exact mul_pos (by norm_num) (pow_pos hX _)
  unfold oiG
  exact pow_pos (mul_pos (by norm_num) hH) _

private lemma oiPin_exp_bound (d : Dim) (C : ℝ) (A m b n v R : ℕ)
    (hC : 0 < C) (hm : 4 ≤ m) (hn : 1 ≤ n) (hv : 1 ≤ v)
    (hLogG : oiLogGStatement) (hLogPin : oiLogPinStatement)
    (hext : extended d A m b n v R) :
    oiG C m n v b ≤ budget d (oiPinExp C A) m := by
  have hx : (0:ℝ) < (d.val : ℝ) := by exact_mod_cast d.property
  have hGpos := oiG_pos_of C m n v b hC hn
  have hlog : Real.log (oiG C m n v b) ≤
      60*(C+110)*((m:ℝ)^4 + (m:ℝ)^3 * Real.log ((n:ℝ)+v+b)) :=
    hLogG C m n v b hC hm hn hv
  have hpin := hLogPin d A m b n v R hext
  have hc : (0:ℝ) ≤ 60*(C+110) := by linarith
  have hkey : Real.log (oiG C m n v b) ≤ oiPinExp C A * Real.log (d.val : ℝ) / m := by
    calc Real.log (oiG C m n v b)
        ≤ 60*(C+110)*((m:ℝ)^4 + (m:ℝ)^3 * Real.log ((n:ℝ)+v+b)) := hlog
      _ ≤ 60*(C+110)*((9+3*(A:ℝ))*A*Real.log (d.val : ℝ) / m) :=
          mul_le_mul_of_nonneg_left hpin hc
      _ = oiPinExp C A * Real.log (d.val : ℝ) / m := by
          unfold oiPinExp; ring
  have hbudget : budget d (oiPinExp C A) m
      = Real.exp (Real.log (d.val : ℝ) * (oiPinExp C A / m)) := by
    unfold budget
    exact Real.rpow_def_of_pos hx _
  rw [hbudget]
  calc oiG C m n v b = Real.exp (Real.log (oiG C m n v b)) := (Real.exp_log hGpos).symm
    _ ≤ Real.exp (Real.log (d.val : ℝ) * (oiPinExp C A / m)) := by
        apply Real.exp_le_exp.mpr
        calc Real.log (oiG C m n v b)
            ≤ oiPinExp C A * Real.log (d.val : ℝ) / m := hkey
          _ = Real.log (d.val : ℝ) * (oiPinExp C A / m) := by ring

public theorem OiPinBound : Parisi.oiPinBoundStatement := by
  unfold Parisi.oiPinBoundStatement Parisi.oiPinCostStatement
  intro hLogG hLogPin d C A m b n v R hC hext
  have hm : 4 ≤ m ∧ 1 ≤ n ∧ 1 ≤ v := by
    unfold Parisi.Spatial.extended Parisi.Spatial.regime at hext
    exact ⟨hext.1.2.1, hext.1.2.2.1, hext.2.1⟩
  exact oiPin_exp_bound d C A m b n v R hC hm.1 hm.2.1 hm.2.2 hLogG hLogPin hext

end Parisi.OddIteration.Proofs
