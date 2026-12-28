module
public import Parisi.PinProducts.Statements.Gaussian

namespace Parisi.PinProducts.Proofs

open Parisi

private lemma slope_v_pos (p : Parameters) (d : Dim) : 0 < PP.v p d := by
  unfold PP.v
  have hd : (0 : ℝ) < (d.val : ℝ) := by exact_mod_cast d.pos
  have ht : 0 < p.t := p.ht
  exact div_pos ht (mul_pos two_pos hd)

private lemma scaled_sq_le (v₀ : ℝ) (hv : 0 < v₀) (w : PP.Tag) :
    PP.scaled v₀ w ^ 2 ≤ 1 / 4 := by
  cases w with
  | stay => norm_num [PP.scaled]
  | split =>
    have h0 : 0 < Real.exp (-8 * v₀) := Real.exp_pos _
    have h1 : Real.exp (-8 * v₀) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have hmul : Real.exp (-8 * v₀) * Real.exp (-8 * v₀) ≤ 1 := by nlinarith
    have hsq : (-Real.exp (-8 * v₀) / 4) ^ 2
        = Real.exp (-8 * v₀) * Real.exp (-8 * v₀) / 16 := by ring
    show (-Real.exp (-8 * v₀) / 4) ^ 2 ≤ 1 / 4
    rw [hsq]
    linarith
  | mark => norm_num [PP.scaled]
  | idle => norm_num [PP.scaled]

private lemma quarter_div_v (p : Parameters) (d : Dim) :
    (1 / 4 : ℝ) / PP.v p d = (d.val : ℝ) / (2 * p.t) := by
  unfold PP.v
  have hd : (0 : ℝ) < (d.val : ℝ) := by exact_mod_cast d.pos
  have ht : 0 < p.t := p.ht
  have hd' : (d.val : ℝ) ≠ 0 := hd.ne'
  have ht' : p.t ≠ 0 := ht.ne'
  field_simp
  ring

private lemma slope_sq_eq (p : Parameters) (d : Dim) (w : PP.Tag) :
    (PP.scaled (PP.v p d) w / PP.v p d * Real.sqrt (PP.v p d)) ^ 2
      = PP.scaled (PP.v p d) w ^ 2 / PP.v p d := by
  have hv : 0 < PP.v p d := slope_v_pos p d
  have hv' : PP.v p d ≠ 0 := hv.ne'
  rw [mul_pow, div_pow, Real.sq_sqrt hv.le]
  field_simp

private lemma intercept_abs_le (w : PP.Tag) : |PP.intercept w| ≤ 1 := by
  cases w <;> norm_num [PP.intercept]

public theorem PPGSlopeBound : Parisi.PPGSlopeBoundStatement := by
  unfold Parisi.PPGSlopeBoundStatement
  intro p d w
  refine ⟨intercept_abs_le w, ?_⟩
  have hv : 0 < PP.v p d := slope_v_pos p d
  have hbound : PP.scaled (PP.v p d) w ^ 2 ≤ 1 / 4 := scaled_sq_le (PP.v p d) hv w
  rw [slope_sq_eq p d w, ← quarter_div_v p d]
  exact (div_le_div_iff_of_pos_right hv).mpr hbound

end Parisi.PinProducts.Proofs
