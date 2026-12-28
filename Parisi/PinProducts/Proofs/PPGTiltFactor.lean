module
public import Parisi.PinProducts.Statements.Gaussian

namespace Parisi.PinProducts.Proofs

open MeasureTheory

private lemma v_pos (p : Parisi.Parameters) (d : Parisi.Dim) :
    0 < Parisi.PP.v p d := by
  unfold Parisi.PP.v
  have hd : (0 : ℝ) < ((d : ℕ) : ℝ) := Nat.cast_pos.mpr (PNat.pos d)
  exact div_pos p.ht (mul_pos two_pos hd)

private lemma factor_mul_exp (p : Parisi.Parameters) (d : Parisi.Dim) (w : Parisi.PP.Tag)
    (a x : ℝ) :
    Parisi.PP.factor p d w x * Real.exp (a * (Real.sqrt (Parisi.PP.v p d) * x)) =
      Parisi.PP.intercept w * Real.exp (a * Real.sqrt (Parisi.PP.v p d) * x) +
        (Parisi.PP.scaled (Parisi.PP.v p d) w / Parisi.PP.v p d * Real.sqrt (Parisi.PP.v p d)) *
          (x * Real.exp (a * Real.sqrt (Parisi.PP.v p d) * x)) := by
  have he : a * (Real.sqrt (Parisi.PP.v p d) * x) = a * Real.sqrt (Parisi.PP.v p d) * x := by
    ring
  unfold Parisi.PP.factor
  rw [he]
  ring

private lemma response_eq (p : Parisi.Parameters) (d : Parisi.Dim) (w : Parisi.PP.Tag)
    (a : ℝ) :
    Parisi.PP.intercept w * Real.exp ((a * Real.sqrt (Parisi.PP.v p d)) ^ 2 / 2) +
      (Parisi.PP.scaled (Parisi.PP.v p d) w / Parisi.PP.v p d * Real.sqrt (Parisi.PP.v p d)) *
        ((a * Real.sqrt (Parisi.PP.v p d)) *
          Real.exp ((a * Real.sqrt (Parisi.PP.v p d)) ^ 2 / 2)) =
      Parisi.PP.response p d w a := by
  have hv : 0 < Parisi.PP.v p d := v_pos p d
  have hs : Real.sqrt (Parisi.PP.v p d) ^ 2 = Parisi.PP.v p d := Real.sq_sqrt hv.le
  have hexp : (a * Real.sqrt (Parisi.PP.v p d)) ^ 2 / 2 = Parisi.PP.v p d * a ^ 2 / 2 := by
    rw [mul_pow, hs]
    ring
  have hne : Parisi.PP.v p d ≠ 0 := hv.ne'
  have hB : Parisi.PP.scaled (Parisi.PP.v p d) w / Parisi.PP.v p d * Real.sqrt (Parisi.PP.v p d) *
      (a * Real.sqrt (Parisi.PP.v p d)) = Parisi.PP.scaled (Parisi.PP.v p d) w * a := by
    calc Parisi.PP.scaled (Parisi.PP.v p d) w / Parisi.PP.v p d * Real.sqrt (Parisi.PP.v p d) *
          (a * Real.sqrt (Parisi.PP.v p d))
        = Parisi.PP.scaled (Parisi.PP.v p d) w / Parisi.PP.v p d *
            Real.sqrt (Parisi.PP.v p d) ^ 2 * a := by ring
      _ = Parisi.PP.scaled (Parisi.PP.v p d) w / Parisi.PP.v p d * Parisi.PP.v p d * a := by
            rw [hs]
      _ = Parisi.PP.scaled (Parisi.PP.v p d) w * a := by
            field_simp
  rw [hexp, Parisi.PP.response]
  linear_combination (Real.exp (Parisi.PP.v p d * a ^ 2 / 2)) * hB

public theorem PPGTiltFactor : Parisi.PPGTiltFactorStatement := by
  intro h p d w a
  dsimp only
  obtain ⟨h1, h2, h3, h4⟩ := h (a * Real.sqrt (Parisi.PP.v p d))
  have hfun : (fun x => Parisi.PP.factor p d w x *
        Real.exp (a * (Real.sqrt (Parisi.PP.v p d) * x))) =
      fun x => Parisi.PP.intercept w * Real.exp (a * Real.sqrt (Parisi.PP.v p d) * x) +
        (Parisi.PP.scaled (Parisi.PP.v p d) w / Parisi.PP.v p d * Real.sqrt (Parisi.PP.v p d)) *
          (x * Real.exp (a * Real.sqrt (Parisi.PP.v p d) * x)) := by
    funext x
    exact factor_mul_exp p d w a x
  have hint := (h1.const_mul (Parisi.PP.intercept w)).add
    (h3.const_mul (Parisi.PP.scaled (Parisi.PP.v p d) w / Parisi.PP.v p d *
      Real.sqrt (Parisi.PP.v p d)))
  constructor
  · rw [hfun]
    exact hint
  · rw [hfun, integral_add (h1.const_mul _) (h3.const_mul _), integral_const_mul,
      integral_const_mul, h2, h4]
    exact response_eq p d w a

end Parisi.PinProducts.Proofs
