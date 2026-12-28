module
public import Parisi.PinnedPairing.Statements.Summation

namespace Parisi.PinnedPairing.Proofs

open Parisi Parisi.Spatial

private lemma ppDelta_bounds (m : ℕ) (hm : 4 ≤ m) :
    0 ≤ ppDelta m ∧ ppDelta m ≤ 1 := by
  have hm' : (4:ℝ) ≤ (m:ℝ) := by exact_mod_cast hm
  have hpos : (0:ℝ) < (m:ℝ)^2 := by positivity
  unfold ppDelta
  constructor
  · positivity
  · rw [div_le_one hpos]
    nlinarith

private lemma ppFloor_pos (d : Dim) (m : ℕ) : 0 < ppFloor d m := by
  unfold ppFloor
  exact Real.rpow_pos_of_pos (Nat.cast_pos.mpr d.pos) _

private lemma rpow_rpow_mul' (x y z : ℝ) (hx : 0 ≤ x) :
    Real.rpow (Real.rpow x y) z = Real.rpow x (y * z) :=
  (Real.rpow_mul hx y z).symm

private lemma rpow_add' (x y z : ℝ) (hx : 0 < x) :
    Real.rpow x (y + z) = Real.rpow x y * Real.rpow x z :=
  Real.rpow_add hx y z

private lemma rpow_one' (x : ℝ) : Real.rpow x 1 = x :=
  Real.rpow_one x

private lemma ppFloor_rpow_neg_delta (d : Dim) (m : ℕ) (hm : 4 ≤ m) :
    Real.rpow (ppFloor d m) (-ppDelta m) = budget d 1 m := by
  have hm' : (4:ℝ) ≤ (m:ℝ) := by exact_mod_cast hm
  have hm0 : (m:ℝ) ≠ 0 := by positivity
  unfold ppFloor ppDelta budget
  rw [rpow_rpow_mul' _ _ _ (Nat.cast_nonneg _)]
  congr 1
  field_simp

public theorem ppFloorPower : Parisi.ppFloorPowerStatement := by
  intro d m X hm hX
  obtain ⟨h0, h1⟩ := ppDelta_bounds m hm
  refine ⟨h0, h1, ?_⟩
  have hF : 0 < ppFloor d m := ppFloor_pos d m
  have hXpos : 0 < X := lt_of_lt_of_le hF hX
  have hmono : Real.rpow X (-ppDelta m) ≤ Real.rpow (ppFloor d m) (-ppDelta m) :=
    Real.rpow_le_rpow_of_nonpos hF hX (by linarith)
  rw [ppFloor_rpow_neg_delta d m hm] at hmono
  have hsplit : Real.rpow X (1 - ppDelta m) = X * Real.rpow X (-ppDelta m) := by
    rw [sub_eq_add_neg, rpow_add' _ _ _ hXpos, rpow_one']
  rw [hsplit]
  linarith [mul_le_mul_of_nonneg_left hmono hXpos.le]

end Parisi.PinnedPairing.Proofs
