module
public import Parisi.OddIteration.Statements.Envelope

namespace Parisi.OddIteration.Proofs

open Parisi Parisi.Spatial

private theorem oiVSite_cast_bound (d : Dim) (m v u : ℕ)
    (h1 : 60 * Real.log d.val ≤ Real.rpow d.val (1/8:ℝ))
    (h2 : (m:ℝ)^3 ≤ Real.log d.val)
    (hv : (v:ℝ) ≤ Real.rpow d.val (1/8:ℝ))
    (hu : u ≤ v + 60 * m^3) :
    (u:ℝ) ≤ 2 * Real.rpow d.val (1/8:ℝ) := by
  have hu' : (u:ℝ) ≤ (v:ℝ) + 60 * (m:ℝ)^3 := by exact_mod_cast hu
  linarith

private theorem oiVSite_main (d : Dim) (m v u : ℕ)
    (h1 : 60 * Real.log d.val ≤ Real.rpow d.val (1/8:ℝ))
    (h2 : (m:ℝ)^3 ≤ Real.log d.val)
    (h3 : 2 * (8:ℝ)^(4*m) ≤ Real.rpow d.val (1/8:ℝ))
    (hv : (v:ℝ) ≤ Real.rpow d.val (1/8:ℝ))
    (hu : u ≤ Parisi.Spatial.enlarge 60 m v) :
    Parisi.Spatial.smallSite d u (4*m) := by
  unfold Parisi.Spatial.smallSite
  unfold Parisi.Spatial.enlarge at hu
  have hbound := oiVSite_cast_bound d m v u h1 h2 hv hu
  have hy0 : (0:ℝ) ≤ Real.rpow d.val (1/8:ℝ) :=
    Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hpow : (0:ℝ) ≤ (8:ℝ)^(4*m) := by positivity
  have hd : (0:ℝ) < (d.val:ℝ) := Nat.cast_pos.mpr d.pos
  have hquarter : Real.rpow d.val (1/8:ℝ) * Real.rpow d.val (1/8:ℝ)
      = Real.rpow d.val (1/4:ℝ) := by
    have e : (d.val:ℝ) ^ ((1:ℝ)/8 + 1/8) = (d.val:ℝ) ^ ((1:ℝ)/8) * (d.val:ℝ) ^ ((1:ℝ)/8) :=
      Real.rpow_add hd _ _
    have e4 : (1:ℝ)/8 + 1/8 = 1/4 := by norm_num
    rw [e4] at e
    exact e.symm
  rw [← hquarter]
  calc (u:ℝ) * (8:ℝ)^(4*m)
      ≤ (2 * Real.rpow d.val (1/8:ℝ)) * (8:ℝ)^(4*m) :=
        mul_le_mul_of_nonneg_right hbound hpow
    _ = Real.rpow d.val (1/8:ℝ) * (2 * (8:ℝ)^(4*m)) := by ring
    _ ≤ Real.rpow d.val (1/8:ℝ) * Real.rpow d.val (1/8:ℝ) :=
        mul_le_mul_of_nonneg_left h3 hy0

public theorem OiVSite : Parisi.oiVSiteStatement := by
  unfold Parisi.oiVSiteStatement
  intro d m v u h1 h2 h3 hv hu
  exact oiVSite_main d m v u h1 h2 h3 hv hu

end Parisi.OddIteration.Proofs
