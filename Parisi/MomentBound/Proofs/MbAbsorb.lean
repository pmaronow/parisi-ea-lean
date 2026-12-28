module
public import Parisi.MomentBound.Statements.Scalar

namespace Parisi.MomentBound.Proofs

theorem mbAbsorb_eta_eq (d : Parisi.Dim) :
    Parisi.Spatial.eta d = Real.exp (-(Real.log (d.val : ℝ)) / 2) * (Real.log (d.val : ℝ)) ^ 3 := by
  have hpos : (0:ℝ) < (d.val : ℝ) := Nat.cast_pos.mpr d.pos
  unfold Parisi.Spatial.eta
  have h := Real.rpow_def_of_pos hpos (-1/2 : ℝ)
  rw [show (d.val : ℝ).rpow (-1/2 : ℝ) = Real.exp (Real.log (d.val : ℝ) * (-1/2 : ℝ)) from h]
  congr 2
  ring

theorem mbAbsorb_exp_bound (K D : ℝ) (m : ℕ) (hK : 130 ≤ K) (hD : 16 ≤ D)
    (h4 : 4 * (K + 8) ≤ Real.rpow D (1/3:ℝ))
    (hm : (m:ℝ)^4 ≤ Real.rpow D (2/3:ℝ)) :
    K * (m:ℝ)^4 + 3 ≤ D / 4 := by
  have hD0 : (0:ℝ) < D := by linarith
  have hR1 : 1 ≤ Real.rpow D (2/3:ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
  have hRT : Real.rpow D (1/3:ℝ) * Real.rpow D (2/3:ℝ) = D := by
    have h := Real.rpow_add hD0 (1/3:ℝ) (2/3:ℝ)
    have h1 : (1/3:ℝ) + 2/3 = 1 := by norm_num
    rw [h1, Real.rpow_one] at h
    exact h.symm
  have h1 : 4 * (K + 8) * Real.rpow D (2/3:ℝ) ≤ Real.rpow D (1/3:ℝ) * Real.rpow D (2/3:ℝ) :=
    mul_le_mul_of_nonneg_right h4 (by linarith)
  have h2 : K * (m:ℝ)^4 ≤ K * Real.rpow D (2/3:ℝ) :=
    mul_le_mul_of_nonneg_left hm (by linarith)
  nlinarith

theorem mbAbsorb_exp_three : (8:ℝ) ≤ Real.exp 3 := by
  have he : (2:ℝ) ≤ Real.exp 1 := by
    have := Real.add_one_le_exp (1:ℝ)
    linarith
  have h3 : Real.exp 3 = Real.exp 1 * Real.exp 1 * Real.exp 1 := by
    rw [← Real.exp_add, ← Real.exp_add]
    norm_num
  rw [h3]
  calc (8:ℝ) = 2 * 2 * 2 := by norm_num
    _ ≤ Real.exp 1 * Real.exp 1 * Real.exp 1 := by gcongr

public theorem MbAbsorb : Parisi.MbAbsorbStatement := by
  unfold Parisi.MbAbsorbStatement
  intro K d m hK hL hm
  unfold Parisi.mbLarge at hL
  obtain ⟨hD, h4, hexp, _⟩ := hL
  unfold Parisi.mbA
  rw [mbAbsorb_eta_eq d]
  set D := Real.log (d.val : ℝ) with hDdef
  have hbound := mbAbsorb_exp_bound K D m hK hD h4 hm
  have he3 := mbAbsorb_exp_three
  have hD0 : (0:ℝ) ≤ D := by linarith
  have hD3 : 0 ≤ D ^ 3 := pow_nonneg hD0 3
  have hA : 0 ≤ Real.exp (K * (m:ℝ)^4) := (Real.exp_pos _).le
  have hB : 0 ≤ Real.exp (-D/2) * D ^ 3 := mul_nonneg (Real.exp_pos _).le hD3
  have hkey : 8 * (Real.exp (K * (m:ℝ)^4) * (Real.exp (-D/2) * D ^ 3)) ≤ 1 := by
    calc 8 * (Real.exp (K * (m:ℝ)^4) * (Real.exp (-D/2) * D ^ 3))
        ≤ Real.exp 3 * (Real.exp (K * (m:ℝ)^4) * (Real.exp (-D/2) * D ^ 3)) :=
          mul_le_mul_of_nonneg_right he3 (mul_nonneg hA hB)
      _ = Real.exp (3 + K * (m:ℝ)^4 + (-D/2)) * D ^ 3 := by
          rw [Real.exp_add, Real.exp_add]
          ring
      _ ≤ Real.exp (-D/4) * D ^ 3 :=
          mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith)) hD3
      _ = D ^ 3 * Real.exp (-D/4) := mul_comm _ _
      _ ≤ 1 := hexp
  linarith

end Parisi.MomentBound.Proofs
