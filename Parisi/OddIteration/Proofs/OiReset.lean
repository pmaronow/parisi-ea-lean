module
public import Parisi.OddIteration.Statements.Control

namespace Parisi.OddIteration.Proofs

private theorem oi_w_zero (d : Parisi.Dim) : Parisi.Spatial.w d 0 = 1 := by
  simp [Parisi.Spatial.w]

private theorem oi_w_pos (d : Parisi.Dim) {j : ℕ} (hj : j ≠ 0) :
    Parisi.Spatial.w d j = Parisi.Spatial.eta d := by
  simp [Parisi.Spatial.w, hj]

private theorem oi_wRow_zero (d : Parisi.Dim) : Parisi.Spatial.wRow d 0 = 1 := by
  simp [Parisi.Spatial.wRow]

private theorem oi_wRow_pos (d : Parisi.Dim) {j : ℕ} (hj : j ≠ 0) :
    Parisi.Spatial.wRow d j = Real.rpow d.val ((-1:ℝ)/2) := by
  simp [Parisi.Spatial.wRow, hj]

private theorem oi_w_unit (d : Parisi.Dim) (he0 : 0 ≤ Parisi.Spatial.eta d)
    (he1 : Parisi.Spatial.eta d ≤ 1) (j : ℕ) :
    0 ≤ Parisi.Spatial.w d j ∧ Parisi.Spatial.w d j ≤ 1 := by
  unfold Parisi.Spatial.w
  split_ifs <;> constructor <;> linarith

private theorem oi_wRow_unit (d : Parisi.Dim) (hr0 : 0 ≤ Real.rpow d.val ((-1:ℝ)/2))
    (hr1 : Real.rpow d.val ((-1:ℝ)/2) ≤ 1) (j : ℕ) :
    0 ≤ Parisi.Spatial.wRow d j ∧ Parisi.Spatial.wRow d j ≤ 1 := by
  unfold Parisi.Spatial.wRow
  split_ifs <;> constructor <;> linarith

private theorem oi_scalar_chain (d : Parisi.Dim) (hd : Parisi.oiScalars d) :
    0 ≤ 1 / (d.val:ℝ) ∧ 1 / (d.val:ℝ) ≤ Real.rpow d.val ((-1:ℝ)/2) ∧
    Real.rpow d.val ((-1:ℝ)/2) ≤ Parisi.Spatial.eta d ∧
    0 ≤ Parisi.Spatial.eta d ∧ Parisi.Spatial.eta d ≤ 1 := by
  unfold Parisi.oiScalars at hd
  obtain ⟨h1, h2, h3, h4⟩ := hd
  have hx0 : (0:ℝ) ≤ 1 / (d.val:ℝ) := by positivity
  have he1 : Parisi.Spatial.eta d ≤ 1 := by linarith
  have he0 : 0 ≤ Parisi.Spatial.eta d := by linarith
  exact ⟨hx0, h1, h2, he0, he1⟩

private theorem oi_pow_le_base {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) {n : ℕ} (hn : n ≠ 0) :
    x ^ n ≤ x :=
  pow_le_of_le_one hx0 hx1 hn

public theorem OiReset : Parisi.oiResetStatement := by
  unfold Parisi.oiResetStatement
  intro d hd k h j hkh
  obtain ⟨hx0, hxr, hre, he0, he1⟩ := oi_scalar_chain d hd
  have hx1 : 1 / (d.val:ℝ) ≤ 1 := by linarith
  have hr0 : 0 ≤ Real.rpow d.val ((-1:ℝ)/2) := by linarith
  have hr1 : Real.rpow d.val ((-1:ℝ)/2) ≤ 1 := by linarith
  have hpow1 : (1 / (d.val:ℝ)) ^ h ≤ 1 := pow_le_one₀ hx0 hx1
  unfold Parisi.oiDiscount
  rcases Nat.eq_zero_or_pos k with hk | hk
  ·
    subst hk
    rw [oi_w_zero, oi_wRow_zero]
    obtain ⟨a0, a1⟩ := oi_w_unit d he0 he1 j
    obtain ⟨b0, b1⟩ := oi_wRow_unit d hr0 hr1 j
    exact ⟨(mul_le_of_le_one_left a0 hpow1).trans a1,
      (mul_le_of_le_one_left b0 hpow1).trans b1⟩
  · rcases Nat.eq_zero_or_pos j with hj | hj
    ·
      subst hj
      have hh : h ≠ 0 := Nat.pos_iff_ne_zero.mp (hkh hk rfl)
      rw [oi_w_zero, oi_wRow_zero, oi_w_pos d hk.ne', oi_wRow_pos d hk.ne']
      refine ⟨?_, ?_⟩
      · rw [mul_one]
        exact (oi_pow_le_base hx0 hx1 hh).trans (hxr.trans hre)
      · rw [mul_one]
        exact (oi_pow_le_base hx0 hx1 hh).trans hxr
    ·
      rw [oi_w_pos d hk.ne', oi_w_pos d hj.ne', oi_wRow_pos d hk.ne', oi_wRow_pos d hj.ne']
      exact ⟨mul_le_of_le_one_left he0 hpow1, mul_le_of_le_one_left hr0 hpow1⟩

end Parisi.OddIteration.Proofs
