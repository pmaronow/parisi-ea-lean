module
public import Parisi.OddExpansion.Statements.High

namespace Parisi.OddExpansion.Proofs

private theorem oe_pow_two_eta_le (d : Dim) (h : Parisi.oeEta d) (j : ℕ) :
    (2 * Parisi.Spatial.eta d) ^ j ≤ 2 * Parisi.Spatial.w d j := by
  obtain ⟨h0, h1⟩ := h
  have hnn : 0 ≤ 2 * Parisi.Spatial.eta d := by linarith
  have hle : 2 * Parisi.Spatial.eta d ≤ 1 := by linarith
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · norm_num [Parisi.Spatial.w]
  · have hj0 : j ≠ 0 := by omega
    have hw : Parisi.Spatial.w d j = Parisi.Spatial.eta d := by
      simp [Parisi.Spatial.w, hj0]
    have hp : (2 * Parisi.Spatial.eta d) ^ j ≤ (2 * Parisi.Spatial.eta d) ^ 1 :=
      pow_le_pow_of_le_one hnn hle (by omega : 1 ≤ j)
    rw [pow_one] at hp
    rw [hw]
    linarith

private theorem oe_w_nonneg (d : Dim) (h : Parisi.oeEta d) (j : ℕ) :
    0 ≤ Parisi.Spatial.w d j := by
  obtain ⟨h0, _⟩ := h
  unfold Parisi.Spatial.w
  split_ifs
  · norm_num
  · exact h0

public theorem oeHighSize : Parisi.oeHighSizeStatement := by
  intro d L p i F j R s Z hη hlen hrad hZ
  have hw0 : 0 ≤ Parisi.Spatial.w d j := oe_w_nonneg d hη j
  have h2w : 0 ≤ 2 * Parisi.Spatial.w d j := by linarith
  have hpow := oe_pow_two_eta_le d hη j
  have hηnn : 0 ≤ 2 * Parisi.Spatial.eta d := by linarith [hη.1]
  have hpowNN : 0 ≤ (2 * Parisi.Spatial.eta d) ^ j := pow_nonneg hηnn j
  have hZnn : 0 ≤ Parisi.Spatial.rms p i Z := Real.sqrt_nonneg _
  have hFnn : 0 ≤ Parisi.Spatial.rms p i F := Real.sqrt_nonneg _
  have hgs : 0 ≤ Real.sqrt (Parisi.Spatial.g p d L i) := Real.sqrt_nonneg _
  have hR : ((Parisi.Spatial.radius s : ℕ) : ℝ) ≤ 3 * (R : ℝ) := by
    exact_mod_cast hrad
  have hX : (2 * Parisi.Spatial.eta d) ^ j * Parisi.Spatial.rms p i Z ≤
      6 * (R : ℝ) * Parisi.Spatial.w d j * Real.sqrt (Parisi.Spatial.g p d L i) := by
    calc (2 * Parisi.Spatial.eta d) ^ j * Parisi.Spatial.rms p i Z
        ≤ 2 * Parisi.Spatial.w d j * Parisi.Spatial.rms p i Z :=
          mul_le_mul_of_nonneg_right hpow hZnn
      _ ≤ 2 * Parisi.Spatial.w d j *
            (Real.sqrt (Parisi.Spatial.lengthSq s) * Real.sqrt (Parisi.Spatial.g p d L i)) :=
          mul_le_mul_of_nonneg_left hZ h2w
      _ ≤ 2 * Parisi.Spatial.w d j *
            ((Parisi.Spatial.radius s : ℝ) * Real.sqrt (Parisi.Spatial.g p d L i)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hlen hgs) h2w
      _ ≤ 2 * Parisi.Spatial.w d j * (3 * (R : ℝ) * Real.sqrt (Parisi.Spatial.g p d L i)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hR hgs) h2w
      _ = 6 * (R : ℝ) * Parisi.Spatial.w d j * Real.sqrt (Parisi.Spatial.g p d L i) := by
          ring
  calc Parisi.Spatial.rms p i F * ((2 * Parisi.Spatial.eta d) ^ j * Parisi.Spatial.rms p i Z)
      ≤ Parisi.Spatial.rms p i F *
          (6 * (R : ℝ) * Parisi.Spatial.w d j * Real.sqrt (Parisi.Spatial.g p d L i)) :=
        mul_le_mul_of_nonneg_left hX hFnn
    _ = 6 * (R : ℝ) * Parisi.Spatial.w d j * Real.sqrt (Parisi.Spatial.g p d L i) *
          Parisi.Spatial.rms p i F := by
        ring

end Parisi.OddExpansion.Proofs
