module
public import Parisi.ColumnSwap.Statements.Columns

namespace Parisi.ColumnSwap.Proofs

private lemma wRow_of_pos (d : ℕ+) (j : ℕ) (hj : 0 < j) :
    Parisi.Spatial.wRow d j = 1 / Real.sqrt (d.val : ℝ) := by
  unfold Parisi.Spatial.wRow
  simp only [show j ≠ 0 by omega, ↓reduceIte]
  show (d.val : ℝ) ^ ((-1:ℝ)/2) = 1 / Real.sqrt (d.val : ℝ)
  rw [show ((-1:ℝ)/2) = -(1/2) by norm_num, Real.rpow_neg (Nat.cast_nonneg _),
    ← Real.sqrt_eq_rpow, one_div]

private lemma w_of_pos (d : ℕ+) (j : ℕ) (hj : 0 < j) :
    Parisi.Spatial.w d j = Parisi.Spatial.eta d := by
  unfold Parisi.Spatial.w
  simp only [show j ≠ 0 by omega, ↓reduceIte]

private lemma chainRow_of_pos (d : ℕ+) (j : ℕ) (hj : 0 < j) :
    Parisi.ColumnSwap.chainRow d j
      = Real.sqrt (2 / (d.val : ℝ)) * (2 * Parisi.Spatial.eta d) ^ (j - 1) := by
  unfold Parisi.ColumnSwap.chainRow
  simp only [show j ≠ 0 by omega, ↓reduceIte]

private lemma sqrt_two_le : Real.sqrt 2 ≤ 3 / 2 := by
  nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]

public theorem csColumnRates : Parisi.csColumnRatesStatement := by
  unfold Parisi.csColumnRatesStatement
  intro d k j hs hj h1 h2
  unfold Parisi.ColumnSwap.scalesOK at hs
  obtain ⟨hη0, hη1, _⟩ := hs
  have hD : (0:ℝ) < (d.val : ℝ) := by exact_mod_cast d.pos
  have ht : 0 < Real.sqrt (d.val : ℝ) := Real.sqrt_pos.mpr hD
  have hu : 0 ≤ 1 / Real.sqrt (d.val : ℝ) := by positivity
  have e1 := wRow_of_pos d j hj
  have e2 := w_of_pos d j hj
  have e3 := chainRow_of_pos d j hj
  have hdiv : Real.sqrt (2 / (d.val : ℝ)) = Real.sqrt 2 * (1 / Real.sqrt (d.val : ℝ)) := by
    rw [Real.sqrt_div (by norm_num)]
    ring
  have hpowJ : (2 * Parisi.Spatial.eta d) ^ j ≤ 2 * Parisi.Spatial.eta d :=
    pow_le_of_le_one hη0 hη1 (by omega)
  have hpowJ1 : (2 * Parisi.Spatial.eta d) ^ (j - 1) ≤ 1 := pow_le_one₀ hη0 hη1
  have hpowJ1nn : 0 ≤ (2 * Parisi.Spatial.eta d) ^ (j - 1) := pow_nonneg hη0 _
  have hA : Real.sqrt 2 * (2 * Parisi.Spatial.eta d) ^ (j - 1) ≤ 3 / 2 := by
    calc Real.sqrt 2 * (2 * Parisi.Spatial.eta d) ^ (j - 1)
        ≤ Real.sqrt 2 * 1 := mul_le_mul_of_nonneg_left hpowJ1 (Real.sqrt_nonneg _)
      _ ≤ 3 / 2 := by linarith [sqrt_two_le]
  have hB : Real.sqrt 2 * (2 * Parisi.Spatial.eta d) ^ (j - 1) * (1 / Real.sqrt (d.val : ℝ))
      ≤ 3 / 2 * (1 / Real.sqrt (d.val : ℝ)) :=
    mul_le_mul_of_nonneg_right hA hu
  rw [e1] at h1 h2
  rw [e2, e3, hdiv, e1]
  constructor
  · linarith
  · linarith

end Parisi.ColumnSwap.Proofs
