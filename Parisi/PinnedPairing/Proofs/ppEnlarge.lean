module
public import Parisi.PinnedPairing.Statements.Costs

namespace Parisi.PinnedPairing.Proofs

private theorem ppLarge_ge (A : ℕ) (C : ℝ) : A ≤ Parisi.ppLarge A C := by
  unfold Parisi.ppLarge
  omega

private theorem regime_of_large (d : Parisi.Dim) (A m b n : ℕ) (C : ℝ)
    (h : Parisi.Spatial.regime d A m b n) :
    Parisi.Spatial.regime d (Parisi.ppLarge A C) m b n := by
  obtain ⟨hA, hm, hn, hlog, hnA, hbA⟩ := h
  have hAL : A ≤ Parisi.ppLarge A C := ppLarge_ge A C
  have hAR : (A:ℝ) ≤ ((Parisi.ppLarge A C : ℕ) : ℝ) := by exact_mod_cast hAL
  have hd : (1:ℝ) ≤ ((d.val : ℕ) : ℝ) := Nat.one_le_cast.mpr d.pos
  have hlogd : 0 ≤ Real.log ((d.val : ℕ) : ℝ) := Real.log_nonneg hd
  refine ⟨by omega, hm, hn, ?_, ?_, ?_⟩
  · calc (m:ℝ)^20 ≤ (A:ℝ) * Real.log ((d.val : ℕ) : ℝ) := hlog
      _ ≤ ((Parisi.ppLarge A C : ℕ) : ℝ) * Real.log ((d.val : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_right hAR hlogd
  · exact le_trans hnA (Nat.mul_le_mul hAL (le_refl _))
  · exact le_trans hbA (Nat.mul_le_mul hAL (le_refl _))

public theorem ppEnlarge : Parisi.ppEnlargeStatement := by
  unfold Parisi.ppEnlargeStatement
  intro d A m b n v R C h
  obtain ⟨hreg, hv, hvA, hR⟩ := h
  obtain ⟨hA, hm, hn, hlog, hnA, hbA⟩ := hreg

  have h4 : 2 ≤ m^4 := le_trans (by norm_num) (Nat.pow_le_pow_left hm 4)
  have hAm : m^4 ≤ A * m^4 := by
    have := Nat.mul_le_mul hA (le_refl (m^4))
    rwa [Nat.one_mul] at this
  have h2 : 2 ≤ A * m^4 := le_trans h4 hAm
  refine ⟨?_, ?_, regime_of_large d A m b n C ⟨hA, hm, hn, hlog, hnA, hbA⟩⟩
  · exact ⟨⟨hA, hm, by norm_num, hlog, h2, hbA⟩, hv, hvA, hR⟩
  · exact le_trans hA (ppLarge_ge A C)

end Parisi.PinnedPairing.Proofs
