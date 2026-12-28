module
public import Parisi.TorusSpectrum.Statements.Bounds
import Mathlib.Data.Matrix.Mul

public section
noncomputable section
namespace Parisi
open Spatial

theorem TSComposition_of_mulVec : TSCompositionStatement := by
  intro d L M B v
  exact (Matrix.mulVec_mulVec v (Matrix.of M) (Matrix.of B)).symm

theorem TSMatrixExt_of_mulVec : TSMatrixExtStatement := by
  intro d L M B h
  exact (Matrix.ext_iff_mulVec (A := Matrix.of M) (B := Matrix.of B)).mpr h

theorem TSModeBound_of_parseval (parseval : TSParsevalStatement) (freq : TSModeEnergyStatement)
    (sites : TSMeanEnergyStatement) : TSModeBoundStatement := by
  intro d L M a ha h
  refine ⟨ha, fun v => sites d L v (act M v) a ?_⟩
  rw [← parseval d L, ← parseval d L]
  exact freq d L v (act M v) a (h v)

theorem TSMaskProjection_of_symbol (inj : TSInjectiveStatement) (walk : TSWalkStatement)
    (bound : TSModeBoundStatement) (comp : TSCompositionStatement) (extM : TSMatrixExtStatement) :
    TSMaskProjectionStatement := by
  intro d L M A hs hm
  refine ⟨hs.1, extM d L _ _ ?_, bound d L M 1 zero_le_one ?_, hs.2.1, hs.2.2, extM d L _ _ ?_⟩
  · intro v
    rw [comp]
    apply inj d L
    funext k
    rw [hm, hm]
    by_cases hk : k ∈ A <;> simp only [hk, ↓reduceIte]
  · intro v k
    rw [hm, one_mul]
    split
    · exact le_rfl
    · rw [norm_zero]
      exact norm_nonneg _
  · intro v
    rw [comp, comp]
    apply inj d L
    funext k
    rw [hm, walk, walk, hm]
    by_cases hk : k ∈ A <;> simp [hk]

theorem TSWalkBound_of_symbol (walk : TSWalkStatement) (bounds : TSLamStatement)
    (transfer : TSModeBoundStatement) : TSWalkBoundStatement := by
  intro d L
  apply transfer d L _ _ zero_le_one
  intro v k
  rw [walk, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right ((bounds d L).2 k) (norm_nonneg _)

theorem TSLowBound_of_symbol (walk : TSWalkStatement) (lo : TSLowSymbolStatement)
    (transfer : TSModeBoundStatement) (comp : TSCompositionStatement) : TSLowBoundStatement := by
  intro d L h
  apply transfer d L _ _ h
  intro v k
  rw [comp, walk, lo d L v k]
  by_cases hk : k ∈ highModes d L
  · rw [ite_eq_right (by simpa only [Finset.mem_compl, not_not] using hk), mul_zero, norm_zero]
    exact mul_nonneg h (norm_nonneg _)
  · have hle : |lam k| ≤ eta d := le_of_not_gt fun hgt =>
      hk (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩)
    rw [ite_eq_left (Finset.mem_compl.mpr hk), norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right hle (norm_nonneg _)

theorem TSFixed_of_masks (fourier : TSFourierStatement) (symbols : TSSymbolsStatement)
    (rank : TSRankStatement) (proj : TSMaskProjectionStatement)
    (kb : TSWalkBoundStatement) (lb : TSLowBoundStatement) (rows : TSProjectionRowsStatement) :
    TSFixedStatement := by
  intro d L lower upper
  obtain ⟨_, _, _, parseval, _, _, _, walk, diffFt⟩ := fourier
  obtain ⟨_, hi, lo, cen, zeroHigh, diagH, rowsD, spatial⟩ := symbols
  obtain ⟨spH, spL, spD⟩ := spatial d L
  have h0 := zeroHigh d L upper
  have hp := proj d L _ _ spH (hi d L)
  have hη : 0 ≤ eta d := le_trans (by positivity) lower
  exact ⟨⟨lower, upper⟩, parseval d L,
    fun v k s => ⟨walk d L v k, diffFt d L v k s, hi d L v k⟩,
    hp, proj d L _ _ spL (lo d L), proj d L _ _ spD (cen d L h0),
    fun x => ⟨diagH d L x, rowsD d L h0 x⟩, h0, kb d L, lb d L hη,
    rows d L _ _ hp (diagH d L), rank d L⟩

theorem TSFixed_of_energy (fourier : TSFourierStatement) (symbols : TSSymbolsStatement)
    (rank : TSRankStatement) (freq : TSModeEnergyStatement) (sites : TSMeanEnergyStatement)
    (rows : TSProjectionRowsStatement) : TSFixedStatement := by
  have transfer := TSModeBound_of_parseval fourier.2.2.2.1 freq sites
  have bounds := fourier.2.2.2.2.2.2.1
  have walk := fourier.2.2.2.2.2.2.2.1
  exact TSFixed_of_masks fourier symbols rank
    (TSMaskProjection_of_symbol symbols.1 walk transfer
      TSComposition_of_mulVec TSMatrixExt_of_mulVec)
    (TSWalkBound_of_symbol walk bounds transfer)
    (TSLowBound_of_symbol walk symbols.2.2.1 transfer TSComposition_of_mulVec) rows

end Parisi
