module
public import Parisi.LocalChain.Statements.High

namespace Parisi.LocalChain.Proofs

open MeasureTheory
open scoped ENNReal
open Parisi.Spatial

private theorem lcHighPow_first {d : Dim} {L : Side} (n m : ℕ) (F : Test d L) (hF : First n F) :
    First n (fun σ => |F σ| ^ (2 * m)) := by
  intro σ τ hστ
  show |F σ| ^ (2 * m) = |F τ| ^ (2 * m)
  rw [hF σ τ hστ]

private theorem lcHighPow_integral_nonneg {d : Dim} {L : Side} (μ : Measure (Config d L)) (m : ℕ)
    (F : Test d L) :
    0 ≤ ∫ σ, |F σ| ^ (2 * m) ∂μ :=
  integral_nonneg fun σ => pow_nonneg (abs_nonneg (F σ)) _

public theorem LCHighLpMoment : Parisi.LCHighLpMomentStatement := by
  intro d L p i μ hμ F m hF hm
  have hL : ∀ n (G : Test d L), First n G → Integrable G μ ∧ (∀ q : ℝ≥0∞, MemLp G q μ) ∧
      expect p i ∅ G = ∫ σ, G σ ∂μ := hμ.2
  have hMem : MemLp F ((2 * m : ℕ) : ℝ≥0∞) μ := (hL 2 F hF).2.1 _
  have hexp : expect p i ∅ (fun σ => |F σ| ^ (2 * m)) = ∫ σ, |F σ| ^ (2 * m) ∂μ :=
    (hL 2 _ (lcHighPow_first 2 m F hF)).2.2
  dsimp only
  rw [hexp]
  refine ⟨lcHighPow_integral_nonneg μ m F, ?_⟩
  unfold lcHighLp
  have hp0 : ((2 * m : ℕ) : ℝ≥0∞) ≠ 0 := by
    exact_mod_cast (show 2 * m ≠ 0 by omega)
  have hpt : ((2 * m : ℕ) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  rw [lpNorm_eq_integral_norm_rpow_toReal hp0 hpt hMem.aestronglyMeasurable,
    ENNReal.toReal_natCast]
  simp only [Real.norm_eq_abs, Real.rpow_natCast]
  rfl

end Parisi.LocalChain.Proofs
