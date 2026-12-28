module
public import Parisi.CavityEvaluation.Statements.Fiber

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
namespace Parisi
open Parisi.Cascade Parisi.Contracts

theorem ceUnitBounds_of_ratio (hr : ceRatioStatement) (he : ceExpBoundsStatement) :
    ceUnitBoundsStatement := by
  intro h y
  obtain ⟨hl, hu⟩ := hr h y
  have hp := (Real.exp_pos _).trans_le hl
  have hi : (ceU h y)⁻¹ ≤ Real.exp |y| := by
    have hb := inv_anti₀ (Real.exp_pos _) hl
    rwa [Real.exp_neg, inv_inv] at hb
  exact ⟨hp, (pow_le_pow_left₀ hp.le hu 2).trans (he y).2,
    (pow_le_pow_left₀ (inv_pos.mpr hp).le hi 2).trans (he y).2⟩

theorem ceMeanSquares_of_tangent (hu : ceUnitBoundsStatement) (ht : ceTangentStatement)
    (hl : ceIntegrateLineStatement) : ceMeanSquaresStatement := by
  intro ν h hg hf ha
  have hline := hl ν (ceU h) ceEnvelope (hf.integrable (by norm_num)) hg
  constructor
  · apply hline _ (2 * ceMean h ν)
    intro y
    exact (ht _ _ ha (hu h y).1).1.trans (hu h y).2.1
  · apply hline _ (-2 * (ceMean h ν)⁻¹ ^ 3)
    intro y
    exact (ht _ _ ha (hu h y).1).2.trans (hu h y).2.2

theorem ceFiber_of_meanSquares (he : ceExpBoundsStatement) (hu : ceUnitBoundsStatement)
    (hs : ceSignedStatement) (hr : ceRawFormulaStatement) (hn : ceNormalizedStatement)
    (hm : ceMeanSquaresStatement) (hb : ceLogBoundsStatement) : ceFiberStatement := by
  intro ν hg h
  obtain ⟨hp, hneg⟩ := hs ν hg (fun y => (he y).1)
  obtain ⟨hi, htwo, eq⟩ := hr ν h hp hneg
  obtain ⟨hf, ha, hscale⟩ := hn ν h hg htwo fun y => (hu h y).2.1
  obtain ⟨ha₂, ha'⟩ := hm ν h hg hf ha
  exact ⟨⟨hi, hp, hneg, lt_of_lt_of_le (by norm_num) htwo⟩, hf,
    hb _ _ _ _ ha hscale htwo ha₂ ha', eq⟩

theorem ceSampleBounds_of_empirical (he : ceEmpiricalStatement) (hf : ceFiberStatement) :
    ceSampleBoundsStatement := by
  intro n hn h x
  obtain ⟨ν, hν⟩ := he n hn x
  have hc := (hf ν (hν ceEnvelope).1 h).2.2.1
  unfold ceMean ceBudget coshMean at hc
  rw [(hν (ceU h)).2, (hν ceEnvelope).2, (hν (fun y => 2 * Real.cosh (h + y))).2] at hc
  exact hc

end Parisi
