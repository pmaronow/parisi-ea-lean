module
public import Parisi.Heat.Statements.Scalar
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Analysis.SpecialFunctions.Exp

public section
open MeasureTheory
namespace Parisi.Heat

theorem ampControl_of_bound (hB : ScalarBoundStatement) : AmpControlStatement := by
  intro g hg R hR
  obtain ⟨C, hC, h⟩ := hg.2
  obtain ⟨B, hi, hb⟩ := hB C R hC hR
  refine ⟨B, hi, fun t ht z => ?_⟩
  have he := (Real.exp_pos (C * (1 + |t * z|))).le
  have hu := hb t ht z
  have h₁ := (one_mul _).symm.le.trans
    ((mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (abs_nonneg z)) he).trans hu)
  obtain ⟨a, b, c⟩ := h (t * z)
  refine ⟨a.trans h₁, b.trans h₁, c.trans h₁, ?_⟩
  rw [abs_mul]
  exact (mul_le_mul_of_nonneg_left b (abs_nonneg z)).trans
    ((mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) he).trans hu)

theorem jetIntegrable_of_control (hc : AmpControlStatement) (hr : AmpRegularStatement) :
    JetIntegrableStatement := by
  intro g hg t
  have h := (hr g hg.1 (hc g hg)).2 t
  exact ⟨h.1, h.2.2⟩

theorem signedHeat_of_parts (hc : AmpControlStatement) (hr : AmpRegularStatement)
    (hd : AmpDifferentiateStatement) (hp : ScaledPartsStatement) : SignedHeatStatement := by
  intro g hg
  have h := hc g hg
  obtain ⟨hcont, hi⟩ := hr g hg.1 h
  refine ⟨hcont, fun t => ?_⟩
  obtain ⟨hv, h₁, h₂⟩ := hi t
  have hdiff := hd g hg.1 (fun R hR => by
    obtain ⟨B, hb, hmaj⟩ := h R hR
    exact ⟨B, hb, fun a ha z => (hmaj a ha z).2.2.2⟩) t hv
  rw [← hp g t hg.1 h₁ hdiff.1 h₂]
  exact hdiff.2

theorem scalar_of_cutoff (hb : BoundedHeatStatement) (hz : RootZeroStatement)
    (hp : RootPositiveStatement) (hs : SignedHeatStatement) (hi : JetIntegrableStatement)
    (hc : CutoffStatement) (hg : CutoffGrowthStatement) (ha : RecombineStatement) :
    ScalarStatement := by
  intro g h u hu
  obtain ⟨b, hbc, _, K, hK, hbound⟩ := hc g h.1
  obtain ⟨h₀, h₁⟩ := hg g b h hbc ⟨K, hK, hbound⟩
  refine ha g b h.1 hbc (hi b h₀) (hi (g - b) h₁) u
    (hb b hbc ⟨K, fun x => (hbound x).2⟩ u hu) ?_
  obtain ⟨hcont, hd⟩ := hs (g - b) h₁
  rcases hu.eq_or_lt with rfl | hpos
  · exact hz _ hd hcont.continuousAt
  · exact hp _ hd hcont u hpos

end Parisi.Heat
