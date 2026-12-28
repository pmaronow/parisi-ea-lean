module
public import Parisi.ProfileLimit.Statements.Concentration
public import Parisi.ProfileLimit.Statements.Arrays
public import Parisi.Local.Interface
import Mathlib.Order.Filter.AtTopBot.CountablyGenerated

public section
open MeasureTheory Filter Topology
namespace Parisi
open Local Contracts

theorem plimLawTest_of_block (hb : plimBlockTestStatement) : plimLawTestStatement := by
  intro C n F
  let g : C(Overlaps C, ℝ) := ⟨fun R => F (block n R), (hb C n F).1⟩
  exact ProbabilityMeasure.continuous_integral_continuousMap g

theorem plimRestriction_of_tendsto : plimRestrictionStatement := by
  intro C D hD j hj
  exact ⟨fun k => hD.1 (j k), hD.2.1.comp hj, hD.2.2.1.comp hj, hD.2.2.2.comp hj⟩

theorem plimEmpirical_of_extraction (hr : plimRestrictionStatement)
    (ht : TypicalStatement) (hc : plimConcentrationStatement) (hp : plimPairPointStatement) :
    plimEmpiricalStatement := by
  intro p C D hD f
  apply Filter.tendsto_of_subseq_tendsto
  intro j hj
  have hjD := hr C D hD j hj
  obtain ⟨k, Y, hk, hY⟩ := (ht p C (D ∘ j) hjD).1
  have hkD := hr C (D ∘ j) hjD k hk.tendsto_atTop
  have hμ := hc p C ((D ∘ j) ∘ k) hkD Y hY
  have hlim := hY f
  rw [(hp p C Y hμ f).2] at hlim
  exact ⟨k, hlim⟩

theorem plimArray_of_empirical (he : plimEmpiricalStatement) (hl : plimLawTestStatement) :
    plimArrayStatement := by
  intro p C D hD n _ F
  let b := lawTest F (enclosed C (parisiMeasure p))
  have hc := hl C.val n F
  let g : C(Law (Overlaps C.val) × Law (Overlaps C.val), ℝ) :=
    ⟨fun z => |lawTest F z.1 - b| + |lawTest F z.2 - b|,
      ((hc.comp continuous_fst).sub continuous_const).abs.add
        ((hc.comp continuous_snd).sub continuous_const).abs⟩
  have hg : g (enclosed C (parisiMeasure p), enclosed C (parisiMeasure p)) = 0 := by
    change |b - b| + |b - b| = 0
    rw [sub_self, abs_zero, zero_add]
  have h := he p C D hD g
  rw [hg] at h
  exact h

end Parisi
