module
public import Parisi.Stability.Statements.Transfer
import Mathlib.Order.Filter.AtTopBot.CountablyGenerated

public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set Topology
namespace Parisi
open Local Contracts

theorem stabilityRegularComp_of_tendsto : stabilityRegularCompStatement := by
  intro C D k r hk
  exact ⟨fun n => r.1 (k n), r.2.1.comp hk, r.2.2.1.comp hk, r.2.2.2.comp hk⟩

theorem stabilityMixtureComp_of_tendsto : stabilityMixtureCompStatement := by
  intro p C D Y k mix hk f
  exact (mix f).comp hk

theorem stabilityExtract_of_parts
    (reg : stabilityRegularCompStatement) (mix : stabilityMixtureCompStatement) :
    stabilityExtractStatement := by
  intro typical p C D E d e
  obtain ⟨k, Y, hk, hY⟩ := (typical p C D d).1
  obtain ⟨l, Z, hl, hZ⟩ :=
    (typical p C (E ∘ k) (reg C E k e hk.tendsto_atTop)).1
  have hkl := hk.tendsto_atTop.comp hl.tendsto_atTop
  exact ⟨k ∘ l, Y, Z, hkl, reg C D _ d hkl, reg C E _ e hkl,
    mix p C (D ∘ k) Y l hY hl.tendsto_atTop, hZ⟩

theorem stabilityClusterField_of_identify (identify : stabilityIdentifyStatement) :
    stabilityClusterFieldStatement := by
  intro recu weak p D E Y Z d e center close
  have eq := identify recu weak p D E Y Z d e center close
  have ht := e.2.2.1.sub d.2.2.1
  rw [eq, sub_self] at ht
  exact ht

theorem stabilityAllFields_of_parts
    (reg : stabilityRegularCompStatement) (extract : stabilityExtractStatement)
    (cluster : stabilityClusterStatement) (field : stabilityClusterFieldStatement) :
    stabilityAllFieldsStatement := by
  intro sens profile recu typical lower classification weak p C D E d e center close
  apply Filter.tendsto_of_subseq_tendsto
  intro j hj
  obtain ⟨k, Y, Z, hk, d', e', hY, hZ⟩ :=
    extract typical p C (D ∘ j) (E ∘ j) (reg C D j d hj) (reg C E j e hj)
  have pick := cluster sens profile lower classification weak p C
  exact ⟨k, field recu weak p ((D ∘ j) ∘ k) ((E ∘ j) ∘ k) Y Z
    (pick _ Y d' hY) (pick _ Z e' hZ)
    (fun h => (center h).comp (hj.comp hk)) (close.comp (hj.comp hk))⟩

theorem stabilityIncrement_of_comparisons : stabilityIncrementStatement := by
  intro p D E field corr
  have ht := field.sub corr
  rw [sub_zero] at ht
  exact ht.congr fun _ => sub_sub_sub_comm _ _ _ _

end Parisi
