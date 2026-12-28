module
public import Parisi.DiracTests.Statements.Entry

public section
open MeasureTheory
namespace Parisi

theorem diracMarginal_of_relabel (h : DiracRelabelStatement) : DiracMarginalStatement := by
  intro ν Λ hΛ i j hij
  obtain ⟨hijm, he⟩ := h Λ hΛ.1.2 i j hij
  have hb : Continuous embed :=
    continuous_subtype_val.subtype_mk (fun q : UnitQ => (embed q).property)
  exact ⟨hijm, hb.measurable, he.trans (congrArg ProbabilityMeasure.toMeasure hΛ.2.2.2)⟩

theorem diracEntry_of_marginal_atom (hm : DiracMarginalStatement) (ha : DiracAtomStatement) :
    DiracEntryStatement := by
  intro q Λ hΛ i j hij
  let f : C(Signed, ℝ) := ⟨fun x => (x.val - q.val) ^ 2,
    (continuous_subtype_val.sub continuous_const).pow 2⟩
  obtain ⟨hijm, hb, hmarg⟩ := hm _ Λ hΛ i j hij
  obtain ⟨hi, he⟩ := ha q Λ i j hijm hb hmarg f
  have hz : f (embed q) = 0 := by
    change (q.val - q.val) ^ 2 = 0
    rw [sub_self, pow_two, zero_mul]
  exact ⟨hi, he.trans hz⟩

theorem diracTuple_of_entry_repeat (he : DiracEntryStatement) (hr : DiracRepeatStatement) :
    DiracTupleStatement := by
  intro q Λ hΛ i j hij k l
  obtain ⟨hi, hz⟩ := he q Λ hΛ i j hij
  obtain ⟨hd, hu, heq⟩ := hr Λ k l (diracCoord q i j) hi
  exact ⟨hd, hu, heq.trans hz⟩

end Parisi
