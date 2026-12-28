module
public import Parisi.NearFull.Statements.Increment

@[expose] public section
namespace Parisi
open Local

theorem nfFacts_of_profile : nfFactsStatement := by
  intro prof p V _ _ _ K C hK hC
  obtain ⟨h, ht, _⟩ := prof p V K C hK hC
  refine ⟨fun i => (h i).2.2.2.2.2.2.2.1, fun i => (h i).2.2.2.2.2.2.2.2, ?_, ht⟩
  intro i hi
  have heq : siteI p K i = (fun x => Real.log (2 * Real.cosh x)) := by
    funext x
    have hx := (h i).2.2.2.2.2.2.1 x
    rw [hi, mul_zero, zero_div, add_zero] at hx
    exact le_antisymm hx.2 hx.1
  exact congrArg (atField p) heq

theorem nfAddition_of_free (free : nfFreeStatement) (del : nfDeleteStatement) :
    nfAdditionStatement := by
  intro spin p U W V _ _ _ _ _ _ e A B hb ha hc i
  obtain ⟨d, hd⟩ := del U W V e A B hb i
  rw [← hc.2.1, ← ha.2.1, free spin p U W V e A B hb,
    free spin p _ W _ d _ _ hd, add_sub_add_right_eq_sub]

theorem nfField_of_addition (add : nfAdditionStatement) (sub : nfSubsetStatement)
    (rows : nfRowsStatement) (av : nfMeanStatement) (field : nfAverageFieldStatement) :
    nfFieldStatement := by
  intro spin p V _ _ _ K α s hs ha hb
  let : Nonempty (↥s) := hs.to_subtype
  obtain ⟨e, he, h⟩ := sub V K α s
  rw [(field p V _ hb.1).2, (field p s _ ha.1).2]
  apply av V s hs
  · intro i
    simpa only [he i] using add spin p _ _ _ e _ _ h ha hb i
  · exact fun i hi => hb.2.2.1 i ((rows V K α s).2 i hi).1

theorem nfTrace_of_pair (pair : nfPairStatement) (sub : nfSubsetStatement)
    (tr : nfTraceRowStatement) (av : nfMeanStatement) : nfTraceStatement := by
  intro spin p V _ _ _ K α s hs ha hb
  obtain ⟨e, he, h⟩ := sub V K α s
  have hp := pair spin p _ _ _ e _ _ h
  have ht := tr p V K α s (fun i j => by simpa only [he i, he j] using hp i j)
  rw [hb.2.2.2, ha.2.2.2]
  simpa only [mul_zero, add_zero] using
    av V s hs (nfTraceRow p (retained K α s)) (nfTraceRow p (restored K α s)) 0 ht.1 ht.2

theorem nfCorrection_of_trace (trace : nfTraceStatement) (stats : nfStatsStatement) :
    nfCorrectionStatement := by
  intro spin p V _ _ _ K α s hs ha hb
  unfold correction
  rw [(stats V K α s hs).1, trace spin p V K α s hs ha hb, ← mul_sub, mul_left_comm]

theorem nfIncrement_of_field (control : nfControlStatement) (field : nfFieldStatement)
    (corr : nfCorrectionStatement) : nfIncrementStatement := by
  intro prof spin p V _ _ _ K C α s hv hc hα hs
  let : Nonempty (↥s) := hs.to_subtype
  obtain ⟨hA, hB, ra, rb⟩ := control V K C α s hv hc hα
  have ha := nfFacts_of_profile prof p s _ (nfRadius C) hA ra
  have hb := nfFacts_of_profile prof p V _ (nfRadius C) hB rb
  unfold increment
  rw [field spin p V K α s hs ha hb, corr spin p V K α s hs ha hb, mul_sub, add_sub_right_comm]

end Parisi
