module

public import Parisi.Maxima.Statements.Increments
public import Parisi.Maxima.Statements.Transport

@[expose] public section
noncomputable section
open MeasureTheory
namespace Parisi
open Local Contracts

theorem maximaIncrements_of_events
    (hdiff : MaximaDifferenceStatement) (hevents : MaximaPushEventsStatement)
    (hpos : MaximaPositiveLipStatement) : MaximaIncrementsStatement := by
  intro hconc I J T _ _ P F h hP hX hInt hinc
  let X := maximaCenter P F
  have hzero : ∀ v w, h v = h w → ∀ x, X x v = X x w := by
    intro v w hvw
    apply (hdiff (I → ℝ) T P F v w (hInt v) (hInt w)).2
    intro x y
    simpa [hvw, sqNorm] using hinc v w x y
  refine ⟨hzero, fun v w e => (hevents _ T P X hX v w).1 (hzero v w e), ?_⟩
  intro v w hne t ht
  let f := fun x => F v x - F w x
  obtain ⟨hp, hs, hl⟩ := hpos I J (h v) (h w) f hne (hinc v w)
  have htail := (hconc I P hP f _ hp hl).2 t ht
  rw [hs] at htail
  have heq : ∀ x, X x v - X x w = f x - ∫ y, f y ∂P.toMeasure :=
    (hdiff (I → ℝ) T P F v w (hInt v) (hInt w)).1
  rw [(hevents _ T P X hX v w).2 t]
  simpa only [heq] using htail

theorem maximaCenteredLaw_of_transport
    (htr : MaximaTransportStatement) (hinc : MaximaIncrementsStatement) :
    MaximaCenteredLawStatement := by
  intro hconc I J T _ _ _ _ P F h hP hF hbound
  obtain ⟨hm, hi, hc, hmax⟩ := htr hconc I T P F hP hF
  obtain ⟨hz, he, ht⟩ := hinc hconc I J T P F h hP hm hi hbound
  exact ⟨hm, hi, hc, hz, he, ht, hmax⟩

theorem maximaComparison_of_centeredLaw
    (hlaw : MaximaCenteredLawStatement) (hwidth : MaximaWidthStatement) :
    MaximaComparisonStatement := by
  intro hchain hconc hG
  obtain ⟨C, hC, hcompare⟩ := hchain
  refine ⟨C, hC, ?_⟩
  intro I J T _ _ _ _ P F h hP hF hbound
  obtain ⟨_, _, hc, _, he, ht, _, hi, hmap⟩ := hlaw hconc I J T P F h hP hF hbound
  refine ⟨hi, hwidth hG J T h, ?_⟩
  exact hmap.trans_le (hcompare J T (P.map (maximaCenter P F)) h hc he ht)

end Parisi
