module
public import Parisi.MomentBound.Statements.Law

@[expose] public section
namespace Parisi
open Spatial MeasureTheory

theorem mbLaw_of_children (inner : MbInnerStatement) (massInt : MbMassIntStatement)
    (avg : MbAverageStatement) (support : MbSupportStatement) : MbLawStatement := by
  intro p d L facts i B
  obtain ⟨hm, hp⟩ := facts.2.2.2.2.2.1 (torusK d L) (amp d L i ∅) B
  have h := avg p d L i B (inner d L) (massInt d L _ hm)
  refine ⟨mbWeight p i B, ?_, ?_, ?_, fun U hu => (h U hu).2⟩
  · intro q
    unfold mbWeight mbMass
    exact integral_nonneg (fun _ => mul_nonneg measureReal_nonneg measureReal_nonneg)
  · have : IsProbabilityMeasure (ambient d L) := by
      unfold ambient treeLaw Cascade.markedLaw
      infer_instance
    have hc := (h (fun _ => 1) (fun _ _ _ => rfl)).2
    simpa only [expect, markedAverage, integral_const, probReal_univ, one_smul, mul_one] using hc.symm
  · intro q hw
    by_contra hq
    apply hw
    have hz : (fun ω => mbMass (mbG p i B ω) q) = fun _ => (0:ℝ) := by
      funext ω
      exact Classical.byContradiction (fun ne => hq (support d L _ B (hp ω) q ne))
    rw [mbWeight, hz, integral_zero]

end Parisi
