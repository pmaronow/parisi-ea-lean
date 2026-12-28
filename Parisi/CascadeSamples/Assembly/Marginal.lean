module
public import Parisi.CascadeSamples.Statements.Marginal

@[expose] public section
noncomputable section
open MeasureTheory Parisi.Cascade
namespace Parisi.CascadeSamples

theorem atomicTest_of_steps (hg : GridValueStatement) (ht : TailIntegralStatement) :
    AtomicTestStatement := by
  intro ν r q hq f
  have he : steps q (values q f) =ᵐ[ν.toMeasure] fun x => f (embed x) := by
    filter_upwards [hq.2.2] with x hx
    obtain ⟨k, rfl⟩ := hx
    exact hg r q hq.1 f k
  obtain ⟨hi, hv⟩ := ht ν r q (values q f)
  exact ⟨hi.congr he, (integral_congr_ae he.symm).trans hv⟩

theorem marginal_of_tests (ha : AtomicTestStatement) (hp : PatchStatement)
    (ht : PairTestStatement) (he : EvaluationStatement) (hl : SignedLawStatement) :
    MarginalStatement := by
  intro ν r q hq hb hm
  apply hl
  intro f
  have hc : Continuous (fun R : Arr => f (R 0 1)) := f.continuous.comp (by fun_prop)
  exact (he r _ q hm _ hc).2.2.trans
    ((ht r _ q hb (hp r q) f).trans (ha ν r q hq f).2.symm)

end Parisi.CascadeSamples
