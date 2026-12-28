module

public import Parisi.Brascamp.Statements.Approximation

public section
namespace Parisi

theorem blApprox_of_mollification
    (hm : blMetricStatement) (hc : blLipContinuousStatement)
    (hs : blMollifySmoothStatement) (hl : blMollifyLipStatement)
    (he : blMollifyErrorStatement) : blApproxStatement := by
  intro I _ L f hL hf r hr
  have h := (hm I L f hL).mp hf
  exact ⟨blMollify r f, hs I r f hr (hc I L f hL hf),
    (hm I L _ hL).mpr (hl I r f _ hr h), he I r L f hr hL h⟩

end Parisi
