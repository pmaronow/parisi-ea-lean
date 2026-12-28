module
public import Parisi.Typical.Statements.Tests
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

open MeasureTheory Filter Topology

namespace Parisi.Typical.Proofs

private theorem truncLimit_pointwise (hl : ∀ R : Parisi.Arr,
    Tendsto (fun n => Parisi.Typical.fill n (Parisi.block n R)) atTop (𝓝 R))
    (f : C(Parisi.Arr, ℝ)) (R : Parisi.Arr) :
    Tendsto (fun n => f (Parisi.Typical.fill n (Parisi.block n R))) atTop (𝓝 (f R)) :=
  (f.continuous.tendsto R).comp (hl R)

private theorem truncLimit_continuous (hc : ∀ n : ℕ,
    Continuous (Parisi.Typical.fill n) ∧ Continuous (Parisi.block (C := 1) n))
    (f : C(Parisi.Arr, ℝ)) (n : ℕ) :
    Continuous (fun R : Parisi.Arr => f (Parisi.Typical.fill n (Parisi.block n R))) :=
  f.continuous.comp ((hc n).1.comp (hc n).2)

public theorem TypicalTruncLimit : Parisi.TypicalTruncLimitStatement := by
  intro hfill P f
  obtain ⟨hc, hl⟩ := hfill
  refine tendsto_integral_of_dominated_convergence (fun _ => ‖f‖)
    (fun n => (truncLimit_continuous hc f n).aestronglyMeasurable)
    (integrable_const _)
    (fun n => ae_of_all _ fun R => ContinuousMap.norm_coe_le_norm f (Parisi.Typical.fill n (Parisi.block n R)))
    (ae_of_all _ fun R => truncLimit_pointwise hl f R)

end Parisi.Typical.Proofs
