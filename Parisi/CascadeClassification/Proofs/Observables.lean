module
public import Parisi.CascadeClassification.Statements.Graph

namespace Parisi.CascadeClassification.Proofs

open MeasureTheory

private theorem lawTest_of_continuous {g : Parisi.Arr → ℝ} (hg : Continuous g) :
    Parisi.CascadeClassification.LawTest g := by
  refine ⟨hg, fun P => ?_, ?_⟩
  · exact (BoundedContinuousFunction.mkOfCompact (⟨g, hg⟩ : C(Parisi.Arr, ℝ))).integrable
      P.toMeasure
  · exact ProbabilityMeasure.continuous_integral_continuousMap (⟨g, hg⟩ : C(Parisi.Arr, ℝ))

private theorem entry_continuous (i j : ℕ) :
    Continuous fun R : Parisi.Arr => R i j := by
  exact (continuous_apply j).comp (continuous_apply i)

private theorem block_continuous (n : ℕ) :
    Continuous fun R : Parisi.Arr => Parisi.block n R := by
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  exact entry_continuous i.val j.val

public theorem Observables : Parisi.CascadeClassification.ObservablesStatement := by
  intro n F f
  have hF : Continuous fun R : Parisi.Arr => F (Parisi.block n R) :=
    F.continuous.comp (block_continuous n)
  have hf1 : Continuous fun R : Parisi.Arr => f (R 0 1) :=
    f.continuous.comp (entry_continuous 0 1)
  refine ⟨lawTest_of_continuous hF, lawTest_of_continuous hf1, fun j => ?_⟩
  exact lawTest_of_continuous (hF.mul (f.continuous.comp (entry_continuous 0 j)))

end Parisi.CascadeClassification.Proofs
