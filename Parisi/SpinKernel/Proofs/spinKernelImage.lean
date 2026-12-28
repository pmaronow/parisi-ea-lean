module
public import Parisi.SpinKernel.Statements.Finite

namespace Parisi.SpinKernel.Proofs

open MeasureTheory

private theorem spinKernelImage_core {X Y : Type} [Fintype X] [Fintype Y]
    [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSingletonClass X] [MeasurableSingletonClass Y]
    (μ : ProbabilityMeasure X) (ν : ProbabilityMeasure Y) (j : Y → X)
    (mj : Measurable j) (hj : Function.Injective j) (c : ℝ)
    (h : ∀ y, μ.toMeasure.real {j y} = c * ν.toMeasure.real {y})
    (A : Set X) (hA : MeasurableSet A) :
    μ.toMeasure.real (Set.range j ∩ A) = c * (ν.map j).toMeasure.real A := by
  classical
  let s : Finset Y := (j ⁻¹' A).toFinset
  have hs : (s : Set Y) = j ⁻¹' A := Set.coe_toFinset _
  have himg : ((s.image j : Finset X) : Set X) = Set.range j ∩ A := by
    rw [Finset.coe_image, hs, Set.image_preimage_eq_range_inter]
  calc μ.toMeasure.real (Set.range j ∩ A)
      = μ.toMeasure.real ((s.image j : Finset X) : Set X) := by rw [himg]
    _ = ∑ x ∈ s.image j, μ.toMeasure.real {x} := by
          rw [sum_measureReal_singleton]
    _ = ∑ y ∈ s, μ.toMeasure.real {j y} :=
          Finset.sum_image hj.injOn
    _ = ∑ y ∈ s, c * ν.toMeasure.real {y} :=
          Finset.sum_congr rfl (fun y _ => h y)
    _ = c * ∑ y ∈ s, ν.toMeasure.real {y} := by
          rw [Finset.mul_sum]
    _ = c * ν.toMeasure.real (s : Set Y) := by
          rw [sum_measureReal_singleton]
    _ = c * ν.toMeasure.real (j ⁻¹' A) := by
          rw [hs]
    _ = c * (ν.map j).toMeasure.real A := by
          rw [ProbabilityMeasure.toMeasure_map, map_measureReal_apply mj hA]

public theorem spinKernelImage : Parisi.spinKernelImageStatement := by
  intro X Y _ _ _ _ _ _ μ ν j mj hj c h A hA
  exact spinKernelImage_core μ ν j mj hj c h A hA

end Parisi.SpinKernel.Proofs
