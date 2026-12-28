module
public import Parisi.SpinKernel.Statements.Finite

public section
open MeasureTheory

namespace Parisi

theorem spinKernelPos : spinKernelPosStatement := by
  intro V _ _ H
  exact Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty

theorem spinKernelEmpty : spinKernelEmptyStatement := by
  intro V _ _ H hV hH
  let _ : IsEmpty V := hV
  simp [partition, hH, Spin]

theorem spinKernelMass_of_atom (hz : spinKernelPosStatement) (ha : spinKernelAtomStatement) :
    spinKernelMassStatement := by
  intro V _ _ H
  exact ha V H (hz V H)

theorem spinKernelSupport_of_mass (hz : spinKernelPosStatement) (hm : spinKernelMassStatement) :
    spinKernelSupportStatement := by
  intro V _ _ H σ
  rw [← ofReal_measureReal, hm V H σ]
  exact ENNReal.ofReal_pos.mpr (div_pos (Real.exp_pos _) (hz V H))

theorem spinKernelScale_of_mass (hz : spinKernelPosStatement) (hm : spinKernelMassStatement) :
    spinKernelScaleStatement := by
  intro V _ _ H B j τ
  rw [hm V H, hm _ (H ∘ j)]
  exact (div_mul_div_cancel₀' (hz _ (H ∘ j)).ne' _ _).symm

theorem spinKernelRestriction_of_scale (hj : spinKernelJoinStatement)
    (hi : spinKernelImageStatement) (hs : spinKernelScaleStatement) :
    spinKernelRestrictionStatement := by
  intro V _ _ H B j A hA
  rw [← (hj V B).2]
  exact hi _ _ (boltzmann H) (boltzmann (H ∘ j)) j (measurable_of_finite j)
    (hj V B).1 _ (hs V H B) A hA

theorem spinKernelPin_of_restriction (hz : spinKernelPosStatement)
    (hr : spinKernelRestrictionStatement) (hc : spinKernelCancelStatement) :
    spinKernelPinStatement := by
  intro V _ _ H B
  have hmass := hr V H B Set.univ MeasurableSet.univ
  simp only [Set.inter_univ, probReal_univ, mul_one] at hmass
  have hpos : 0 < (boltzmann H).toMeasure (pinEvent B) := by
    rw [← ofReal_measureReal, hmass]
    exact ENNReal.ofReal_pos.mpr (div_pos (hz _ _) (hz V H))
  refine ⟨hmass, hpos, hc V _ _ B hpos ?_⟩
  intro A hA
  rw [hmass]
  exact hr V H B A hA

theorem spinKernelFinite_of_pin (hz : spinKernelPosStatement) (he : spinKernelEmptyStatement)
    (hm : spinKernelMassStatement) (hs : spinKernelSupportStatement)
    (hp : spinKernelPinStatement) : spinKernelFiniteStatement := by
  intro V _ _ H
  exact ⟨hz V H, hs V H, hm V H, he V H, fun B => (hp V H B).2⟩

end Parisi
