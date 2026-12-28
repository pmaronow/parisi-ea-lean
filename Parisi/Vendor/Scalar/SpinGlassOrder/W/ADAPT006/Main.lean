-- Modified for this formalization. See THIRD_PARTY_NOTICES.md.
module

/- SPDX-License-Identifier: Apache-2.0 -/

public import Parisi.Vendor.Scalar.SpinGlassOrder.BP.ADAPT.Statements

@[expose] public section

namespace SpinGlass.W.ADAPT006

open MeasureTheory
open scoped NNReal

theorem main : SpinGlass.BP.ADAPT.DonorMidpoint := by
  intro μ ν
  apply Subtype.ext
  have ht : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by norm_num
  have key := Paper.parisiMix_measure (μ : Paper.ParisiMeasure) (ν : Paper.ParisiMeasure) (1 / 2) ht
  have h : (1 - 1 / 2 : ℝ) = 1 / 2 := by norm_num
  rw [h] at key
  show (SpinGlass.parisiMidpoint μ ν : Measure Paper.Overlap) =
    (Paper.parisiMix (μ : Paper.ParisiMeasure) (ν : Paper.ParisiMeasure) (1 / 2) : Measure Paper.Overlap)
  rw [key]
  rfl

end SpinGlass.W.ADAPT006
