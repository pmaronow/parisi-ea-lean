-- Modified for this formalization. See THIRD_PARTY_NOTICES.md.
module

/- SPDX-License-Identifier: Apache-2.0 -/

public import Parisi.Vendor.Scalar.SpinGlassOrder.BP.ADAPT.Statements
public import Parisi.Vendor.Scalar.SKMB.FRSB.ConstantMassEvolution

@[expose] public section

namespace SpinGlass.W.ADAPT003

open MeasureTheory Set

theorem open_cell_null (η : SpinGlass.OrderParameter) (earlier : List ℝ) (q r : ℝ)
    (tail : List ℝ) (hη : SpinGlass.IsTrialGrid η (earlier ++ q :: r :: tail)) :
    (η : MeasureTheory.Measure (Set.Icc (0 : ℝ) 1)) {x | (x : ℝ) ∈ Ioo q r} = 0 := by
  rw [measure_eq_zero_iff_ae_notMem]
  have hP := hη.2.2.1
  rw [List.pairwise_append] at hP
  obtain ⟨_, hTail, hCross⟩ := hP
  rw [List.pairwise_cons, List.pairwise_cons] at hTail
  obtain ⟨_, hR, _⟩ := hTail
  filter_upwards [hη.2.2.2] with x hx hxI
  have hmem : (x : ℝ) ∈ earlier ∨ (x : ℝ) = q ∨ (x : ℝ) = r ∨ (x : ℝ) ∈ tail := by
    simpa [or_assoc] using hx
  rcases hmem with h | h | h | h
  · have := hCross _ h q (List.mem_cons_self)
    linarith [hxI.1]
  · linarith [hxI.1, h]
  · linarith [hxI.2, h]
  · have := hR _ h
    linarith [hxI.2]

theorem main : SpinGlass.BP.ADAPT.TrialGridCellCDF := by
  intro η earlier q r tail hη s hs
  have hz : ((η : Paper.ParisiMeasure) : Measure Paper.Overlap) {x : Paper.Overlap | (x : ℝ) ∈ Ioo q r} = 0 :=
    open_cell_null η earlier q r tail hη
  exact FRSB.parisiCDF_eq_left_of_interval_mass_zero (η : Paper.ParisiMeasure) hz hs

end SpinGlass.W.ADAPT003
