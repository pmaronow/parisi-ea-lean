-- Modified for this formalization. See THIRD_PARTY_NOTICES.md.
module

/- SPDX-License-Identifier: Apache-2.0 -/

public import Parisi.Vendor.Scalar.SpinGlassOrder.BP.ADAPT.Statements
public import Parisi.Vendor.Scalar.SKMB.FRSB.PotentialMeasureContinuity

@[expose] public section

namespace SpinGlass.W.ADAPT001

open MeasureTheory Filter Topology Set

theorem main : SpinGlass.BP.ADAPT.PotentialWeakContinuity := by
  intro β x
  rw [continuous_iff_continuousAt]
  intro η
  have hν : Tendsto (fun η' : SpinGlass.OrderParameter => (η' : Paper.ParisiMeasure))
      (𝓝 η) (𝓝 (η : Paper.ParisiMeasure)) := tendsto_id
  exact FRSB.tendsto_parisiPotential_of_weak β (η : Paper.ParisiMeasure)
    (fun η' : SpinGlass.OrderParameter => (η' : Paper.ParisiMeasure)) hν 0 x
    ⟨le_rfl, zero_le_one⟩

end SpinGlass.W.ADAPT001
