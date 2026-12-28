module
public import Parisi.PinRemoval.Statements.Limit

namespace Parisi.PinRemoval.Proofs

open MeasureTheory Filter Topology

private theorem tendsto_box_sum {X : Type} [Countable X] [MeasurableSpace X]
    [MeasurableSingletonClass X] (μ : Measure X) (B : Finset X → Finset X)
    (hB : Tendsto B atTop atTop) (g : X → ℝ) (hg : Integrable g μ) :
    Tendsto (fun S => ∑ a ∈ B S, μ.real {a} * g a) atTop (𝓝 (∫ a, g a ∂μ)) := by
  have hmeas : ∀ S, MeasurableSet (↑(B S) : Set X) :=
    fun S => (B S).finite_toSet.measurableSet
  have hid : ∀ S, ∫ a, (↑(B S) : Set X).indicator g a ∂μ = ∑ a ∈ B S, μ.real {a} * g a := by
    intro S
    rw [integral_indicator (hmeas S), setIntegral_finset (B S) hg.integrableOn]
    simp only [smul_eq_mul]
  have hlim : Tendsto (fun S => ∫ a, (↑(B S) : Set X).indicator g a ∂μ) atTop
      (𝓝 (∫ a, g a ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun a => ‖g a‖) ?_ ?_ hg.norm ?_
    · exact Eventually.of_forall fun S => hg.aestronglyMeasurable.indicator (hmeas S)
    · exact Eventually.of_forall fun S => ae_of_all _ fun a => norm_indicator_le_norm_self g a
    · refine ae_of_all _ fun a => ?_
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hB.eventually (eventually_ge_atTop {a})] with S hS
      have ha : a ∈ B S := hS (Finset.mem_singleton_self a)
      exact (Set.indicator_of_mem (Finset.mem_coe.mpr ha) g).symm
  exact (tendsto_congr hid).mp hlim

public theorem pinRemovalBox : Parisi.pinRemovalBoxStatement := by
  intro d w g hg
  exact tendsto_box_sum w.toMeasure PinRemoval.box
    (tendsto_atTop_mono (fun S => Finset.subset_insert _ S) tendsto_id) g hg

end Parisi.PinRemoval.Proofs
