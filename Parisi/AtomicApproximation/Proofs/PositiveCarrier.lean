module
public import Parisi.AtomicApproximation.Statements.Grids

namespace Parisi.AtomicApproximation.Proofs

open MeasureTheory

private lemma ae_notMem_of_zero_mass (μ : Measure UnitQ) (F : Finset UnitQ)
    (h : ∀ x ∈ F, μ {x} = 0) : ∀ᵐ x ∂μ, x ∉ F := by
  rw [ae_iff]
  have hsub : {a : UnitQ | ¬ (a ∉ F)} ⊆ ⋃ x ∈ F, ({x} : Set UnitQ) := by
    intro a ha
    exact Set.mem_iUnion₂.2 ⟨a, not_not.1 ha, rfl⟩
  have hle : μ (⋃ x ∈ F, ({x} : Set UnitQ)) ≤ 0 :=
    (measure_biUnion_finset_le F (fun x => ({x} : Set UnitQ))).trans
      (le_of_eq (Finset.sum_eq_zero h))
  exact nonpos_iff_eq_zero.1 (le_trans (measure_mono hsub) hle)

public theorem PositiveCarrier : Parisi.AtomicApproximation.PositiveCarrierStatement := by
  intro ν hν
  classical
  obtain ⟨s, hs⟩ := hν

  have hnull : ∀ᵐ x ∂ν.toMeasure, x ∉ s.filter (fun x => ¬ 0 < ν.toMeasure {x}) := by
    apply ae_notMem_of_zero_mass
    intro x hx
    exact nonpos_iff_eq_zero.1 (not_lt.1 (Finset.mem_filter.1 hx).2)

  have hAE : ∀ᵐ x ∂ν.toMeasure, x ∈ s.filter (fun x => 0 < ν.toMeasure {x}) := by
    filter_upwards [hs, hnull] with x hx1 hx2
    exact Finset.mem_filter.2 ⟨hx1, not_not.1 fun h => hx2 (Finset.mem_filter.2 ⟨hx1, h⟩)⟩
  refine ⟨s.filter (fun x => 0 < ν.toMeasure {x}), ?_, ?_, hAE⟩
  ·
    rw [Finset.nonempty_iff_ne_empty]
    intro hempty
    rw [hempty] at hAE
    have hfalse : ∀ᵐ x ∂ν.toMeasure, False := hAE.mono fun x hx => by simp at hx
    have h0 : ν.toMeasure = 0 := ae_eq_bot.1 (Filter.eventually_false_iff_eq_bot.1 hfalse)
    have hu := measure_univ (μ := ν.toMeasure)
    rw [h0] at hu
    simp at hu
  · intro x hx
    exact (Finset.mem_filter.1 hx).2

end Parisi.AtomicApproximation.Proofs
