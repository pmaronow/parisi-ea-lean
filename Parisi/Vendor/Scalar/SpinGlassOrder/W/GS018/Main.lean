-- Modified for this formalization. See THIRD_PARTY_NOTICES.md.
module

/- SPDX-License-Identifier: Apache-2.0 -/

public import Parisi.Vendor.Scalar.SpinGlassOrder.BP.GS.Statements

@[expose] public section

noncomputable section

namespace SpinGlass.W.GS018

open MeasureTheory Set Metric Filter

private def levelSet (levels : List ℝ) : Set ℝ := ((levels.toFinset : Finset ℝ) : Set ℝ)

private theorem levelSet_isClosed (levels : List ℝ) : IsClosed (levelSet levels) :=
  (Finset.finite_toSet _).isClosed

private theorem mem_levelSet {levels : List ℝ} {x : ℝ} :
    x ∈ levelSet levels ↔ x ∈ levels := by
  simp [levelSet]

private def distTest (K : Set ℝ) : C(Icc (0 : ℝ) 1, ℝ) :=
  ⟨fun x ↦ infDist (x : ℝ) K, (continuous_infDist_pt K).comp continuous_subtype_val⟩

private theorem distTest_apply (K : Set ℝ) (x : Icc (0 : ℝ) 1) :
    distTest K x = infDist (x : ℝ) K := rfl

private theorem ae_mem_iff_integral_eq_zero {levels : List ℝ} (h0 : (0 : ℝ) ∈ levels)
    (ν : SpinGlass.OrderParameter) :
    (∀ᵐ x : Icc (0 : ℝ) 1 ∂(ν : Measure (Icc (0 : ℝ) 1)), (x : ℝ) ∈ levels) ↔
      (∫ x, distTest (levelSet levels) x ∂(ν : Measure (Icc (0 : ℝ) 1))) = 0 := by
  have hK : (levelSet levels).Nonempty := ⟨0, mem_levelSet.2 h0⟩
  have hcl := levelSet_isClosed levels
  have hint : Integrable (distTest (levelSet levels)) (ν : Measure (Icc (0 : ℝ) 1)) :=
    (distTest (levelSet levels)).continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hnn : 0 ≤ᵐ[(ν : Measure (Icc (0 : ℝ) 1))] distTest (levelSet levels) :=
    Eventually.of_forall fun x ↦ by rw [distTest_apply]; exact infDist_nonneg
  rw [integral_eq_zero_iff_of_nonneg_ae hnn hint]
  constructor
  · intro h
    filter_upwards [h] with x hx
    simp only [Pi.zero_apply, distTest_apply]
    exact infDist_zero_of_mem (mem_levelSet.2 hx)
  · intro h
    filter_upwards [h] with x hx
    have hxK : (x : ℝ) ∈ levelSet levels :=
      (hcl.mem_iff_infDist_zero hK).2 (by simpa [distTest_apply] using hx)
    exact mem_levelSet.1 hxK

theorem main : SpinGlass.BP.GS.GridLawsCompact := by
  intro levels hG
  obtain ⟨h0, h1, hpair⟩ := hG
  have h0mem : (0 : ℝ) ∈ levels := List.mem_of_mem_head? (Option.mem_def.2 h0)
  have hS : {ν : SpinGlass.OrderParameter | SpinGlass.IsTrialGrid ν levels} =
      {ν : SpinGlass.OrderParameter |
        (∫ x, distTest (levelSet levels) x ∂(ν : Measure (Icc (0 : ℝ) 1))) = 0} := by
    ext ν
    constructor
    · rintro ⟨-, -, -, hae⟩
      exact (ae_mem_iff_integral_eq_zero h0mem ν).1 hae
    · intro h
      exact ⟨h0, h1, hpair, (ae_mem_iff_integral_eq_zero h0mem ν).2 h⟩
  rw [hS]
  have hclosed : IsClosed {ν : SpinGlass.OrderParameter |
      (∫ x, distTest (levelSet levels) x ∂(ν : Measure (Icc (0 : ℝ) 1))) = 0} :=
    isClosed_eq (ProbabilityMeasure.continuous_integral_continuousMap (distTest (levelSet levels)))
      continuous_const
  refine ⟨hclosed.isCompact, ?_⟩
  let x0 : Icc (0 : ℝ) 1 := ⟨0, by simp⟩
  refine ⟨⟨Measure.dirac x0, inferInstance⟩, ?_⟩
  show ∫ x, distTest (levelSet levels) x ∂(Measure.dirac x0) = 0
  rw [integral_dirac, distTest_apply]
  exact infDist_zero_of_mem (mem_levelSet.2 h0mem)

end SpinGlass.W.GS018
