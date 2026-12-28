-- Modified for this formalization. See THIRD_PARTY_NOTICES.md.
module

/- SPDX-License-Identifier: Apache-2.0 -/

public import Parisi.Vendor.Scalar.SpinGlassOrder.BP.GK.Statements

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace SpinGlass.W.GK007

open MeasureTheory Filter Topology Set

theorem integrable_of_bound {Ω G : Type} [MeasurableSpace Ω] [NormedAddCommGroup G] {μ : Measure Ω}
    {g : Ω → G} {b : Ω → ℝ} (hb : Integrable b μ) (hg : AEStronglyMeasurable g μ)
    (hgb : ∀ z, ‖g z‖ ≤ b z) : Integrable g μ :=
  hb.mono' hg (ae_of_all _ hgb)

theorem aestronglyMeasurable_curryLeft {Ω E : Type} [MeasurableSpace Ω] [NormedAddCommGroup E]
    [NormedSpace ℝ E] {μ : Measure Ω} (m : ℕ)
    {g : Ω → ContinuousMultilinearMap ℝ (fun _ : Fin (m + 1) => E) ℝ}
    (hg : AEStronglyMeasurable g μ) :
    AEStronglyMeasurable (fun z => (g z).curryLeft) μ :=
  (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (m + 1) => E) ℝ).continuous.comp_aestronglyMeasurable hg

theorem main : SpinGlass.BP.GK.RelativeTaylorIntegral := by
  intro hRID Ω E _ _ _ μ s n hs f P B hP hBint hmeas hbound
  refine ⟨?_, ?_, ?_⟩
  ·
    intro x hx
    have hI : Integrable (fun z => P x z 0) μ :=
      integrable_of_bound (hBint 0 (Nat.zero_le n)) (hmeas x hx 0 (Nat.zero_le n))
        (fun z => hbound x hx 0 (Nat.zero_le n) z)
    show (∫ z, P x z 0 ∂μ).curry0 = ∫ z, f x z ∂μ
    have h1 : (∫ z, P x z 0 ∂μ).curry0 = (∫ z, P x z 0 ∂μ) 0 := rfl
    rw [h1, ContinuousMultilinearMap.integral_apply hI]
    exact integral_congr_ae (ae_of_all _ fun z => (hP z).zero_eq x hx)
  ·
    intro m hm x hx
    have hm' : m < n := by exact_mod_cast hm
    have hm1 : m + 1 ≤ n := hm'
    have hmn : m ≤ n := hm'.le
    have hPI : Integrable (fun z => P x z (m + 1)) μ :=
      integrable_of_bound (hBint (m + 1) hm1) (hmeas x hx (m + 1) hm1)
        (fun z => hbound x hx (m + 1) hm1 z)

    have hI := integrable_of_bound (g := fun z => (P x z (m + 1)).curryLeft) (hBint (m + 1) hm1)
      (aestronglyMeasurable_curryLeft m (hmeas x hx (m + 1) hm1)) (fun z => by
        rw [ContinuousMultilinearMap.curryLeft_norm]
        exact hbound x hx (m + 1) hm1 z)

    have hcomm : ∫ z, (P x z (m + 1)).curryLeft ∂μ = (∫ z, P x z (m + 1) ∂μ).curryLeft := by
      refine ContinuousLinearMap.ext fun v => ContinuousMultilinearMap.ext fun w => ?_
      rw [ContinuousLinearMap.integral_apply hI v,
        ContinuousMultilinearMap.integral_apply (hI.apply_continuousLinearMap v) w]
      simp only [ContinuousMultilinearMap.curryLeft_apply]
      rw [ContinuousMultilinearMap.integral_apply hPI (Fin.cons v w)]
    rw [← hcomm]
    exact hRID Ω E _ μ s hs (fun y z => P y z m) (fun y z => (P y z (m + 1)).curryLeft)
      (B (m + 1)) (hBint (m + 1) hm1)
      (fun y hy => ⟨integrable_of_bound (hBint m hmn) (hmeas y hy m hmn)
          (fun z => hbound y hy m hmn z),
        integrable_of_bound (hBint (m + 1) hm1) (aestronglyMeasurable_curryLeft m
          (hmeas y hy (m + 1) hm1)) (fun z => by
            rw [ContinuousMultilinearMap.curryLeft_norm]
            exact hbound y hy (m + 1) hm1 z)⟩)
      (fun y hy z => ⟨(hP z).fderivWithin m hm y hy, by
        rw [ContinuousMultilinearMap.curryLeft_norm]
        exact hbound y hy (m + 1) hm1 z⟩)
      x hx
  ·
    intro m hm x hx
    have hmn : m ≤ n := by exact_mod_cast hm
    refine tendsto_integral_filter_of_dominated_convergence (B m) ?_ ?_ (hBint m hmn) ?_
    · exact eventually_nhdsWithin_of_forall fun y hy => hmeas y hy m hmn
    · exact eventually_nhdsWithin_of_forall fun y hy =>
        ae_of_all _ fun z => hbound y hy m hmn z
    · exact ae_of_all _ fun z => ((hP z).cont m hm).continuousWithinAt hx

end SpinGlass.W.GK007
