-- Modified for this formalization. See THIRD_PARTY_NOTICES.md.
module

/- SPDX-License-Identifier: Apache-2.0 -/

public import Parisi.Vendor.Scalar.SpinGlassOrder.BP.GS.Statements

@[expose] public section

namespace SpinGlass.W.GS026

open Set MeasureTheory
open SpinGlass.BP.GS

theorem main : SpinGlass.BP.GS.ForwardTriangleBound := by
  unfold SpinGlass.BP.GS.ForwardTriangleBound
  intro hArea M S q δ hq hδ hM0 hS hMono hSign hFwd hBwd
  have hq0 : 0 ≤ q := hq.1
  have hq1 : q < 1 := hq.2
  have hδ' : 0 < δ := hδ
  obtain ⟨hqδ1, hFint⟩ := hSign.1 hq1
  have hSc : ContinuousOn S (Icc q (q + δ)) :=
    hS.mono (Icc_subset_Icc hq0 hqδ1)
  have hF := (hArea M S q (q + δ) (by linarith) hSc hFwd).1
  have e1 : q + δ - q = δ := by ring
  rw [e1] at hF
  have hδsq : 0 ≤ δ ^ 2 := sq_nonneg δ
  rcases hq0.eq_or_lt with h0 | hpos
  ·
    have hMq : 0 ≤ M q := by rw [← h0]; exact hM0
    have hprod : 0 ≤ δ * (M q - q) := mul_nonneg hδ'.le (by rw [← h0]; linarith)
    linarith
  ·
    obtain ⟨hqδ0, hBw⟩ := hSign.2 hpos
    have hle : q - δ ≤ q := by linarith
    have hBsub : Icc (q - δ) q ⊆ Icc 0 1 := Icc_subset_Icc hqδ0 hq1.le
    have hSc' : ContinuousOn S (Icc (q - δ) q) := hS.mono hBsub
    have hB := (hArea M S (q - δ) q (by linarith) hSc' (hBwd hpos)).2
    have e2 : q - (q - δ) = δ := by ring
    rw [e2] at hB
    have hMonoB : MonotoneOn M (Icc (q - δ) q) := hMono.mono hBsub
    have hpre : Preperfect (Icc (q - δ) q) :=
      isPreconnected_Icc.preperfect_of_nontrivial
        ⟨q - δ, ⟨le_refl _, hle⟩, q, ⟨hle, le_refl _⟩, ne_of_lt (by linarith)⟩
    have hU : 0 ≤ ∫ r in (q - δ)..q, (r - (q - δ)) * S r := by
      apply intervalIntegral.integral_nonneg hle
      intro u hu
      apply mul_nonneg (by linarith [hu.1])
      exact (hBwd hpos u hu).nonneg_of_monotoneOn (hpre u hu) hMonoB
    linarith

end SpinGlass.W.GS026
