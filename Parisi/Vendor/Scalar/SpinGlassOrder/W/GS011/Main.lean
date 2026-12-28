-- Modified for this formalization. See THIRD_PARTY_NOTICES.md.
module

/- SPDX-License-Identifier: Apache-2.0 -/

public import Parisi.Vendor.Scalar.SpinGlassOrder.BP.GS.Statements

@[expose] public section

namespace SpinGlass.W.GS011

open SpinGlass.BP.GRID0 SpinGlass.BP.GS MeasureTheory Set
open scoped BigOperators Classical

noncomputable section

theorem main : SpinGlass.BP.GS.LinearizedCellGenerator := by
  intro hK hMix hTime hGrad hLap V _ p hp η hη l u hcell r hr b x
  have hlt : l < u := hcell.2.1
  have hMixAll := hMix p.law η p.levels hp.2.2 hη
  have h0 : mix p.law η 0 = p.law := hMixAll.1
  have hT0 : mixtureTrial p η 0 = p := by
    unfold mixtureTrial
    rw [h0]
  have hQθ : ∀ θ ∈ Icc (0 : ℝ) 1,
      cumulative (mix p.law η θ) l = (1 - θ) * cumulative p.law l + θ * cumulative η l :=
    fun θ hθ ↦ (hMixAll.2.2 θ hθ).2 l
  have hvalid : ∀ θ ∈ Icc (0 : ℝ) 1, (mixtureTrial p η θ).Valid := fun θ hθ ↦
    ⟨hp.1, hp.2.1, (hMixAll.2.2 θ hθ).1⟩

  have hheat : ∀ θ ∈ Icc (0 : ℝ) 1,
      derivWithin (fun s ↦ (mixtureTrial p η θ).potential b s x) (Icc l u) r =
        -(p.variances.2.1 / 2) * (fieldLaplacian ((mixtureTrial p η θ).potential b r) x +
          cumulative (mix p.law η θ) l * ∑ i, ((mixtureTrial p η θ).magnetization b r x i) ^ 2) := by
    intro θ hθ
    have hJ := (hK.2.2 V (mixtureTrial p η θ) (hvalid θ hθ)).2.2.2.2.2.2.2.2.2.1 l u hcell r hr b x
    exact hJ.derivWithin ((uniqueDiffOn_Icc hlt) r hr)
  have hmem0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one

  have hLapD := hLap hK hGrad V p hp η hη l u hcell r hr b x
  have hsq : ∀ i : V, HasDerivWithinAt (fun θ ↦ ((mixtureTrial p η θ).magnetization b r x i) ^ 2)
      (2 * p.magnetization b r x i * coordinatePartial (massDirection p η b r) x i)
      (Icc 0 1) 0 := by
    intro i
    have hm := (hGrad hK V p hp η hη l u hcell r hr b x i).pow 2
    have e : (mixtureTrial p η 0).magnetization b r x i = p.magnetization b r x i := by
      rw [hT0]
    simp only [e] at hm
    convert hm using 1
    norm_num
  have hS : HasDerivWithinAt (fun θ ↦ ∑ i, ((mixtureTrial p η θ).magnetization b r x i) ^ 2)
      (∑ i, 2 * p.magnetization b r x i * coordinatePartial (massDirection p η b r) x i)
      (Icc 0 1) 0 := by
    convert HasDerivWithinAt.sum (u := (Finset.univ : Finset V))
      (fun i (_ : i ∈ Finset.univ) ↦ hsq i) using 1
    funext θ
    simp [Finset.sum_apply]
  have hQ : HasDerivWithinAt (fun θ ↦ cumulative (mix p.law η θ) l)
      (cumulative η l - cumulative p.law l) (Icc 0 1) 0 := by
    have hlin : HasDerivWithinAt (fun θ : ℝ ↦ (1 - θ) * cumulative p.law l + θ * cumulative η l)
        (-1 * cumulative p.law l + 1 * cumulative η l) (Icc 0 1) 0 :=
      (((hasDerivAt_id' (0 : ℝ)).const_sub 1).mul_const (cumulative p.law l) |>.add
        ((hasDerivAt_id' (0 : ℝ)).mul_const (cumulative η l))).hasDerivWithinAt
    exact (hlin.congr (fun θ hθ ↦ hQθ θ hθ) (by simp [h0])).congr_deriv (by ring)

  have hF := (hLapD.add (hQ.mul hS)).const_mul (-(p.variances.2.1 / 2))
  have hG := hF.congr (fun θ hθ ↦ hheat θ hθ) (hheat 0 hmem0)
  have hG2 : HasDerivWithinAt
      (fun θ ↦ derivWithin (fun s ↦ (mixtureTrial p η θ).potential b s x) (Icc l u) r)
      (-(p.variances.2.1 / 2) * (fieldLaplacian (massDirection p η b r) x +
        ((cumulative η l - cumulative p.law l) * ∑ i, (p.magnetization b r x i) ^ 2 +
          cumulative p.law l * ∑ i, 2 * p.magnetization b r x i *
            coordinatePartial (massDirection p η b r) x i)))
      (Icc 0 1) 0 :=
    hG.congr_deriv (by rw [hT0, h0])
  have hTimeD := hTime hK V p hp η hη l u hcell r hr b x
  have hTD : massDirectionTime p η b l u r x =
      -(p.variances.2.1 / 2) * (fieldLaplacian (massDirection p η b r) x +
        ((cumulative η l - cumulative p.law l) * ∑ i, (p.magnetization b r x i) ^ 2 +
          cumulative p.law l * ∑ i, 2 * p.magnetization b r x i *
            coordinatePartial (massDirection p η b r) x i)) :=
    (uniqueDiffOn_Icc zero_lt_one 0 hmem0).eq_deriv _ hTimeD hG2
  have hSD : ∑ i, 2 * p.magnetization b r x i * coordinatePartial (massDirection p η b r) x i =
      2 * ∑ i, p.magnetization b r x i * coordinatePartial (massDirection p η b r) x i := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  unfold Trial.generator
  rw [hTD, hSD]
  ring

end

end SpinGlass.W.GS011
