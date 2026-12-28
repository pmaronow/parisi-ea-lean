-- Modified for this formalization. See THIRD_PARTY_NOTICES.md.
module

/- SPDX-License-Identifier: Apache-2.0 -/

public import Parisi.Vendor.Scalar.SpinGlassOrder.BP.GK.Statements

set_option autoImplicit false

namespace SpinGlass.W.GK036

@[expose] public section

open MeasureTheory ProbabilityTheory Set SpinGlass.BP
open scoped Classical

noncomputable section

private instance instProbStandardNormal : IsProbabilityMeasure SpinGlass.standardNormal := by
  unfold SpinGlass.standardNormal
  infer_instance

section Reindex

variable {ι κ : Type} [Fintype ι] [Fintype κ]

theorem uncurry_measurePreserving (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    MeasurePreserving (fun v : ι → κ → ℝ ↦ fun x : ι × κ ↦ v x.1 x.2)
      (Measure.pi fun _ : ι ↦ Measure.pi fun _ : κ ↦ μ) (Measure.pi fun _ : ι × κ ↦ μ) := by
  have hmeas : Measurable (fun v : ι → κ → ℝ ↦ fun x : ι × κ ↦ v x.1 x.2) := by fun_prop
  refine ⟨hmeas, ?_⟩
  refine (Measure.pi_eq fun s hs ↦ ?_).symm
  rw [Measure.map_apply hmeas (MeasurableSet.univ_pi hs)]
  have hpre : (fun v : ι → κ → ℝ ↦ fun x : ι × κ ↦ v x.1 x.2) ⁻¹' univ.pi s =
      univ.pi fun i ↦ univ.pi fun k ↦ s (i, k) := by
    ext v
    simp [Set.mem_pi, Prod.forall]
  rw [hpre, Measure.pi_pi]
  simp only [Measure.pi_pi]
  rw [Fintype.prod_prod_type]

theorem curry_measurePreserving (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    MeasurePreserving (fun w : ι × κ → ℝ ↦ fun i k ↦ w (i, k))
      (Measure.pi fun _ : ι × κ ↦ μ) (Measure.pi fun _ : ι ↦ Measure.pi fun _ : κ ↦ μ) :=
  MeasurePreserving.symm (MeasurableEquiv.curry ι κ ℝ).symm (uncurry_measurePreserving μ)

end Reindex

theorem measurePreserving_prodMap {α β γ δ : Type} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] [MeasurableSpace δ] {f : α → β} {g : γ → δ}
    {μa : Measure α} {μb : Measure β} {μc : Measure γ} {μd : Measure δ} [SFinite μc]
    (hf : MeasurePreserving f μa μb) (hg : MeasurePreserving g μc μd) :
    MeasurePreserving (Prod.map f g) (μa.prod μc) (μb.prod μd) := by
  refine ⟨hf.measurable.prodMap hg.measurable, ?_⟩

  have hd : SFinite μd := by
    rw [← hg.map_eq]
    infer_instance
  ext s hs
  have hm := hf.measurable.prodMap hg.measurable
  rw [Measure.map_apply hm hs, Measure.prod_apply (hm hs), Measure.prod_apply hs,
    ← hf.lintegral_comp (measurable_measure_prodMk_left hs)]
  refine lintegral_congr fun a ↦ ?_
  exact (Measure.map_apply hg.measurable (measurable_prodMk_left (x := f a) hs)).symm.trans
    (congrArg (fun μ : Measure δ ↦ μ (Prod.mk (f a) ⁻¹' s)) hg.map_eq)

def splitNoise (V : Type) (L : ℕ) (hL : 0 < L) :
    (SpinGlass.Bond V ⊕ (Fin L × V)) ≃ ((SpinGlass.Bond V ⊕ V) ⊕ (Fin (L - 1) × V)) where
  toFun
    | .inl e => .inl (.inl e)
    | .inr (j, i) =>
        if h : j.val = 0 then .inl (.inr i)
        else .inr (⟨j.val - 1, by have := j.isLt; omega⟩, i)
  invFun
    | .inl (.inl e) => .inl e
    | .inl (.inr i) => .inr (⟨0, hL⟩, i)
    | .inr (k, i) => .inr (⟨k.val + 1, by have := k.isLt; omega⟩, i)
  left_inv := by
    rintro (e | ⟨j, i⟩)
    · rfl
    · by_cases h : j.val = 0
      · have hj : (⟨0, hL⟩ : Fin L) = j := Fin.ext h.symm
        simp [h, hj]
      · have hj : (⟨j.val - 1 + 1, by have := j.isLt; omega⟩ : Fin L) = j :=
          Fin.ext (by simp only; omega)
        simp [h, hj]
  right_inv := by
    rintro ((e | i) | ⟨k, i⟩)
    · rfl
    · simp
    · simp

theorem rawField_zero {V : Type} [Fintype V] (p : GRID0.Trial V) (hL : 0 < p.levels.length)
    (h0 : p.levels.head? = some 0) (hpw : p.levels.Pairwise (· < ·))
    (z : p.Noise → ℝ) (i : V) :
    p.rawField z 0 i = Real.sqrt p.variances.2.2 * z (.inr (⟨0, hL⟩, i)) := by
  have hz0 : p.levels[0]'hL = 0 := by
    have h := h0
    rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hL] at h
    exact Option.some.inj h
  have hpos : ∀ j : Fin p.levels.length, j.val ≠ 0 → 0 < p.levels[j] := by
    intro j hj
    have hlt : (⟨0, hL⟩ : Fin p.levels.length) < j := Fin.lt_def.2 (Nat.pos_of_ne_zero hj)
    have := hpw.rel_get_of_lt hlt
    simp only [List.get_eq_getElem] at this
    rw [← hz0]
    exact this
  unfold GRID0.Trial.rawField
  rw [Finset.sum_eq_single (⟨0, hL⟩ : Fin p.levels.length)]
  · simp [hz0]
  · intro j _ hj
    have hj0 : j.val ≠ 0 := fun h ↦ hj (Fin.ext h)
    have hgt := hpos j hj0
    simp only [not_le.mpr hgt, ↓reduceIte]
  · intro h
    exact absurd (Finset.mem_univ _) h

theorem main : SpinGlass.BP.GK.PathRawBlocks := by
  intro V _ p hp
  obtain ⟨-, hfeas, hgrid⟩ := hp
  obtain ⟨h0, -, hpw, -⟩ := hgrid
  obtain ⟨hM, -, hγ⟩ := hfeas
  have hne : p.levels ≠ [] := by
    intro h
    rw [h] at h0
    simp at h0
  have hL : 0 < p.levels.length := List.length_pos_iff.mpr hne
  have hR := measurePreserving_piCongrLeft (fun _ : (Bond V ⊕ V) ⊕ (Fin (p.levels.length - 1) × V) ↦
    SpinGlass.standardNormal) (splitNoise V p.levels.length hL)
  have hS := measurePreserving_sumPiEquivProdPi (fun _ : (Bond V ⊕ V) ⊕ (Fin (p.levels.length - 1) × V) ↦
    SpinGlass.standardNormal)
  have hSc := standardGaussianScale_preserving (I := Bond V ⊕ V)
    (fun i ↦ i.elim p.variances.1 (fun _ ↦ p.variances.2.2)) (by
      intro i
      rcases i with e | x
      exacts [hM e, hγ])
  have hC := curry_measurePreserving (ι := Fin (p.levels.length - 1)) (κ := V)
    SpinGlass.standardNormal
  have hP := measurePreserving_prodMap hSc hC
  have hcomp := hP.comp (hS.comp hR)
  convert hcomp using 1
  · funext z
    apply Prod.ext
    · funext i
      rcases i with e | i
      · rfl
      · show p.rawField z 0 i = _
        rw [rawField_zero p hL h0 hpw z i]
        rfl
    · funext j i
      rfl
  · rfl
  · rfl

end

end

end SpinGlass.W.GK036
