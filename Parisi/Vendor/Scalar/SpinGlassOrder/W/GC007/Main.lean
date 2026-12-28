-- Modified for this formalization. See THIRD_PARTY_NOTICES.md.
module

/- SPDX-License-Identifier: Apache-2.0 -/

public import Parisi.Vendor.Scalar.SpinGlassOrder.BP.GC.Statements

@[expose] public section

set_option autoImplicit false

namespace SpinGlass.W.GC007

open SpinGlass.BP.GC SpinGlass.BP.GRID0 MeasureTheory Set
open scoped ContDiff Pointwise Classical

noncomputable section

abbrev kernelDomain (V : Type) (l u : ℝ) :
    Set (ℝ × ℝ × ((Bond V → ℝ) × (V → ℝ))) :=
  Icc l u ×ˢ (Icc (0 : ℝ) 1 ×ˢ univ)

abbrev cellDomain (V : Type) (l u : ℝ) : Set (ℝ × (V → ℝ)) :=
  Icc l u ×ˢ univ

def cellEmbedding (V : Type) [Fintype V] :
    (ℝ × (V → ℝ)) →L[ℝ] (ℝ × ℝ × ((Bond V → ℝ) × (V → ℝ))) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun z ↦ (z.1, (0 : ℝ), ((0 : Bond V → ℝ), z.2))
      map_add' := fun a b ↦ by simp
      map_smul' := fun c a ↦ by simp }

theorem cellEmbedding_apply (V : Type) [Fintype V] (z : ℝ × (V → ℝ)) :
    cellEmbedding V z = (z.1, (0 : ℝ), ((0 : Bond V → ℝ), z.2)) := by
  simp [cellEmbedding]

theorem cellEmbedding_norm_le (V : Type) [Fintype V] : ‖cellEmbedding V‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z ↦ ?_
  rw [one_mul, cellEmbedding_apply, Prod.norm_def, Prod.norm_def]
  simp [Prod.norm_def, norm_nonneg]

theorem cellEmbedding_mem_iff (V : Type) [Fintype V] (l u : ℝ) (z : ℝ × (V → ℝ)) :
    cellEmbedding V z ∈ kernelDomain V l u ↔ z ∈ cellDomain V l u := by
  simp [cellEmbedding_apply, kernelDomain, cellDomain]

def bondShift {V : Type} (b : Bond V → ℝ) : ℝ × ℝ × ((Bond V → ℝ) × (V → ℝ)) :=
  (0, 0, (b, 0))

theorem bondShift_vadd {V : Type} [Fintype V] (l u : ℝ) (b : Bond V → ℝ) :
    bondShift b +ᵥ kernelDomain V l u = kernelDomain V l u := by
  ext y
  rw [Set.mem_vadd_set]
  constructor
  · rintro ⟨w, hw, rfl⟩
    simpa [kernelDomain, bondShift, vadd_eq_add, mem_prod] using hw
  · intro hy
    refine ⟨(y.1, y.2.1, (y.2.2.1 - b, y.2.2.2)), ?_, ?_⟩
    · simpa [kernelDomain, mem_prod] using hy
    · simp [bondShift, vadd_eq_add]

theorem bondShift_mem {V : Type} [Fintype V] (l u : ℝ) (b : Bond V → ℝ)
    {y : ℝ × ℝ × ((Bond V → ℝ) × (V → ℝ))} (hy : y ∈ kernelDomain V l u) :
    bondShift b + y ∈ kernelDomain V l u := by
  have h := Set.vadd_mem_vadd_set (a := bondShift b) hy
  rwa [bondShift_vadd, vadd_eq_add] at h

theorem mix_zero (ν : OrderParameter) : SpinGlass.BP.GRID0.mix ν ν 0 = ν := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  apply ProbabilityMeasure.toMeasure_injective
  simp [SpinGlass.BP.GRID0.mix, h0]

theorem cellPotentialFacts_of_kernel {V : Type} [Fintype V] (p : Trial V) (l u : ℝ) (hl : l < u)
    (G : ℝ × ℝ × ((Bond V → ℝ) × (V → ℝ)) → ℝ)
    (hG : ∀ (r : ℝ) (b : Bond V → ℝ) (x : V → ℝ), G (r, 0, (b, x)) = p.potential b r x)
    (hsmooth : ContDiffOn ℝ ∞ G (kernelDomain V l u))
    (hbound : ∀ n : ℕ, 0 < n → ∃ C : ℝ, ∀ z ∈ kernelDomain V l u,
      ‖iteratedFDerivWithin ℝ n G (kernelDomain V l u) z‖ ≤ C) :
    CellPotentialFacts p l u := by
  have hD : UniqueDiffOn ℝ (kernelDomain V l u) :=
    (uniqueDiffOn_Icc hl).prod (uniqueDiffOn_Icc_zero_one.prod uniqueDiffOn_univ)
  have hpre : cellEmbedding V ⁻¹' kernelDomain V l u = cellDomain V l u := by
    ext z
    exact cellEmbedding_mem_iff V l u z
  have hpreD : UniqueDiffOn ℝ (cellEmbedding V ⁻¹' kernelDomain V l u) := by
    rw [hpre]
    exact (uniqueDiffOn_Icc hl).prod uniqueDiffOn_univ
  have hcomp : ∀ b : Bond V → ℝ,
      Function.uncurry (p.potential b) = (fun y ↦ G (bondShift b + y)) ∘ cellEmbedding V := by
    intro b
    funext z
    obtain ⟨r, x⟩ := z
    simp only [Function.comp_apply, Function.uncurry_apply_pair, cellEmbedding_apply, bondShift,
      Prod.mk_add_mk, zero_add, add_zero, hG]
  have hshift : ∀ b : Bond V → ℝ,
      ContDiffOn ℝ ∞ (fun y ↦ G (bondShift b + y)) (kernelDomain V l u) := by
    intro b
    refine hsmooth.comp (contDiff_const.add contDiff_id).contDiffOn ?_
    intro y hy
    exact bondShift_mem l u b hy
  have hsmooth_cell : ∀ b : Bond V → ℝ,
      ContDiffOn ℝ ∞ (Function.uncurry (p.potential b)) (cellDomain V l u) := by
    intro b
    rw [hcomp b, ← hpre]
    exact (hshift b).comp_continuousLinearMap (cellEmbedding V)
  have hbound_cell : ∀ n : ℕ, 0 < n → ∃ B : ℝ, ∀ (b : Bond V → ℝ) (z : ℝ × (V → ℝ)),
      z ∈ cellDomain V l u →
        ‖iteratedFDerivWithin ℝ n (Function.uncurry (p.potential b)) (cellDomain V l u) z‖ ≤ B := by
    intro n hn
    obtain ⟨C, hC⟩ := hbound n hn
    refine ⟨C, fun b z hz => ?_⟩
    have hzD : cellEmbedding V z ∈ kernelDomain V l u := (cellEmbedding_mem_iff V l u z).2 hz
    have hle : ((n : ℕ) : WithTop ℕ∞) ≤ ∞ := by
      exact_mod_cast le_top
    rw [hcomp b, ← hpre, ContinuousLinearMap.iteratedFDerivWithin_comp_right (cellEmbedding V)
      (hshift b) hD hpreD hzD hle]
    have key := iteratedFDerivWithin_comp_add_left (𝕜 := ℝ) (f := G) (s := kernelDomain V l u)
      n (bondShift b) (cellEmbedding V z)
    have h1 : ‖iteratedFDerivWithin ℝ n G (kernelDomain V l u)
        (bondShift b + cellEmbedding V z)‖ ≤ C :=
      hC _ (bondShift_mem l u b hzD)
    have h2 : ∏ _i : Fin n, ‖cellEmbedding V‖ ≤ 1 :=
      Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun _ _ => cellEmbedding_norm_le V)
    calc ‖(iteratedFDerivWithin ℝ n (fun y ↦ G (bondShift b + y)) (kernelDomain V l u)
            (cellEmbedding V z)).compContinuousLinearMap (fun _ ↦ cellEmbedding V)‖
        ≤ ‖iteratedFDerivWithin ℝ n (fun y ↦ G (bondShift b + y)) (kernelDomain V l u)
            (cellEmbedding V z)‖ * ∏ _i : Fin n, ‖cellEmbedding V‖ :=
          ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _
      _ = ‖iteratedFDerivWithin ℝ n G (kernelDomain V l u)
            (bondShift b + cellEmbedding V z)‖ * ∏ _i : Fin n, ‖cellEmbedding V‖ := by
          rw [key, bondShift_vadd]
      _ ≤ C * 1 :=
          mul_le_mul h1 h2 (Finset.prod_nonneg fun _ _ => norm_nonneg _) ((norm_nonneg _).trans h1)
      _ = C := mul_one C
  exact ⟨hsmooth_cell, hbound_cell⟩

theorem main : SpinGlass.BP.GC.CellPotentialSlice := by
  intro hK V _ p hp l u hcell
  have hsm := (hK.2.2 V p hp).2.2.2.2.2.2.1 p.law hp.2.2 l u hcell
  exact cellPotentialFacts_of_kernel p l u hcell.2.1
    (fun z ↦ ({p with law := SpinGlass.BP.GRID0.mix p.law p.law z.2.1} : Trial V).potential z.2.2.1 z.1 z.2.2.2)
    (fun r b x => by
      show ({p with law := SpinGlass.BP.GRID0.mix p.law p.law 0} : Trial V).potential b r x = p.potential b r x
      rw [mix_zero])
    hsm.1 (fun n hn => hsm.2 n hn)

end

end SpinGlass.W.GC007
