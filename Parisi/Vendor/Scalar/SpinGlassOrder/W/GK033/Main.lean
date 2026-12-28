-- Modified for this formalization. See THIRD_PARTY_NOTICES.md.
module

/- SPDX-License-Identifier: Apache-2.0 -/

public import Parisi.Vendor.Scalar.SpinGlassOrder.BP.GK.Statements

@[expose] public section

set_option autoImplicit false

namespace SpinGlass.W.GK033

open SpinGlass.BP SpinGlass.BP.GK SpinGlass.BP.GRID0 MeasureTheory Set
open scoped ContDiff Classical Pointwise

noncomputable section

section Affine

variable {G E F : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem uniqueDiffOn_translate_preimage (v : E) (t : Set E) (ht : UniqueDiffOn ℝ t) :
    UniqueDiffOn ℝ ((fun y ↦ v + y) ⁻¹' t) := by
  have heq : (fun y ↦ v + y) ⁻¹' t = (fun y ↦ -v + y) '' t := by
    rw [Set.image_add_left, neg_neg]
  rw [heq]
  refine UniqueDiffOn.image (f' := fun _ ↦ ContinuousLinearMap.id ℝ E) ht
    (fun x _ ↦ ?_) (fun _ _ ↦ denseRange_id)
  exact ((hasFDerivAt_id x).const_add (-v)).hasFDerivWithinAt

omit [NormedSpace ℝ E] in
theorem vadd_translate_preimage (v : E) (t : Set E) :
    v +ᵥ ((fun y ↦ v + y) ⁻¹' t) = t := by
  ext y
  constructor
  · rintro ⟨w, hw, rfl⟩
    simpa [vadd_eq_add] using hw
  · intro hy
    exact ⟨y - v, by simpa [vadd_eq_add] using hy, by simp [vadd_eq_add]⟩

theorem affine_pullback (g : E → F) (t : Set E) (ht : UniqueDiffOn ℝ t)
    (hg : ContDiffOn ℝ ∞ g t) (L : G →L[ℝ] E) (v : E) (D : Set G) (hD : UniqueDiffOn ℝ D)
    (hP : UniqueDiffOn ℝ (L ⁻¹' ((fun y ↦ v + y) ⁻¹' t))) (hDP : ∀ z ∈ D, v + L z ∈ t) :
    ContDiffOn ℝ ∞ (fun z ↦ g (v + L z)) D ∧
      ∀ n : ℕ, ∀ z ∈ D, ‖iteratedFDerivWithin ℝ n (fun z ↦ g (v + L z)) D z‖ ≤
        ‖iteratedFDerivWithin ℝ n g t (v + L z)‖ * ‖L‖ ^ n := by
  have hS : UniqueDiffOn ℝ ((fun y ↦ v + y) ⁻¹' t) := uniqueDiffOn_translate_preimage v t ht
  have hfS : ContDiffOn ℝ ∞ (fun y ↦ g (v + y)) ((fun y ↦ v + y) ⁻¹' t) := by
    refine hg.comp (contDiff_const.add contDiff_id).contDiffOn ?_
    intro y hy
    exact hy
  have hvS := vadd_translate_preimage v t
  have hPc : ContDiffOn ℝ ∞ (fun z ↦ g (v + L z)) (L ⁻¹' ((fun y ↦ v + y) ⁻¹' t)) :=
    hfS.comp_continuousLinearMap L
  have hDsub : D ⊆ L ⁻¹' ((fun y ↦ v + y) ⁻¹' t) := fun z hz ↦ hDP z hz
  have hbound_P : ∀ n : ℕ, ∀ z ∈ L ⁻¹' ((fun y ↦ v + y) ⁻¹' t),
      iteratedFDerivWithin ℝ n (fun z ↦ g (v + L z)) (L ⁻¹' ((fun y ↦ v + y) ⁻¹' t)) z =
        (iteratedFDerivWithin ℝ n g t (v + L z)).compContinuousLinearMap (fun _ ↦ L) := by
    intro n z hz
    have hle : ((n : ℕ) : WithTop ℕ∞) ≤ ∞ := by exact_mod_cast le_top
    have h1 := ContinuousLinearMap.iteratedFDerivWithin_comp_right (𝕜 := ℝ) L hfS hS hP hz hle
    have h2 := iteratedFDerivWithin_comp_add_left (𝕜 := ℝ) (f := g) (s := (fun y ↦ v + y) ⁻¹' t)
      n v (L z)
    rw [hvS] at h2
    exact h1.trans (by rw [h2])
  refine ⟨hPc.mono hDsub, fun n z hz => ?_⟩
  have hle : ((n : ℕ) : WithTop ℕ∞) ≤ ∞ := by exact_mod_cast le_top
  rw [iteratedFDerivWithin_subset hDsub hD hP (hPc.of_le hle) hz, hbound_P n z (hDsub hz)]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  simp [Finset.prod_const]

end Affine

section Cumulative

theorem cumulative_mem (ν : OrderParameter) (q : ℝ) : cumulative ν q ∈ Icc (0 : ℝ) 1 := by
  refine ⟨ENNReal.toReal_nonneg, ?_⟩
  unfold cumulative
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by rw [ENNReal.ofReal_one]; exact prob_le_one)

theorem cumulative_mix (ν η : OrderParameter) {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) 1) (q : ℝ) :
    cumulative (GRID0.mix ν η θ) q = (1 - θ) * cumulative ν q + θ * cumulative η q := by
  have hcoe : ((GRID0.mix ν η θ : OrderParameter) : Measure (Icc (0 : ℝ) 1)) =
      ENNReal.ofReal (1 - θ) • (ν : Measure (Icc (0 : ℝ) 1)) +
        ENNReal.ofReal θ • (η : Measure (Icc (0 : ℝ) 1)) := by
    unfold GRID0.mix
    simp only [hθ, ↓reduceDIte]
    rfl
  unfold cumulative
  rw [hcoe, Measure.add_apply, Measure.smul_apply, Measure.smul_apply, smul_eq_mul, smul_eq_mul,
    ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _))
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)),
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (sub_nonneg.2 hθ.2),
    ENNReal.toReal_ofReal hθ.1]

end Cumulative

section Maps

variable (V : Type) [Fintype V]

def reassocCLM : (ℝ × (Bond V → ℝ)) × (V → ℝ) →L[ℝ] ℝ × ((Bond V → ℝ) × (V → ℝ)) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun z ↦ (z.1.1, (z.1.2, z.2))
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

def affineMapCLM (c α β : ℝ) :
    (ℝ × ℝ × ((Bond V → ℝ) × (V → ℝ))) →L[ℝ]
      (ℝ × ℝ × ((ℝ × (Bond V → ℝ)) × (V → ℝ))) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun z ↦ (-c * z.1, (β - α) * z.2.1, ((z.2.1, z.2.2.1), z.2.2.2))
      map_add' := by
        intro a b
        ext <;> simp <;> ring
      map_smul' := by
        intro m a
        ext <;> simp <;> ring }

end Maps

section Main

def Fmix {V : Type} [Fintype V] (p : GRID0.Trial V) (η : OrderParameter) (u : ℝ) :
    (ℝ × (Bond V → ℝ)) × (V → ℝ) → ℝ :=
  fun z ↦ finiteGridValue z.1.2 p.variances.2.1 (GRID0.mix p.law η z.1.1) (u :: p.tailAt u) z.2

def Gmix {V : Type} [Fintype V] (p : GRID0.Trial V) (η : OrderParameter) (u : ℝ) :
    ℝ × ((Bond V → ℝ) × (V → ℝ)) → ℝ :=
  fun w ↦ finiteGridValue w.2.1 p.variances.2.1 (GRID0.mix p.law η w.1) (u :: p.tailAt u) w.2.2

theorem Fmix_eq_Gmix {V : Type} [Fintype V] (p : GRID0.Trial V) (η : OrderParameter) (u : ℝ)
    (z : (ℝ × (Bond V → ℝ)) × (V → ℝ)) :
    Fmix p η u z = Gmix p η u (reassocCLM V z) := rfl

def heatTiltOfPair {V : Type} [Fintype V] (p : GRID0.Trial V) (η : OrderParameter) (u : ℝ) :
    ℝ × ℝ × (ℝ × (Bond V → ℝ)) × (V → ℝ) → ℝ :=
  fun w ↦ heatTilt w.2.1 w.1 (fun x ↦ Fmix p η u (w.2.2.1, x)) w.2.2.2

def affineV {V : Type} [Fintype V] (p : GRID0.Trial V) (l u : ℝ) :
    ℝ × ℝ × ((ℝ × (Bond V → ℝ)) × (V → ℝ)) :=
  (p.variances.2.1 * u, cumulative p.law l, ((0 : ℝ), (0 : Bond V → ℝ)), (0 : V → ℝ))

def heatDomain {V : Type} [Fintype V] (p : GRID0.Trial V) :
    Set (ℝ × ℝ × (ℝ × (Bond V → ℝ)) × (V → ℝ)) :=
  Icc (0 : ℝ) (p.variances.2.1 + 1) ×ˢ
    (Icc (0 : ℝ) 1 ×ˢ ((Icc (0 : ℝ) 1 ×ˢ (univ : Set (Bond V → ℝ))) ×ˢ (univ : Set (V → ℝ))))

theorem main : SpinGlass.BP.GK.CellMixedSmooth := by
  intro hH V _ p hp hmix η _hη l u hcell hθcell
  obtain ⟨hl0, hlu, hu1, -⟩ := hcell
  obtain ⟨-, hF, hG⟩ := hp
  have hc : 0 ≤ p.variances.2.1 := hF.2.1
  have hlevu : (u :: p.tailAt u).Pairwise (· ≤ ·) := by
    have htail : (p.tailAt u).Pairwise (· < ·) := hG.2.2.1.filter _
    refine List.pairwise_cons.2 ⟨fun b hb => ?_, htail.imp le_of_lt⟩
    simp only [Trial.tailAt, List.mem_filter, decide_eq_true_eq] at hb
    exact le_of_lt hb.2
  have hGmix : BoundedPositiveDerivativesOn (Icc (0 : ℝ) 1 ×ˢ (univ : Set ((Bond V → ℝ) × (V → ℝ))))
      (Gmix p η u) := hmix p.law η (u :: p.tailAt u) hlevu
  have hmixcum : ∀ θ ∈ Icc (0 : ℝ) 1,
      cumulative (GRID0.mix p.law η θ) l =
        cumulative p.law l + (cumulative η l - cumulative p.law l) * θ := by
    intro θ hθ
    rw [cumulative_mix p.law η hθ]
    ring

  have hT1 : UniqueDiffOn ℝ (Icc (0 : ℝ) 1 ×ˢ (univ : Set ((Bond V → ℝ) × (V → ℝ)))) :=
    uniqueDiffOn_Icc_zero_one.prod uniqueDiffOn_univ
  have hD1 : UniqueDiffOn ℝ ((Icc (0 : ℝ) 1 ×ˢ (univ : Set (Bond V → ℝ))) ×ˢ
      (univ : Set (V → ℝ))) :=
    (uniqueDiffOn_Icc_zero_one.prod uniqueDiffOn_univ).prod uniqueDiffOn_univ
  have hP1 : UniqueDiffOn ℝ (reassocCLM V ⁻¹' ((fun y ↦ (0 : ℝ × ((Bond V → ℝ) × (V → ℝ))) + y) ⁻¹'
      (Icc (0 : ℝ) 1 ×ˢ (univ : Set ((Bond V → ℝ) × (V → ℝ)))))) := by
    have heq : reassocCLM V ⁻¹' ((fun y ↦ (0 : ℝ × ((Bond V → ℝ) × (V → ℝ))) + y) ⁻¹'
        (Icc (0 : ℝ) 1 ×ˢ (univ : Set ((Bond V → ℝ) × (V → ℝ))))) =
        (Icc (0 : ℝ) 1 ×ˢ (univ : Set (Bond V → ℝ))) ×ˢ (univ : Set (V → ℝ)) := by
      ext z
      simp [reassocCLM]
    rw [heq]
    exact hD1
  have hDP1 : ∀ z ∈ (Icc (0 : ℝ) 1 ×ˢ (univ : Set (Bond V → ℝ))) ×ˢ (univ : Set (V → ℝ)),
      (0 : ℝ × ((Bond V → ℝ) × (V → ℝ))) + reassocCLM V z ∈
        (Icc (0 : ℝ) 1 ×ˢ (univ : Set ((Bond V → ℝ) × (V → ℝ)))) := by
    rintro z ⟨⟨h1, -⟩, -⟩
    rw [zero_add]
    exact ⟨h1, mem_univ _⟩
  have hPre1 := affine_pullback (Gmix p η u) (Icc (0 : ℝ) 1 ×ˢ (univ : Set ((Bond V → ℝ) × (V → ℝ))))
    hT1 hGmix.1 (reassocCLM V) 0 _ hD1 hP1 hDP1
  have hFeq1 : ∀ z, Fmix p η u z = Gmix p η u (0 + reassocCLM V z) := by
    intro z
    rw [zero_add]
    exact Fmix_eq_Gmix p η u z
  have hsF : BoundedPositiveDerivativesOn ((Icc (0 : ℝ) 1 ×ˢ (univ : Set (Bond V → ℝ))) ×ˢ
      (univ : Set (V → ℝ))) (Fmix p η u) := by
    refine ⟨hPre1.1.congr (fun z _ => hFeq1 z), fun n hn => ?_⟩
    obtain ⟨C, hC⟩ := hGmix.2 n hn
    refine ⟨C * ‖reassocCLM V‖ ^ n, fun z hz => ?_⟩
    rw [iteratedFDerivWithin_congr (f := fun z ↦ Gmix p η u (0 + reassocCLM V z))
      (f₁ := Fmix p η u) (by intro w _; exact hFeq1 w) hz n]
    refine (hPre1.2 n z hz).trans ?_
    exact mul_le_mul_of_nonneg_right (hC _ (hDP1 z hz)) (by positivity)

  have hconv : Convex ℝ (Icc (0 : ℝ) 1 ×ˢ (univ : Set (Bond V → ℝ))) :=
    (convex_Icc 0 1).prod convex_univ
  have hint : (interior (Icc (0 : ℝ) 1 ×ˢ (univ : Set (Bond V → ℝ)))).Nonempty :=
    ⟨((1 : ℝ) / 2, (0 : Bond V → ℝ)), by simp [interior_prod_eq]; norm_num⟩
  have hcpos : (0 : ℝ) < p.variances.2.1 + 1 := by linarith
  have hHT : HeatTiltRegularity (Icc (0 : ℝ) 1 ×ˢ (univ : Set (Bond V → ℝ)))
      (p.variances.2.1 + 1) (Fmix p η u) :=
    hH V (ℝ × (Bond V → ℝ)) (Icc (0 : ℝ) 1 ×ˢ (univ : Set (Bond V → ℝ))) (p.variances.2.1 + 1)
      hconv hint hcpos (Fmix p η u) hsF
  have hHTb : BoundedPositiveDerivativesOn (heatDomain p) (heatTiltOfPair p η u) := hHT
  have hT : UniqueDiffOn ℝ (heatDomain p) :=
    (uniqueDiffOn_Icc hcpos).prod (uniqueDiffOn_Icc_zero_one.prod
      ((uniqueDiffOn_Icc_zero_one.prod uniqueDiffOn_univ).prod uniqueDiffOn_univ))

  have hα := cumulative_mem p.law l
  have hβ := cumulative_mem η l
  have hcu : (0 : ℝ) ≤ p.variances.2.1 := hc
  have hIr : UniqueDiffOn ℝ {r : ℝ | p.variances.2.1 * u + -p.variances.2.1 * r ∈
      Icc (0 : ℝ) (p.variances.2.1 + 1)} := by
    rcases hc.eq_or_lt with h0 | hpos
    · have hset : {r : ℝ | p.variances.2.1 * u + -p.variances.2.1 * r ∈
          Icc (0 : ℝ) (p.variances.2.1 + 1)} = univ := by
        ext r
        simp only [mem_ofPred_eq, mem_univ, iff_true]
        rw [← h0]
        simp
      rw [hset]
      exact uniqueDiffOn_univ
    · have hq : (p.variances.2.1 + 1) / p.variances.2.1 * p.variances.2.1 =
          p.variances.2.1 + 1 := div_mul_cancel₀ _ (ne_of_gt hpos)
      have hset : {r : ℝ | p.variances.2.1 * u + -p.variances.2.1 * r ∈
          Icc (0 : ℝ) (p.variances.2.1 + 1)} =
          Icc (u - (p.variances.2.1 + 1) / p.variances.2.1) u := by
        ext r
        simp only [mem_ofPred_eq, mem_Icc]
        constructor
        · rintro ⟨h1, h2⟩
          exact ⟨by nlinarith, by nlinarith⟩
        · rintro ⟨h1, h2⟩
          exact ⟨by nlinarith, by nlinarith⟩
      rw [hset]
      exact uniqueDiffOn_Icc (by nlinarith)
  have hD2 : UniqueDiffOn ℝ (Icc l u ×ˢ (Icc (0 : ℝ) 1 ×ˢ (univ : Set ((Bond V → ℝ) × (V → ℝ))))) :=
    (uniqueDiffOn_Icc hlu).prod (uniqueDiffOn_Icc_zero_one.prod uniqueDiffOn_univ)
  have hPset : (affineMapCLM V p.variances.2.1 (cumulative p.law l) (cumulative η l)) ⁻¹'
      ((fun y ↦ affineV p l u + y) ⁻¹' heatDomain p) =
      {r : ℝ | p.variances.2.1 * u + -p.variances.2.1 * r ∈ Icc (0 : ℝ) (p.variances.2.1 + 1)} ×ˢ
        (Icc (0 : ℝ) 1 ×ˢ (univ : Set ((Bond V → ℝ) × (V → ℝ)))) := by
    ext ⟨r, θ, b, x⟩
    simp only [mem_preimage, heatDomain, mem_prod, mem_Icc, mem_univ, and_true, mem_ofPred_eq,
      affineV, affineMapCLM, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk,
      AddHom.coe_mk, Prod.mk_add_mk, zero_add]
    constructor
    · rintro ⟨h1, -, h3⟩
      exact ⟨h1, h3⟩
    · rintro ⟨h1, h3⟩
      refine ⟨h1, ⟨?_, ?_⟩, h3⟩
      · nlinarith [mul_nonneg (sub_nonneg.2 h3.2) hα.1, mul_nonneg h3.1 hβ.1]
      · nlinarith [mul_nonneg (sub_nonneg.2 h3.2) (sub_nonneg.2 hα.2),
          mul_nonneg h3.1 (sub_nonneg.2 hβ.2)]
  have hP2 : UniqueDiffOn ℝ (affineMapCLM V p.variances.2.1 (cumulative p.law l) (cumulative η l) ⁻¹'
      ((fun y ↦ affineV p l u + y) ⁻¹' heatDomain p)) := by
    rw [hPset]
    exact hIr.prod (uniqueDiffOn_Icc_zero_one.prod uniqueDiffOn_univ)
  have hDP2 : ∀ z ∈ Icc l u ×ˢ (Icc (0 : ℝ) 1 ×ˢ (univ : Set ((Bond V → ℝ) × (V → ℝ)))),
      affineV p l u + affineMapCLM V p.variances.2.1 (cumulative p.law l) (cumulative η l) z ∈
        heatDomain p := by
    rintro ⟨r, θ, b, x⟩ ⟨⟨hr1, hr2⟩, ⟨hθ1, hθ2⟩, -⟩
    simp only [heatDomain, affineV, affineMapCLM, LinearMap.coe_toContinuousLinearMap',
      LinearMap.coe_mk, AddHom.coe_mk, Prod.mk_add_mk, zero_add, mem_prod, mem_Icc, mem_univ,
      and_true]
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨hθ1, hθ2⟩⟩
    · nlinarith [mul_nonneg hcu (sub_nonneg.2 hr2)]
    · nlinarith [mul_le_mul_of_nonneg_left (show u - r ≤ 1 by linarith) hcu]
    · nlinarith [mul_nonneg (sub_nonneg.2 hθ2) hα.1, mul_nonneg hθ1 hβ.1]
    · nlinarith [mul_nonneg (sub_nonneg.2 hθ2) (sub_nonneg.2 hα.2),
        mul_nonneg hθ1 (sub_nonneg.2 hβ.2)]
  have hpull := affine_pullback (heatTiltOfPair p η u) (heatDomain p) hT hHTb.1
    (affineMapCLM V p.variances.2.1 (cumulative p.law l) (cumulative η l)) (affineV p l u)
    (Icc l u ×ˢ (Icc (0 : ℝ) 1 ×ˢ (univ : Set ((Bond V → ℝ) × (V → ℝ))))) hD2 hP2 hDP2
  have hΨ : ∀ z ∈ (Icc l u ×ˢ (Icc (0 : ℝ) 1 ×ˢ (univ : Set ((Bond V → ℝ) × (V → ℝ))))),
      ({p with law := GRID0.mix p.law η z.2.1} : GRID0.Trial V).potential z.2.2.1 z.1 z.2.2.2 =
        heatTiltOfPair p η u (affineV p l u +
          affineMapCLM V p.variances.2.1 (cumulative p.law l) (cumulative η l) z) := by
    rintro ⟨r, θ, b, x⟩ ⟨⟨hr1, hr2⟩, hθ, -⟩
    have hwv : affineV p l u + affineMapCLM V p.variances.2.1 (cumulative p.law l)
        (cumulative η l) (r, θ, b, x) =
        (p.variances.2.1 * (u - r), cumulative (GRID0.mix p.law η θ) l, ((θ, b), x)) := by
      rw [hmixcum θ hθ]
      simp only [affineV, affineMapCLM, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk,
        AddHom.coe_mk, Prod.mk_add_mk, zero_add, Prod.mk.injEq]
      refine ⟨by ring, ?_⟩
      simp
    rw [hwv]
    exact hθcell θ hθ r ⟨hr1, hr2⟩ b x
  unfold CellMixtureRegularity
  have hEq : EqOn (fun z : ℝ × ℝ × ((Bond V → ℝ) × (V → ℝ)) ↦
      ({p with law := GRID0.mix p.law η z.2.1} : GRID0.Trial V).potential z.2.2.1 z.1 z.2.2.2)
      (fun z ↦ heatTiltOfPair p η u (affineV p l u +
        affineMapCLM V p.variances.2.1 (cumulative p.law l) (cumulative η l) z))
      (Icc l u ×ˢ (Icc (0 : ℝ) 1 ×ˢ (univ : Set ((Bond V → ℝ) × (V → ℝ))))) := by
    intro z hz
    exact hΨ z hz
  refine ⟨hpull.1.congr (fun z hz => hΨ z hz), ?_⟩
  intro n hn
  obtain ⟨C, hC⟩ := hHTb.2 n hn
  refine ⟨C * ‖affineMapCLM V p.variances.2.1 (cumulative p.law l) (cumulative η l)‖ ^ n,
    fun z hz => ?_⟩
  rw [iteratedFDerivWithin_congr hEq hz n]
  refine (hpull.2 n z hz).trans ?_
  exact mul_le_mul_of_nonneg_right (hC _ (hDP2 z hz)) (by positivity)

end Main

end

end SpinGlass.W.GK033
