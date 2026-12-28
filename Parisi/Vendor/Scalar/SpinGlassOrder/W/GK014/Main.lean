-- Modified for this formalization. See THIRD_PARTY_NOTICES.md.
module

/- SPDX-License-Identifier: Apache-2.0 -/

public import Parisi.Vendor.Scalar.SpinGlassOrder.W.GK014.Taylor

@[expose] public section

namespace SpinGlass.W.GK014

open Filter MeasureTheory Set SpinGlass.BP.GK
open scoped ContDiff Topology Pointwise

def clamp01 (t : ℝ) : ℝ := max 0 (min t 1)

theorem clamp01_mem (t : ℝ) : clamp01 t ∈ Icc (0 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩

theorem clamp01_eq {t : ℝ} (h : t ∈ Icc (0 : ℝ) 1) : clamp01 t = t := by
  unfold clamp01
  rw [min_eq_left h.2, max_eq_right h.1]

theorem continuous_clamp01 : Continuous clamp01 := by
  unfold clamp01
  fun_prop

def thetaSet {E V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (K : Set E) :
    Set (ℝ × ℝ × E × (V → ℝ)) :=
  Icc (0 : ℝ) 1 ×ˢ (Icc (0 : ℝ) 1 ×ˢ (K ×ˢ (univ : Set (V → ℝ))))

def jointSet {E V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (K : Set E) (R : ℝ) :
    Set (ℝ × (ℝ × ℝ × E × (V → ℝ))) :=
  Icc (0 : ℝ) R ×ˢ thetaSet (V := V) K

def P0Set {E V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (K : Set E) (R : ℝ) :
    Set (ℝ × ℝ × E × (V → ℝ)) :=
  Icc (0 : ℝ) R ×ˢ (Icc (0 : ℝ) 1 ×ˢ (K ×ˢ (univ : Set (V → ℝ))))

noncomputable def tiltW {E V : Type} (F : E × (V → ℝ) → ℝ) :
    (ℝ × ℝ × E × (V → ℝ)) × (V → ℝ) → ℝ :=
  fun z ↦ Real.exp (z.1.1 * z.1.2.1 * centeredDifference F z.1.2.2.1 z.1.2.2.2 z.2)

noncomputable def tiltGW {E V : Type} (F : E × (V → ℝ) → ℝ) :
    (ℝ × ℝ × E × (V → ℝ)) × (V → ℝ) → ℝ :=
  fun z ↦ centeredDifference F z.1.2.2.1 z.1.2.2.2 z.2 * tiltW F z

def insLin (E V : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    (ℝ × ℝ × E × (V → ℝ)) →L[ℝ] (ℝ × (ℝ × ℝ × E × (V → ℝ))) :=
  (ContinuousLinearMap.fst ℝ ℝ (ℝ × E × (V → ℝ))).prod
    ((0 : (ℝ × ℝ × E × (V → ℝ)) →L[ℝ] ℝ).prod
      (ContinuousLinearMap.snd ℝ ℝ (ℝ × E × (V → ℝ))))

def insCst (E V : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (t : ℝ) : ℝ × (ℝ × ℝ × E × (V → ℝ)) :=
  (0, (t, 0))

theorem insCst_add_insLin {E V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (t : ℝ)
    (p : ℝ × ℝ × E × (V → ℝ)) :
    insCst E V t + insLin E V p = (p.1, (t, p.2)) := by
  simp [insCst, insLin]

theorem mem_jointSet_of_P0 {E V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {K : Set E}
    {R : ℝ} {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) {p : ℝ × ℝ × E × (V → ℝ)}
    (hp : p ∈ P0Set (V := V) K R) :
    insCst E V t + insLin E V p ∈ jointSet (V := V) K R := by
  rw [insCst_add_insLin]
  obtain ⟨h1, h2, h3⟩ := hp
  exact ⟨h1, ht, h2, h3⟩

theorem mem_P0_iff_joint {E V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {K : Set E}
    {R : ℝ} {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (p : ℝ × ℝ × E × (V → ℝ)) :
    p ∈ P0Set (V := V) K R ↔ insCst E V t + insLin E V p ∈ jointSet (V := V) K R := by
  constructor
  · intro hp
    exact mem_jointSet_of_P0 ht hp
  · intro h
    rw [insCst_add_insLin] at h
    obtain ⟨h1, -, h2, h3⟩ := h
    exact ⟨h1, h2, h3⟩

theorem convex_P0 {E V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {K : Set E} (hK : Convex ℝ K) (R : ℝ) :
    Convex ℝ (P0Set (V := V) K R) :=
  (convex_Icc 0 R).prod ((convex_Icc 0 1).prod (hK.prod convex_univ))

theorem convex_joint {E V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {K : Set E} (hK : Convex ℝ K) (R : ℝ) :
    Convex ℝ (jointSet (V := V) K R) :=
  (convex_Icc 0 R).prod ((convex_Icc 0 1).prod ((convex_Icc 0 1).prod (hK.prod convex_univ)))

theorem interior_nonempty_P0 {E V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {K : Set E}
    (hKi : (interior K).Nonempty) {R : ℝ} (hR : 0 < R) :
    (interior (P0Set (V := V) K R)).Nonempty := by
  obtain ⟨y, hy⟩ := hKi
  refine ⟨(R / 2, 1 / 2, y, 0), ?_⟩
  unfold P0Set
  rw [interior_prod_eq, interior_Icc, interior_prod_eq, interior_Icc, interior_prod_eq,
    interior_univ]
  exact ⟨⟨by linarith, by linarith⟩, ⟨by norm_num, by norm_num⟩, hy, Set.mem_univ _⟩

theorem interior_nonempty_joint {E V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {K : Set E}
    (hKi : (interior K).Nonempty) {R : ℝ} (hR : 0 < R) :
    (interior (jointSet (V := V) K R)).Nonempty := by
  obtain ⟨y, hy⟩ := hKi
  refine ⟨(R / 2, 1 / 2, 1 / 2, y, 0), ?_⟩
  unfold jointSet thetaSet
  rw [interior_prod_eq, interior_Icc, interior_prod_eq, interior_Icc, interior_prod_eq,
    interior_Icc, interior_prod_eq, interior_univ]
  exact ⟨⟨by linarith, by linarith⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩,
    hy, Set.mem_univ _⟩

theorem interior_nonempty_theta {E V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {K : Set E}
    (hKi : (interior K).Nonempty) :
    (interior (thetaSet (V := V) K)).Nonempty := by
  obtain ⟨y, hy⟩ := hKi
  refine ⟨(1 / 2, 1 / 2, y, 0), ?_⟩
  unfold thetaSet
  rw [interior_prod_eq, interior_Icc, interior_prod_eq, interior_Icc, interior_prod_eq,
    interior_univ]
  exact ⟨by norm_num, by norm_num, hy, Set.mem_univ _⟩

theorem convex_theta {E V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {K : Set E} (hK : Convex ℝ K) :
    Convex ℝ (thetaSet (V := V) K) :=
  (convex_Icc 0 1).prod ((convex_Icc 0 1).prod (hK.prod convex_univ))

noncomputable def quotFn {E V : Type} [Fintype V] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : E × (V → ℝ) → ℝ) (z : ℝ × (ℝ × ℝ × E × (V → ℝ))) : ℝ :=
  heatAverage (tiltGW F) z / heatAverage (tiltW F) z

noncomputable def tiltIntegrand {E V : Type} [Fintype V] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : E × (V → ℝ) → ℝ) (p : ℝ × ℝ × E × (V → ℝ)) (t : ℝ) : ℝ :=
  quotFn F (insCst E V (clamp01 t) + insLin E V p)

theorem tiltIntegrand_eq_of_mem {E V : Type} [Fintype V] [NormedAddCommGroup E] [NormedSpace ℝ E] (F : E × (V → ℝ) → ℝ) (p : ℝ × ℝ × E × (V → ℝ)) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) :
    tiltIntegrand F p t = quotFn F (p.1, (t, p.2)) := by
  unfold tiltIntegrand
  rw [clamp01_eq ht, insCst_add_insLin]

noncomputable def inputProj (E V : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    (ℝ × ℝ × E × (V → ℝ)) →L[ℝ] (E × (V → ℝ)) :=
  (ContinuousLinearMap.snd ℝ ℝ (E × (V → ℝ))).comp
    (ContinuousLinearMap.snd ℝ ℝ (ℝ × E × (V → ℝ)))

theorem interior_nonempty_T {E V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {K : Set E}
    (hKi : (interior K).Nonempty) :
    (interior (univ ×ˢ (univ ×ˢ (K ×ˢ (univ : Set (V → ℝ)))) :
      Set (ℝ × ℝ × E × (V → ℝ)))).Nonempty := by
  obtain ⟨y, hy⟩ := hKi
  refine ⟨(0, 0, y, 0), ?_⟩
  rw [interior_prod_eq, interior_univ, interior_prod_eq, interior_univ, interior_prod_eq,
    interior_univ]
  exact ⟨Set.mem_univ _, Set.mem_univ _, hy, Set.mem_univ _⟩

theorem main : SpinGlass.BP.GK.HeatTiltSmooth := by
  intro hGEM hRID hRTT hPD hFJC hHAS hHAM hCMG hCTI hHGD V E _ _ _ _ K R hK hKi hR F hF
  obtain ⟨hFc, hFb⟩ := hF
  have hFBPD : BoundedPositiveDerivativesOn (K ×ˢ (univ : Set (V → ℝ))) F := ⟨hFc, hFb⟩
  obtain ⟨C1, hC1⟩ := hFb 1 one_pos
  obtain ⟨L, hL⟩ := lipschitz_slice K hK hKi F hFc C1 hC1
  obtain ⟨δ, hδ, hδF⟩ := hCTI hGEM V L R hR.le
  have hΘc : Convex ℝ (thetaSet (V := V) K) := convex_theta hK
  have hΘi : (interior (thetaSet (V := V) K)).Nonempty := interior_nonempty_theta hKi
  obtain ⟨hWj, hGWj⟩ := hCMG V E K hK hKi F hFBPD
  obtain ⟨hDsm, hDB⟩ := hHAM hFJC hHAS hGEM hRID hPD hHGD V (ℝ × ℝ × E × (V → ℝ))
    (thetaSet (V := V) K) R hΘc hΘi hR (tiltW F) hWj
  obtain ⟨hNsm, hNB⟩ := hHAM hFJC hHAS hGEM hRID hPD hHGD V (ℝ × ℝ × E × (V → ℝ))
    (thetaSet (V := V) K) R hΘc hΘi hR (tiltGW F) hGWj
  have hJU : UniqueDiffOn ℝ (jointSet (V := V) K R) :=
    uniqueDiffOn_convex (convex_joint hK R) (interior_nonempty_joint hKi hR)
  have hJi : (interior (jointSet (V := V) K R)).Nonempty := interior_nonempty_joint hKi hR
  have hDge : ∀ z ∈ jointSet (V := V) K R, δ ≤ heatAverage (tiltW F) z := by
    intro z hz
    obtain ⟨hρ, ht, ha, he, -⟩ := hz
    exact (hδF (fun x ↦ F (z.2.2.2.1, x)) (hL _ he) z.1 hρ z.2.2.1 ha z.2.2.2.2).1 z.2.1 ht
  obtain ⟨hQsm, hQB⟩ := bndD_div hJU hNsm hDsm hNB hDB hδ hDge
  have hP0c : Convex ℝ (P0Set (V := V) K R) := convex_P0 hK R
  have hP0U : UniqueDiffOn ℝ (P0Set (V := V) K R) :=
    uniqueDiffOn_convex hP0c (interior_nonempty_P0 hKi hR)

  have hsmooth : ∀ t : ℝ, ContDiffOn ℝ ∞ (fun y ↦ tiltIntegrand F y t) (P0Set (V := V) K R) := by
    intro t
    have hmap : MapsTo (fun y ↦ insCst E V (clamp01 t) + insLin E V y)
        (P0Set (V := V) K R) (jointSet (V := V) K R) :=
      fun y hy ↦ mem_jointSet_of_P0 (clamp01_mem t) hy
    exact hQsm.comp ((contDiff_const.add (insLin E V).contDiff).contDiffOn) hmap
  have hC : ∀ n : ℕ, ∃ C : ℝ, ∀ t : ℝ, ∀ x ∈ P0Set (V := V) K R,
      ‖iteratedFDerivWithin ℝ n (fun y ↦ tiltIntegrand F y t) (P0Set (V := V) K R) x‖ ≤ C := by
    intro n
    obtain ⟨Cq, hCq⟩ := hQB n
    refine ⟨Cq * ‖insLin E V‖ ^ n, fun t x hx ↦ ?_⟩
    have hT := norm_iteratedFDerivWithin_affine_comp_le (convex_joint hK R) hJi hQsm
      (insCst E V (clamp01 t)) (insLin E V) (fun p ↦ mem_P0_iff_joint (clamp01_mem t) p) hP0U n hx
    have hmem := mem_jointSet_of_P0 (clamp01_mem t) hx
    exact hT.trans (mul_le_mul_of_nonneg_right (hCq _ hmem) (by positivity))
  have hmeas : ∀ n : ℕ, ∀ x ∈ P0Set (V := V) K R,
      AEStronglyMeasurable (fun t ↦ iteratedFDerivWithin ℝ n (fun y ↦ tiltIntegrand F y t)
        (P0Set (V := V) K R) x) (volume.restrict (Icc (0 : ℝ) 1)) := by
    intro n x hx
    have hfun : (fun t ↦ iteratedFDerivWithin ℝ n (fun y ↦ tiltIntegrand F y t)
        (P0Set (V := V) K R) x) = fun t ↦
          (iteratedFDerivWithin ℝ n (quotFn F) (jointSet (V := V) K R)
            (insCst E V (clamp01 t) + insLin E V x)).compContinuousLinearMap
              (fun _ ↦ insLin E V) := by
      funext t
      exact iteratedFDerivWithin_affine_comp (convex_joint hK R) hJi hQsm
        (insCst E V (clamp01 t)) (insLin E V) (fun p ↦ mem_P0_iff_joint (clamp01_mem t) p)
        hP0U n hx
    rw [hfun]
    refine Continuous.aestronglyMeasurable ?_
    exact continuous_iteratedFDerivWithin_comp_slice hQsm hJU n
      (g := fun t ↦ insCst E V (clamp01 t) + insLin E V x)
      ((continuous_const.prodMk (continuous_clamp01.prodMk continuous_const)).add continuous_const)
      (fun t ↦ mem_jointSet_of_P0 (clamp01_mem t) hx) (insLin E V)
  obtain ⟨hIsm, hIB⟩ := contDiffOn_integral_of_taylor hRID hRTT
    (volume.restrict (Icc (0 : ℝ) 1)) hP0c hP0U (tiltIntegrand F) hsmooth hC hmeas

  have hT'U : UniqueDiffOn ℝ (univ ×ˢ (univ ×ˢ (K ×ˢ (univ : Set (V → ℝ)))) :
      Set (ℝ × ℝ × E × (V → ℝ))) :=
    uniqueDiffOn_convex (convex_univ.prod (convex_univ.prod (hK.prod convex_univ)))
      (interior_nonempty_T hKi)
  have hTeq : ∀ p : ℝ × ℝ × E × (V → ℝ), p ∈ (univ ×ˢ (univ ×ˢ (K ×ˢ (univ : Set (V → ℝ))))) ↔
      (0 : E × (V → ℝ)) + inputProj E V p ∈ K ×ˢ (univ : Set (V → ℝ)) := by
    intro p
    simp [inputProj]
  have hsubT : P0Set (V := V) K R ⊆ (univ ×ˢ (univ ×ˢ (K ×ˢ (univ : Set (V → ℝ)))) :
      Set (ℝ × ℝ × E × (V → ℝ))) :=
    fun p hp ↦ ⟨mem_univ _, mem_univ _, hp.2.2⟩
  have hFT : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ × E × (V → ℝ) ↦ F (0 + inputProj E V p))
      (univ ×ˢ (univ ×ˢ (K ×ˢ (univ : Set (V → ℝ))))) :=
    hFc.comp ((contDiff_const.add (inputProj E V).contDiff).contDiffOn)
      (fun p hp ↦ (hTeq p).1 hp)
  have hFpart_cd : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ × E × (V → ℝ) ↦ F (0 + inputProj E V p))
      (P0Set (V := V) K R) := hFT.mono hsubT
  have hFpart_bnd : ∀ n : ℕ, 0 < n → ∃ C : ℝ, ∀ x ∈ P0Set (V := V) K R,
      ‖iteratedFDerivWithin ℝ n (fun p : ℝ × ℝ × E × (V → ℝ) ↦ F (0 + inputProj E V p))
        (P0Set (V := V) K R) x‖ ≤ C := by
    intro n hn
    obtain ⟨Cf, hCf⟩ := hFb n hn
    refine ⟨Cf * ‖inputProj E V‖ ^ n, fun x hx ↦ ?_⟩
    have hFTn : ContDiffOn ℝ (n : WithTop ℕ∞)
        (fun p : ℝ × ℝ × E × (V → ℝ) ↦ F (0 + inputProj E V p))
        (univ ×ˢ (univ ×ˢ (K ×ˢ (univ : Set (V → ℝ))))) :=
      hFT.of_le (by exact_mod_cast le_top)
    rw [iteratedFDerivWithin_subset hsubT hP0U hT'U hFTn hx]
    have hKUi : (interior (K ×ˢ (univ : Set (V → ℝ)))).Nonempty := by
      rw [interior_prod_eq, interior_univ]
      exact hKi.prod univ_nonempty
    have hT := norm_iteratedFDerivWithin_affine_comp_le (hK.prod convex_univ) hKUi hFc
      (0 : E × (V → ℝ)) (inputProj E V) hTeq hT'U n (hsubT hx)
    have hmem : (0 : E × (V → ℝ)) + inputProj E V x ∈ K ×ˢ (univ : Set (V → ℝ)) :=
      (hTeq x).1 (hsubT hx)
    exact hT.trans (mul_le_mul_of_nonneg_right (hCf _ hmem) (by positivity))
  have hG_cd : ContDiffOn ℝ ∞
      (fun p ↦ F (0 + inputProj E V p) + ∫ t, tiltIntegrand F p t ∂(volume.restrict (Icc (0 : ℝ) 1)))
      (P0Set (V := V) K R) :=
    hFpart_cd.add hIsm
  have hG_bnd : ∀ n : ℕ, 0 < n → ∃ C : ℝ, ∀ x ∈ P0Set (V := V) K R,
      ‖iteratedFDerivWithin ℝ n (fun p ↦ F (0 + inputProj E V p) +
        ∫ t, tiltIntegrand F p t ∂(volume.restrict (Icc (0 : ℝ) 1))) (P0Set (V := V) K R) x‖ ≤ C := by
    intro n hn
    obtain ⟨CF, hCF⟩ := hFpart_bnd n hn
    obtain ⟨CI, hCI⟩ := hIB n
    refine ⟨CF + CI, fun x hx ↦ ?_⟩
    refine (norm_iteratedFDerivWithin_add_le_sum hP0U hFpart_cd hIsm hx n).trans ?_
    exact add_le_add (hCF x hx) (hCI x hx)
  have hEq : EqOn
      (fun z : ℝ × ℝ × E × (V → ℝ) ↦ heatTilt z.2.1 z.1 (fun x ↦ F (z.2.2.1, x)) z.2.2.2)
      (fun p ↦ F (0 + inputProj E V p) +
        ∫ t, tiltIntegrand F p t ∂(volume.restrict (Icc (0 : ℝ) 1)))
      (P0Set (V := V) K R) := by
    rintro z hz
    obtain ⟨hρ, ha, he, -⟩ := hz
    have hid := (hδF (fun x ↦ F (z.2.2.1, x)) (hL _ he) z.1 hρ z.2.1 ha z.2.2.2).2.2
    refine hid.trans ?_
    congr 1
    · simp [inputProj]
    · apply setIntegral_congr_fun measurableSet_Icc
      intro t ht
      rw [tiltIntegrand_eq_of_mem F z ht]
      rfl
  show BoundedPositiveDerivativesOn (P0Set (V := V) K R)
    (fun z : ℝ × ℝ × E × (V → ℝ) ↦ heatTilt z.2.1 z.1 (fun x ↦ F (z.2.2.1, x)) z.2.2.2)
  unfold BoundedPositiveDerivativesOn
  refine ⟨hG_cd.congr (fun z hz ↦ hEq hz), fun n hn ↦ ?_⟩
  obtain ⟨C, hC'⟩ := hG_bnd n hn
  exact ⟨C, fun x hx ↦ by rw [iteratedFDerivWithin_congr hEq hx n]; exact hC' x hx⟩

end SpinGlass.W.GK014
