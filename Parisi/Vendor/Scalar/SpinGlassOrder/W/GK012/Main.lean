-- Modified for this formalization. See THIRD_PARTY_NOTICES.md.
module

/- SPDX-License-Identifier: Apache-2.0 -/

public import Parisi.Vendor.Scalar.SpinGlassOrder.BP.GK.Statements
public import Parisi.Vendor.Scalar.SpinGlassOrder.W.GK012.Jets

@[expose] public section

set_option autoImplicit false

namespace SpinGlass.W.GK012

open SpinGlass.BP.GK Set
open scoped ContDiff

abbrev PT (E V : Type) := ℝ × ℝ × E × (V → ℝ)

abbrev PSet (E V : Type) [NormedAddCommGroup E] (s : Set E) : Set (PT E V) :=
  Icc (0 : ℝ) 1 ×ˢ (Icc (0 : ℝ) 1 ×ˢ (s ×ˢ (univ : Set (V → ℝ))))

abbrev ZSet (E V : Type) [NormedAddCommGroup E] (s : Set E) :
    Set (PT E V × (V → ℝ)) :=
  PSet E V s ×ˢ (univ : Set (V → ℝ))

def coordE (E V : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype V] :
    PT E V × (V → ℝ) →L[ℝ] E :=
  (ContinuousLinearMap.fst ℝ E (V → ℝ)).comp
    ((ContinuousLinearMap.snd ℝ ℝ (E × (V → ℝ))).comp
      ((ContinuousLinearMap.snd ℝ ℝ (ℝ × E × (V → ℝ))).comp
        (ContinuousLinearMap.fst ℝ (PT E V) (V → ℝ))))

def coordX (E V : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype V] :
    PT E V × (V → ℝ) →L[ℝ] (V → ℝ) :=
  (ContinuousLinearMap.snd ℝ E (V → ℝ)).comp
    ((ContinuousLinearMap.snd ℝ ℝ (E × (V → ℝ))).comp
      ((ContinuousLinearMap.snd ℝ ℝ (ℝ × E × (V → ℝ))).comp
        (ContinuousLinearMap.fst ℝ (PT E V) (V → ℝ))))

def coordW (E V : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype V] :
    PT E V × (V → ℝ) →L[ℝ] (V → ℝ) :=
  ContinuousLinearMap.snd ℝ (PT E V) (V → ℝ)

def coordA (E V : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype V] :
    PT E V × (V → ℝ) →L[ℝ] ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ (ℝ × E × (V → ℝ))).comp
    (ContinuousLinearMap.fst ℝ (PT E V) (V → ℝ))

def coordT (E V : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype V] :
    PT E V × (V → ℝ) →L[ℝ] ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ (E × (V → ℝ))).comp
    ((ContinuousLinearMap.snd ℝ ℝ (ℝ × E × (V → ℝ))).comp
      (ContinuousLinearMap.fst ℝ (PT E V) (V → ℝ)))

def shiftPlus (E V : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype V] :
    PT E V × (V → ℝ) →L[ℝ] E × (V → ℝ) :=
  ContinuousLinearMap.prod (coordE E V) (coordX E V + coordW E V)

def shiftBase (E V : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype V] :
    PT E V × (V → ℝ) →L[ℝ] E × (V → ℝ) :=
  ContinuousLinearMap.prod (coordE E V) (coordX E V)

theorem centeredDifference_eq {E V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Fintype V] (F : E × (V → ℝ) → ℝ) (z : PT E V × (V → ℝ)) :
    centeredDifference F z.1.2.2.1 z.1.2.2.2 z.2 =
      F (shiftPlus E V z) - F (shiftBase E V z) := rfl

theorem centered_increment_zero {E V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Fintype V] (s : Set E) (hs : Convex ℝ s) (hint : (interior s).Nonempty)
    (F : E × (V → ℝ) → ℝ) (hF : BoundedPositiveDerivativesOn (s ×ˢ univ) F) :
    ∃ C1 : ℝ, 0 ≤ C1 ∧ ∀ z ∈ ZSet E V s,
      ‖F (shiftPlus E V z) - F (shiftBase E V z)‖ ≤ C1 * ‖z.2‖ := by
  obtain ⟨K1, hK1⟩ := hF.2 1 one_pos
  have hT : Convex ℝ (s ×ˢ (univ : Set (V → ℝ))) := hs.prod convex_univ
  have hTint : (interior (s ×ˢ (univ : Set (V → ℝ)))).Nonempty := by
    rw [interior_prod_eq, interior_univ]
    exact hint.prod univ_nonempty
  have hTU : UniqueDiffOn ℝ (s ×ˢ (univ : Set (V → ℝ))) := uniqueDiffOn_convex hT hTint
  refine ⟨max K1 0, le_max_right _ _, fun z hz => ?_⟩
  have hbound : ∀ y ∈ s ×ˢ (univ : Set (V → ℝ)),
      ‖fderivWithin ℝ F (s ×ˢ (univ : Set (V → ℝ))) y‖ ≤ max K1 0 := by
    intro y hy
    have h := norm_iteratedFDerivWithin_fderivWithin (𝕜 := ℝ) (f := F) (n := 0) hTU hy
    rw [norm_iteratedFDerivWithin_zero] at h
    rw [h]
    exact (hK1 y hy).trans (le_max_left _ _)
  have hdiff : DifferentiableOn ℝ F (s ×ˢ (univ : Set (V → ℝ))) :=
    hF.1.differentiableOn (by simp)
  have hmemP : shiftPlus E V z ∈ s ×ˢ (univ : Set (V → ℝ)) :=
    Set.mk_mem_prod hz.1.2.2.1 (mem_univ _)
  have hmemB : shiftBase E V z ∈ s ×ˢ (univ : Set (V → ℝ)) :=
    Set.mk_mem_prod hz.1.2.2.1 (mem_univ _)
  have hmv := Convex.norm_image_sub_le_of_norm_fderivWithin_le hdiff hbound hT hmemB hmemP
  have hyx : shiftPlus E V z - shiftBase E V z = (0, z.2) := by
    refine Prod.ext ?_ ?_
    · show coordE E V z - coordE E V z = 0
      exact sub_self _
    · show coordX E V z + coordW E V z - coordX E V z = z.2
      simp [coordW]
  have hnorm : ‖shiftPlus E V z - shiftBase E V z‖ ≤ ‖z.2‖ := by
    rw [hyx, Prod.norm_def]
    simp only [norm_zero]
    exact max_le (norm_nonneg _) le_rfl
  calc ‖F (shiftPlus E V z) - F (shiftBase E V z)‖
      ≤ max K1 0 * ‖shiftPlus E V z - shiftBase E V z‖ := hmv
    _ ≤ max K1 0 * ‖z.2‖ := mul_le_mul_of_nonneg_left hnorm (le_max_right _ _)

theorem centered_jets {E V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype V]
    (s : Set E) (hs : Convex ℝ s) (hint : (interior s).Nonempty)
    (F : E × (V → ℝ) → ℝ) (hF : BoundedPositiveDerivativesOn (s ×ˢ univ) F) :
    ExponentialJetsOn (PSet E V s)
      (fun z ↦ Real.exp (z.1.1 * z.1.2.1 * centeredDifference F z.1.2.2.1 z.1.2.2.2 z.2)) ∧
    ExponentialJetsOn (PSet E V s)
      (fun z ↦ centeredDifference F z.1.2.2.1 z.1.2.2.2 z.2 *
        Real.exp (z.1.1 * z.1.2.1 * centeredDifference F z.1.2.2.1 z.1.2.2.2 z.2)) := by
  simp only [centeredDifference_eq]
  obtain ⟨C1, hC1, hG0⟩ := centered_increment_zero s hs hint F hF
  have hT : Convex ℝ (s ×ˢ (univ : Set (V → ℝ))) := hs.prod convex_univ
  have hTint : (interior (s ×ˢ (univ : Set (V → ℝ)))).Nonempty := by
    rw [interior_prod_eq, interior_univ]
    exact hint.prod univ_nonempty
  have hPc : Convex ℝ (PSet E V s) :=
    (convex_Icc 0 1).prod ((convex_Icc 0 1).prod hT)
  have hPint : (interior (PSet E V s)).Nonempty := by
    unfold PSet
    rw [interior_prod_eq, interior_prod_eq, interior_Icc]
    exact (Set.nonempty_Ioo.mpr zero_lt_one).prod
      ((Set.nonempty_Ioo.mpr zero_lt_one).prod hTint)
  have hSc : Convex ℝ (ZSet E V s) := hPc.prod convex_univ
  have hSint : (interior (ZSet E V s)).Nonempty := by
    unfold ZSet
    rw [interior_prod_eq, interior_univ]
    exact hPint.prod univ_nonempty
  have hSU : UniqueDiffOn ℝ (ZSet E V s) := uniqueDiffOn_convex hSc hSint

  have hmemP : ∀ z ∈ ZSet E V s, shiftPlus E V z ∈ s ×ˢ (univ : Set (V → ℝ)) := fun z hz =>
    Set.mk_mem_prod hz.1.2.2.1 (mem_univ _)
  have hmemB : ∀ z ∈ ZSet E V s, shiftBase E V z ∈ s ×ˢ (univ : Set (V → ℝ)) := fun z hz =>
    Set.mk_mem_prod hz.1.2.2.1 (mem_univ _)

  have hcdP : ContDiffOn ℝ ∞ (fun z : PT E V × (V → ℝ) => F (shiftPlus E V z)) (ZSet E V s) :=
    (hF.1.comp_continuousLinearMap (shiftPlus E V)).mono (fun z hz => hmemP z hz)
  have hcdB : ContDiffOn ℝ ∞ (fun z : PT E V × (V → ℝ) => F (shiftBase E V z)) (ZSet E V s) :=
    (hF.1.comp_continuousLinearMap (shiftBase E V)).mono (fun z hz => hmemB z hz)
  have hGcd : ContDiffOn ℝ ∞
      (fun z : PT E V × (V → ℝ) => F (shiftPlus E V z) - F (shiftBase E V z)) (ZSet E V s) :=
    hcdP.sub hcdB

  have hGb : Bd (ZSet E V s) (fun z : PT E V × (V → ℝ) => 1 + ‖z.2‖)
      (fun z : PT E V × (V → ℝ) => F (shiftPlus E V z) - F (shiftBase E V z)) := by
    intro n
    cases n with
    | zero =>
      refine ⟨C1, fun z hz => ?_⟩
      rw [norm_iteratedFDerivWithin_zero]
      calc ‖F (shiftPlus E V z) - F (shiftBase E V z)‖ ≤ C1 * ‖z.2‖ := hG0 z hz
        _ ≤ C1 * (1 + ‖z.2‖) :=
          mul_le_mul_of_nonneg_left (by linarith [norm_nonneg z.2]) hC1
    | succ m =>
      obtain ⟨Kd, hKd⟩ := hF.2 (m + 1) (Nat.succ_pos m)
      have hKd' : ∀ y ∈ s ×ˢ (univ : Set (V → ℝ)),
          ‖iteratedFDerivWithin ℝ (m + 1) F (s ×ˢ univ) y‖ ≤ |Kd| :=
        fun y hy => (hKd y hy).trans (le_abs_self _)
      refine ⟨(‖shiftPlus E V‖ ^ (m + 1) + ‖shiftBase E V‖ ^ (m + 1)) * |Kd|, fun z hz => ?_⟩
      have hA := iteratedFDerivWithin_comp_clm_bound hSU hSint hT hTint hF.1
        (shiftPlus E V) (fun z hz => hmemP z hz) (m + 1) hKd' hz
      have hB := iteratedFDerivWithin_comp_clm_bound hSU hSint hT hTint hF.1
        (shiftBase E V) (fun z hz => hmemB z hz) (m + 1) hKd' hz
      have hcdP' : ContDiffOn ℝ ((m + 1 : ℕ) : WithTop ℕ∞)
          (fun z : PT E V × (V → ℝ) => F (shiftPlus E V z)) (ZSet E V s) :=
        hcdP.of_le (by simp)
      have hcdB' : ContDiffOn ℝ ((m + 1 : ℕ) : WithTop ℕ∞)
          (fun z : PT E V × (V → ℝ) => F (shiftBase E V z)) (ZSet E V s) :=
        hcdB.of_le (by simp)
      have hsplit := iteratedFDerivWithin_sub_apply (𝕜 := ℝ) (i := m + 1)
        (hcdP'.contDiffWithinAt hz) (hcdB'.contDiffWithinAt hz) hSU hz
      show ‖iteratedFDerivWithin ℝ (m + 1)
        ((fun z : PT E V × (V → ℝ) => F (shiftPlus E V z)) -
          (fun z : PT E V × (V → ℝ) => F (shiftBase E V z))) (ZSet E V s) z‖ ≤ _
      rw [hsplit]
      have hK0 : 0 ≤ (‖shiftPlus E V‖ ^ (m + 1) + ‖shiftBase E V‖ ^ (m + 1)) * |Kd| := by
        positivity
      calc ‖iteratedFDerivWithin ℝ (m + 1) (fun x ↦ F (shiftPlus E V x)) (ZSet E V s) z -
              iteratedFDerivWithin ℝ (m + 1) (fun x ↦ F (shiftBase E V x)) (ZSet E V s) z‖
          ≤ ‖iteratedFDerivWithin ℝ (m + 1) (fun x ↦ F (shiftPlus E V x)) (ZSet E V s) z‖ +
              ‖iteratedFDerivWithin ℝ (m + 1) (fun x ↦ F (shiftBase E V x)) (ZSet E V s) z‖ :=
            norm_sub_le _ _
        _ ≤ ‖shiftPlus E V‖ ^ (m + 1) * |Kd| + ‖shiftBase E V‖ ^ (m + 1) * |Kd| :=
            add_le_add hA hB
        _ = (‖shiftPlus E V‖ ^ (m + 1) + ‖shiftBase E V‖ ^ (m + 1)) * |Kd| := by ring
        _ ≤ (‖shiftPlus E V‖ ^ (m + 1) + ‖shiftBase E V‖ ^ (m + 1)) * |Kd| *
              (1 + ‖z.2‖) :=
            le_mul_of_one_le_right hK0 (by linarith [norm_nonneg z.2])

  have hacd : ContDiffOn ℝ ∞ (fun z : PT E V × (V → ℝ) => z.1.1) (ZSet E V s) :=
    (coordA E V).contDiff.contDiffOn
  have htcd : ContDiffOn ℝ ∞ (fun z : PT E V × (V → ℝ) => z.1.2.1) (ZSet E V s) :=
    (coordT E V).contDiff.contDiffOn
  have hAB : Bd (ZSet E V s) (fun _ => (1 : ℝ)) (fun z : PT E V × (V → ℝ) => z.1.1) := by
    refine bd_clm hSU (coordA E V) (c := 1) (fun z hz => ?_)
    show |z.1.1| ≤ 1
    exact abs_le.2 ⟨by linarith [hz.1.1.1], hz.1.1.2⟩
  have hTB : Bd (ZSet E V s) (fun _ => (1 : ℝ)) (fun z : PT E V × (V → ℝ) => z.1.2.1) := by
    refine bd_clm hSU (coordT E V) (c := 1) (fun z hz => ?_)
    show |z.1.2.1| ≤ 1
    exact abs_le.2 ⟨by linarith [hz.1.2.1.1], hz.1.2.1.2⟩
  have hpCD : ContDiffOn ℝ ∞ (fun z : PT E V × (V → ℝ) => z.1.1 * z.1.2.1) (ZSet E V s) :=
    hacd.mul htcd
  have hpB : Bd (ZSet E V s) (fun _ => (1 : ℝ))
      (fun z : PT E V × (V → ℝ) => z.1.1 * z.1.2.1) :=
    bd_congr (fun z _ => by simp)
      (bd_mul hSU hacd htcd (fun _ _ => zero_le_one) (fun _ _ => zero_le_one) hAB hTB)

  have hgCD : ContDiffOn ℝ ∞
      (fun z : PT E V × (V → ℝ) => z.1.1 * z.1.2.1 *
        (F (shiftPlus E V z) - F (shiftBase E V z))) (ZSet E V s) :=
    hpCD.mul hGcd
  have hgB : Bd (ZSet E V s) (fun z : PT E V × (V → ℝ) => 1 + ‖z.2‖)
      (fun z : PT E V × (V → ℝ) => z.1.1 * z.1.2.1 *
        (F (shiftPlus E V z) - F (shiftBase E V z))) :=
    bd_congr (fun z _ => by simp)
      (bd_mul hSU hpCD hGcd (fun _ _ => zero_le_one)
        (fun z _ => add_nonneg zero_le_one (norm_nonneg _)) hpB hGb)
  have hg0 : ∀ z ∈ ZSet E V s,
      |z.1.1 * z.1.2.1 * (F (shiftPlus E V z) - F (shiftBase E V z))| ≤ C1 * (1 + ‖z.2‖) := by
    intro z hz
    have hp1 : |z.1.1 * z.1.2.1| ≤ 1 := by
      rw [abs_mul]
      exact (mul_le_mul (abs_le.2 ⟨by linarith [hz.1.1.1], hz.1.1.2⟩)
        (abs_le.2 ⟨by linarith [hz.1.2.1.1], hz.1.2.1.2⟩) (abs_nonneg _) zero_le_one).trans
        (by norm_num)
    calc |z.1.1 * z.1.2.1 * (F (shiftPlus E V z) - F (shiftBase E V z))|
        = |z.1.1 * z.1.2.1| * |F (shiftPlus E V z) - F (shiftBase E V z)| := abs_mul _ _
      _ ≤ 1 * |F (shiftPlus E V z) - F (shiftBase E V z)| :=
          mul_le_mul_of_nonneg_right hp1 (abs_nonneg _)
      _ = ‖F (shiftPlus E V z) - F (shiftBase E V z)‖ := by rw [one_mul, Real.norm_eq_abs]
      _ ≤ C1 * ‖z.2‖ := hG0 z hz
      _ ≤ C1 * (1 + ‖z.2‖) :=
          mul_le_mul_of_nonneg_left (by linarith [norm_nonneg z.2]) hC1
  have hM1 : ∀ z ∈ ZSet E V s, (1 : ℝ) ≤ 1 + ‖z.2‖ := fun z _ => by
    linarith [norm_nonneg z.2]
  have hWcd : ContDiffOn ℝ ∞
      (fun z : PT E V × (V → ℝ) => Real.exp (z.1.1 * z.1.2.1 *
        (F (shiftPlus E V z) - F (shiftBase E V z)))) (ZSet E V s) :=
    Real.contDiff_exp.comp_contDiffOn hgCD
  have hGb0 : ∀ j : ℕ, ∃ KG : ℝ, ∀ z ∈ ZSet E V s,
      ‖iteratedFDerivWithin ℝ j
        (fun z : PT E V × (V → ℝ) => F (shiftPlus E V z) - F (shiftBase E V z))
        (ZSet E V s) z‖ ≤ KG * (1 + ‖z.2‖) := hGb
  choose KG hKG using hGb0
  unfold ExponentialJetsOn
  refine ⟨⟨hWcd, fun n => ?_⟩, ⟨hGcd.mul hWcd, fun n => ?_⟩⟩
  · obtain ⟨K, hK0, hK⟩ := exp_comp_bound (M := fun z : PT E V × (V → ℝ) => 1 + ‖z.2‖)
      (K0 := C1) hSU hM1 hgCD hgB hg0 n
    obtain ⟨C, hC0, hCb⟩ := exp_weight_bound K C1 hK0 n
    refine ⟨C, hC0, fun z hz => ?_⟩
    exact (hK z hz n le_rfl).trans (hCb ‖z.2‖ (norm_nonneg _))
  · obtain ⟨K, hK0, hK⟩ := exp_comp_bound (M := fun z : PT E V × (V → ℝ) => 1 + ‖z.2‖)
      (K0 := C1) hSU hM1 hgCD hgB hg0 n
    have hsum0 : 0 ≤ ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * |KG i| * K :=
      Finset.sum_nonneg fun i _ => mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (abs_nonneg _)) hK0
    obtain ⟨C, hC0, hCb⟩ := exp_weight_bound
      (∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * |KG i| * K) C1 hsum0 (n + 1)
    refine ⟨C, hC0, fun z hz => ?_⟩
    have hn : ((n : ℕ) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := by simp
    have hleib := norm_iteratedFDerivWithin_mul_le hGcd hWcd hSU hz hn
    have hr : (0 : ℝ) ≤ 1 + ‖z.2‖ := by linarith [norm_nonneg z.2]
    have hterm : ∀ i ∈ Finset.range (n + 1),
        (n.choose i : ℝ) *
            ‖iteratedFDerivWithin ℝ i
              (fun z : PT E V × (V → ℝ) => F (shiftPlus E V z) - F (shiftBase E V z))
              (ZSet E V s) z‖ *
          ‖iteratedFDerivWithin ℝ (n - i)
              (fun z : PT E V × (V → ℝ) => Real.exp (z.1.1 * z.1.2.1 *
                (F (shiftPlus E V z) - F (shiftBase E V z))))
              (ZSet E V s) z‖ ≤
        ((n.choose i : ℝ) * |KG i| * K) *
          ((1 + ‖z.2‖) ^ (n + 1) * Real.exp (C1 * (1 + ‖z.2‖))) := by
      intro i hi
      have hin : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have h1 := hKG i z hz
      have h2 := hK z hz (n - i) (Nat.sub_le n i)
      have hpow : (1 + ‖z.2‖) ^ (n - i) ≤ (1 + ‖z.2‖) ^ n :=
        pow_le_pow_right₀ (by linarith [norm_nonneg z.2]) (Nat.sub_le n i)
      have h2' : ‖iteratedFDerivWithin ℝ (n - i)
              (fun z : PT E V × (V → ℝ) => Real.exp (z.1.1 * z.1.2.1 *
                (F (shiftPlus E V z) - F (shiftBase E V z))))
              (ZSet E V s) z‖ ≤
          K * (1 + ‖z.2‖) ^ n * Real.exp (C1 * (1 + ‖z.2‖)) :=
        h2.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hK0)
          (Real.exp_pos _).le)
      have h1' : ‖iteratedFDerivWithin ℝ i
              (fun z : PT E V × (V → ℝ) => F (shiftPlus E V z) - F (shiftBase E V z))
              (ZSet E V s) z‖ ≤ |KG i| * (1 + ‖z.2‖) :=
        h1.trans (mul_le_mul_of_nonneg_right (le_abs_self _) hr)
      have hcn : (0 : ℝ) ≤ (n.choose i : ℝ) := Nat.cast_nonneg _
      calc (n.choose i : ℝ) *
            ‖iteratedFDerivWithin ℝ i
              (fun z : PT E V × (V → ℝ) => F (shiftPlus E V z) - F (shiftBase E V z))
              (ZSet E V s) z‖ *
          ‖iteratedFDerivWithin ℝ (n - i)
              (fun z : PT E V × (V → ℝ) => Real.exp (z.1.1 * z.1.2.1 *
                (F (shiftPlus E V z) - F (shiftBase E V z))))
              (ZSet E V s) z‖
          ≤ (n.choose i : ℝ) * (|KG i| * (1 + ‖z.2‖)) *
              (K * (1 + ‖z.2‖) ^ n * Real.exp (C1 * (1 + ‖z.2‖))) :=
            mul_le_mul (mul_le_mul_of_nonneg_left h1' hcn) h2' (norm_nonneg _)
              (mul_nonneg hcn (mul_nonneg (abs_nonneg _) hr))
        _ = ((n.choose i : ℝ) * |KG i| * K) *
              ((1 + ‖z.2‖) ^ (n + 1) * Real.exp (C1 * (1 + ‖z.2‖))) := by ring
    calc ‖iteratedFDerivWithin ℝ n
            (fun z : PT E V × (V → ℝ) => (F (shiftPlus E V z) - F (shiftBase E V z)) *
              Real.exp (z.1.1 * z.1.2.1 * (F (shiftPlus E V z) - F (shiftBase E V z))))
            (ZSet E V s) z‖
        ≤ ∑ i ∈ Finset.range (n + 1),
            (n.choose i : ℝ) *
              ‖iteratedFDerivWithin ℝ i
                (fun z : PT E V × (V → ℝ) => F (shiftPlus E V z) - F (shiftBase E V z))
                (ZSet E V s) z‖ *
              ‖iteratedFDerivWithin ℝ (n - i)
                (fun z : PT E V × (V → ℝ) => Real.exp (z.1.1 * z.1.2.1 *
                  (F (shiftPlus E V z) - F (shiftBase E V z))))
                (ZSet E V s) z‖ := hleib
      _ ≤ ∑ i ∈ Finset.range (n + 1),
            ((n.choose i : ℝ) * |KG i| * K) *
              ((1 + ‖z.2‖) ^ (n + 1) * Real.exp (C1 * (1 + ‖z.2‖))) :=
            Finset.sum_le_sum hterm
      _ = (∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * |KG i| * K) *
              ((1 + ‖z.2‖) ^ (n + 1) * Real.exp (C1 * (1 + ‖z.2‖))) := by
            rw [Finset.sum_mul]
      _ = (∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * |KG i| * K) *
              (1 + ‖z.2‖) ^ (n + 1) * Real.exp (C1 * (1 + ‖z.2‖)) := by ring
      _ ≤ C * Real.exp (C * ‖z.2‖) := hCb ‖z.2‖ (norm_nonneg _)

theorem main : SpinGlass.BP.GK.CenteredMomentGrowth := by
  unfold SpinGlass.BP.GK.CenteredMomentGrowth
  intro V E _ _ _ s hs hint F hF
  exact centered_jets s hs hint F hF

end SpinGlass.W.GK012
