-- Modified for this formalization. See THIRD_PARTY_NOTICES.md.
module

/- SPDX-License-Identifier: Apache-2.0 -/

public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

@[expose] public section

namespace SpinGlass.W.GK014

open Filter MeasureTheory Set
open scoped ContDiff Topology Pointwise

theorem iteratedDeriv_inv_pos : ∀ (n : ℕ) (y : ℝ), 0 < y →
    iteratedDeriv n (fun y : ℝ ↦ y⁻¹) y = (-1) ^ n * (n.factorial : ℝ) * y ^ (-((n : ℤ) + 1))
  | 0, y, hy => by simp
  | n + 1, y, hy => by
    rw [iteratedDeriv_succ]
    have hev : iteratedDeriv n (fun y : ℝ ↦ y⁻¹) =ᶠ[𝓝 y]
        fun z ↦ (-1) ^ n * (n.factorial : ℝ) * z ^ (-((n : ℤ) + 1)) :=
      Filter.eventually_of_mem (Ioi_mem_nhds hy) (fun z hz ↦ iteratedDeriv_inv_pos n z hz)
    rw [hev.deriv_eq]
    have h := ((hasDerivAt_zpow (-((n : ℤ) + 1)) y (Or.inl hy.ne')).const_mul
      ((-1 : ℝ) ^ n * (n.factorial : ℝ)))
    rw [h.deriv]
    have hpow : y ^ (-((n : ℤ) + 1) - 1) = y ^ (-(((n + 1 : ℕ) : ℤ) + 1)) := by
      congr 1
    rw [hpow]
    push_cast
    rw [Nat.factorial_succ]
    push_cast
    ring

theorem norm_iteratedDerivWithin_inv_le {δ : ℝ} (hδ : 0 < δ) (n : ℕ) {y : ℝ}
    (hy : δ / 2 < y) :
    ‖iteratedDerivWithin n (fun y : ℝ ↦ y⁻¹) (Ioi (δ / 2)) y‖ ≤
      (n.factorial : ℝ) * (2 / δ) ^ (n + 1) := by
  have hy0 : 0 < y := lt_trans (by linarith) hy
  rw [iteratedDerivWithin_of_isOpen isOpen_Ioi hy, iteratedDeriv_inv_pos n y hy0]
  have hyinv : y⁻¹ ≤ 2 / δ := by
    have : y⁻¹ ≤ (δ / 2)⁻¹ := inv_anti₀ (by linarith) hy.le
    simpa [inv_div] using this
  have hzp : y ^ (-((n : ℤ) + 1)) = (y⁻¹) ^ (n + 1) := by
    rw [show -((n : ℤ) + 1) = -((n + 1 : ℕ) : ℤ) by push_cast; ring, zpow_neg, zpow_natCast,
      inv_pow]
  rw [hzp, Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
    abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg (pow_nonneg (inv_nonneg.2 hy0.le) _)]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (inv_nonneg.2 hy0.le) hyinv _)
    (Nat.cast_nonneg _)

def BndD {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] (S : Set X) (f : X → ℝ) : Prop :=
  ∀ n : ℕ, ∃ C : ℝ, ∀ x ∈ S, ‖iteratedFDerivWithin ℝ n f S x‖ ≤ C

theorem exists_common_bound {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {S : Set X} {f : X → ℝ} (hf : BndD S f) (n : ℕ) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ i ≤ n, ∀ x ∈ S, ‖iteratedFDerivWithin ℝ i f S x‖ ≤ D := by
  induction n with
  | zero =>
    obtain ⟨C, hC⟩ := hf 0
    refine ⟨max 1 C, le_max_left _ _, fun i hi x hx => ?_⟩
    obtain rfl : i = 0 := Nat.le_zero.1 hi
    exact (hC x hx).trans (le_max_right _ _)
  | succ n ih =>
    obtain ⟨D, hD1, hD⟩ := ih
    obtain ⟨C, hC⟩ := hf (n + 1)
    refine ⟨max D C, le_trans hD1 (le_max_left _ _), fun i hi x hx => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 (Nat.lt_succ_of_le hi) with h | h
    · exact (hD i (Nat.lt_succ_iff.1 h) x hx).trans (le_max_left _ _)
    · subst h
      exact (hC x hx).trans (le_max_right _ _)

theorem bndD_inv {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {S : Set X} (hS : UniqueDiffOn ℝ S) {g : X → ℝ} (hg : ContDiffOn ℝ ∞ g S)
    (hgB : BndD S g) {δ : ℝ} (hδ : 0 < δ) (hge : ∀ x ∈ S, δ ≤ g x) :
    BndD S (fun x ↦ (g x)⁻¹) := by
  intro n
  obtain ⟨D, hD1, hD⟩ := exists_common_bound hgB n
  set K : ℝ := max 1 (2 / δ) with hKdef
  have hK1 : 1 ≤ K := le_max_left _ _
  have hinv : ContDiffOn ℝ ∞ (fun y : ℝ ↦ y⁻¹) (Ioi (δ / 2)) :=
    (contDiffOn_inv (𝕜 := ℝ) (n := ∞)).mono (fun y hy ↦
      show y ≠ 0 from ne_of_gt (lt_trans (by linarith) hy))
  have hC : ∀ i ≤ n, ∀ y ∈ Ioi (δ / 2), ‖iteratedFDerivWithin ℝ i (fun y : ℝ ↦ y⁻¹)
      (Ioi (δ / 2)) y‖ ≤ (n.factorial : ℝ) * K ^ (n + 1) := by
    intro i hi y hy
    rw [norm_iteratedFDerivWithin_eq_norm_iteratedDerivWithin]
    refine (norm_iteratedDerivWithin_inv_le hδ i hy).trans ?_
    have h1 : (i.factorial : ℝ) ≤ (n.factorial : ℝ) :=
      by exact_mod_cast Nat.factorial_le hi
    have h2 : (2 / δ) ^ (i + 1) ≤ K ^ (n + 1) :=
      (pow_le_pow_left₀ (by positivity) (le_max_right _ _) _).trans
        (pow_le_pow_right₀ hK1 (by omega))
    have hi0 : (0 : ℝ) ≤ (2 / δ) ^ (i + 1) := by positivity
    have hn0 : (0 : ℝ) ≤ (n.factorial : ℝ) := by positivity
    exact mul_le_mul h1 h2 hi0 hn0
  refine ⟨(n.factorial : ℝ) * ((n.factorial : ℝ) * K ^ (n + 1)) * D ^ n, fun x hx => ?_⟩
  have hfac : (0 : ℝ) ≤ (n.factorial : ℝ) := by positivity
  have key := norm_iteratedFDerivWithin_comp_le (N := ∞) (n := n) (g := fun y : ℝ ↦ y⁻¹)
    (f := g) (s := S) (t := Ioi (δ / 2)) (x := x)
    hinv hg (by exact_mod_cast le_top) isOpen_Ioi.uniqueDiffOn hS
    (fun y hy ↦ show δ / 2 < g y by linarith [hge y hy])
    hx (C := (n.factorial : ℝ) * K ^ (n + 1)) (D := D)
    (fun i hi ↦ hC i hi (g x) (show δ / 2 < g x by linarith [hge x hx]))
    (fun i _ hi ↦ by
      have := hD i hi x hx
      exact this.trans (le_self_pow₀ hD1 (by omega)))
  have hcomp : (fun x ↦ (g x)⁻¹) = (fun y : ℝ ↦ y⁻¹) ∘ g := rfl
  rw [hcomp]
  calc ‖iteratedFDerivWithin ℝ n ((fun y : ℝ ↦ y⁻¹) ∘ g) S x‖
      ≤ (n.factorial : ℝ) * ((n.factorial : ℝ) * K ^ (n + 1)) * D ^ n := key
    _ = _ := rfl

theorem bndD_div {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {S : Set X} (hS : UniqueDiffOn ℝ S) {f g : X → ℝ} (hf : ContDiffOn ℝ ∞ f S)
    (hg : ContDiffOn ℝ ∞ g S) (hfB : BndD S f) (hgB : BndD S g) {δ : ℝ} (hδ : 0 < δ)
    (hge : ∀ x ∈ S, δ ≤ g x) :
    ContDiffOn ℝ ∞ (fun x ↦ f x / g x) S ∧ BndD S (fun x ↦ f x / g x) := by
  have hne : ∀ x ∈ S, g x ≠ 0 := fun x hx ↦ (lt_of_lt_of_le hδ (hge x hx)).ne'
  refine ⟨hf.div hg hne, fun n ↦ ?_⟩
  have hu : ContDiffOn ℝ ∞ (fun x ↦ (g x)⁻¹) S := hg.inv hne
  have hub := bndD_inv hS hg hgB hδ hge
  choose Cf hCf using hfB
  choose Cu hCu using hub
  have hfun : (fun x ↦ f x / g x) = fun x ↦ f x * (g x)⁻¹ := funext fun x ↦ div_eq_mul_inv _ _
  refine ⟨∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * Cf i * Cu (n - i), fun x hx ↦ ?_⟩
  rw [hfun]
  refine (norm_iteratedFDerivWithin_mul_le (N := ∞) hf hu hS hx (by exact_mod_cast le_top)).trans ?_
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have ha := hCf i x hx
  have hb := hCu (n - i) x hx
  have hch : (0 : ℝ) ≤ (n.choose i : ℝ) := Nat.cast_nonneg _
  have hCfi : 0 ≤ Cf i := (norm_nonneg _).trans ha
  exact mul_le_mul (mul_le_mul_of_nonneg_left ha hch) hb (norm_nonneg _)
    (mul_nonneg hch hCfi)

theorem uniqueDiffOn_translate_preimage {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {S : Set Z} (hSc : Convex ℝ S) (hSi : (interior S).Nonempty) (c : Z) :
    UniqueDiffOn ℝ ((fun q ↦ c + q) ⁻¹' S) := by
  refine uniqueDiffOn_convex (hSc.translate_preimage_right c) ?_
  obtain ⟨y, hy⟩ := hSi
  refine ⟨-c + y, ?_⟩
  have hint : (fun q ↦ c + q) ⁻¹' interior S = interior ((fun q ↦ c + q) ⁻¹' S) :=
    (Homeomorph.addLeft c).preimage_interior S
  rw [← hint]
  show c + (-c + y) ∈ interior S
  simpa using hy

theorem iteratedFDerivWithin_affine_comp {Z P : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [NormedAddCommGroup P] [NormedSpace ℝ P] {S : Set Z} (hSc : Convex ℝ S)
    (hSi : (interior S).Nonempty) {Φ : Z → ℝ} (hΦ : ContDiffOn ℝ ∞ Φ S)
    (c : Z) (ℓ : P →L[ℝ] Z) {T : Set P} (hTeq : ∀ p, p ∈ T ↔ c + ℓ p ∈ S)
    (hT : UniqueDiffOn ℝ T) (n : ℕ) {p : P} (hp : p ∈ T) :
    iteratedFDerivWithin ℝ n (fun q ↦ Φ (c + ℓ q)) T p =
      (iteratedFDerivWithin ℝ n Φ S (c + ℓ p)).compContinuousLinearMap (fun _ ↦ ℓ) := by
  set U : Set Z := (fun q ↦ c + q) ⁻¹' S with hUdef
  have hU : UniqueDiffOn ℝ U := uniqueDiffOn_translate_preimage hSc hSi c
  have hfU : ContDiffOn ℝ ∞ (fun q ↦ Φ (c + q)) U :=
    hΦ.comp (contDiff_const.add contDiff_id).contDiffOn (fun q hq ↦ hq)
  have hpre : ℓ ⁻¹' U = T := by
    ext q
    simp only [Set.mem_preimage, hUdef]
    exact (hTeq q).symm
  have hmemU : ℓ p ∈ U := by
    show c + ℓ p ∈ S
    exact (hTeq p).1 hp
  have h1 := ContinuousLinearMap.iteratedFDerivWithin_comp_right ℓ hfU hU
    (by rw [hpre]; exact hT) hmemU (i := n) (by exact_mod_cast le_top)
  have hvadd : c +ᵥ U = S := by
    ext y
    constructor
    · rintro ⟨u, hu, rfl⟩
      simpa [hUdef] using hu
    · intro hy
      exact ⟨y - c, by simpa [hUdef] using hy, by simp [vadd_eq_add]⟩
  have h2 : iteratedFDerivWithin ℝ n (fun q ↦ Φ (c + q)) U (ℓ p) =
      iteratedFDerivWithin ℝ n Φ S (c + ℓ p) := by
    have := iteratedFDerivWithin_comp_add_left (𝕜 := ℝ) n c (ℓ p) (s := U) (f := Φ)
    rw [this, hvadd]
  calc iteratedFDerivWithin ℝ n (fun q ↦ Φ (c + ℓ q)) T p
      = iteratedFDerivWithin ℝ n ((fun q ↦ Φ (c + q)) ∘ ⇑ℓ) (⇑ℓ ⁻¹' U) p := by
        rw [hpre]; rfl
    _ = (iteratedFDerivWithin ℝ n (fun q ↦ Φ (c + q)) U (ℓ p)).compContinuousLinearMap
          (fun _ ↦ ℓ) := h1
    _ = (iteratedFDerivWithin ℝ n Φ S (c + ℓ p)).compContinuousLinearMap (fun _ ↦ ℓ) := by
        rw [h2]

theorem norm_iteratedFDerivWithin_affine_comp_le {Z P : Type} [NormedAddCommGroup Z]
    [NormedSpace ℝ Z] [NormedAddCommGroup P] [NormedSpace ℝ P] {S : Set Z} (hSc : Convex ℝ S)
    (hSi : (interior S).Nonempty) {Φ : Z → ℝ} (hΦ : ContDiffOn ℝ ∞ Φ S)
    (c : Z) (ℓ : P →L[ℝ] Z) {T : Set P} (hTeq : ∀ p, p ∈ T ↔ c + ℓ p ∈ S)
    (hT : UniqueDiffOn ℝ T) (n : ℕ) {p : P} (hp : p ∈ T) :
    ‖iteratedFDerivWithin ℝ n (fun q ↦ Φ (c + ℓ q)) T p‖ ≤
      ‖iteratedFDerivWithin ℝ n Φ S (c + ℓ p)‖ * ‖ℓ‖ ^ n := by
  rw [iteratedFDerivWithin_affine_comp hSc hSi hΦ c ℓ hTeq hT n hp]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  simp [Finset.prod_const]

theorem continuous_iteratedFDerivWithin_comp_slice {Z P : Type} [NormedAddCommGroup Z]
    [NormedSpace ℝ Z] [NormedAddCommGroup P] [NormedSpace ℝ P] {S : Set Z}
    {Φ : Z → ℝ} (hΦ : ContDiffOn ℝ ∞ Φ S) (hS : UniqueDiffOn ℝ S) (n : ℕ)
    {g : ℝ → Z} (hg : Continuous g) (hgS : ∀ t, g t ∈ S) (ℓ : P →L[ℝ] Z) :
    Continuous (fun t ↦ (iteratedFDerivWithin ℝ n Φ S (g t)).compContinuousLinearMap
      (fun _ : Fin n ↦ ℓ)) := by
  have h1 : ContinuousOn (iteratedFDerivWithin ℝ n Φ S) S :=
    hΦ.continuousOn_iteratedFDerivWithin (by exact_mod_cast le_top) hS
  have h2 : Continuous (fun t ↦ iteratedFDerivWithin ℝ n Φ S (g t)) :=
    h1.comp_continuous hg hgS
  have h3 : Continuous (fun M : ContinuousMultilinearMap ℝ (fun _ : Fin n ↦ Z) ℝ ↦
      M.compContinuousLinearMap (fun _ : Fin n ↦ ℓ)) :=
    (ContinuousMultilinearMap.compContinuousLinearMapL (fun _ : Fin n ↦ ℓ)).continuous
  exact h3.comp h2

theorem lipschitz_slice {E V : Type} [Fintype V] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (K : Set E) (hK : Convex ℝ K) (hKi : (interior K).Nonempty)
    (F : E × (V → ℝ) → ℝ) (hFc : ContDiffOn ℝ ∞ F (K ×ˢ univ))
    (C : ℝ) (hC : ∀ z ∈ K ×ˢ (univ : Set (V → ℝ)), ‖iteratedFDerivWithin ℝ 1 F (K ×ˢ univ) z‖ ≤ C) :
    ∃ L : NNReal, ∀ e ∈ K, LipschitzWith L (fun x ↦ F (e, x)) := by
  have hU : UniqueDiffOn ℝ (K ×ˢ (univ : Set (V → ℝ))) :=
    uniqueDiffOn_convex (hK.prod convex_univ) (by
      rw [interior_prod_eq, interior_univ]
      exact (hKi.prod univ_nonempty))
  refine ⟨⟨max C 0, le_max_right _ _⟩, fun e he ↦ ?_⟩
  have hmap : ∀ x : V → ℝ, (e, x) ∈ K ×ˢ (univ : Set (V → ℝ)) := fun x ↦ ⟨he, trivial⟩
  have hLO : LipschitzOnWith ⟨max C 0, le_max_right _ _⟩ (fun x ↦ F (e, x)) univ := by
    refine Convex.lipschitzOnWith_of_nnnorm_hasFDerivWithin_le
      (f' := fun x ↦ (fderivWithin ℝ F (K ×ˢ univ) (e, x)).comp
        (ContinuousLinearMap.inr ℝ E (V → ℝ))) ?_ ?_ convex_univ
    · intro x _
      have hD : HasFDerivWithinAt F (fderivWithin ℝ F (K ×ˢ univ) (e, x)) (K ×ˢ univ) (e, x) :=
        ((hFc.differentiableOn (by simp)) (e, x) (hmap x)).hasFDerivWithinAt
      have hinr : ContinuousLinearMap.inr ℝ E (V → ℝ) =
          (0 : (V → ℝ) →L[ℝ] E).prod (ContinuousLinearMap.id ℝ (V → ℝ)) := by
        ext <;> simp
      have hin : HasFDerivWithinAt (fun y : V → ℝ ↦ (e, y))
          (ContinuousLinearMap.inr ℝ E (V → ℝ)) univ x := by
        rw [hinr]
        exact ((hasFDerivAt_const e x).prodMk (hasFDerivAt_id x)).hasFDerivWithinAt
      exact hD.comp x hin (fun y _ ↦ hmap y)
    · intro x _
      refine NNReal.coe_le_coe.mp ?_
      rw [coe_nnnorm]
      show ‖_‖ ≤ max C 0
      refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
      have hA : ‖fderivWithin ℝ F (K ×ˢ univ) (e, x)‖ ≤ max C 0 := by
        rw [← norm_iteratedFDerivWithin_one F (hU.uniqueDiffWithinAt (hmap x))]
        exact (hC (e, x) (hmap x)).trans (le_max_left _ _)
      have hB : ‖ContinuousLinearMap.inr ℝ E (V → ℝ)‖ ≤ 1 :=
        ContinuousLinearMap.norm_inr_le_one ℝ E (V → ℝ)
      calc ‖fderivWithin ℝ F (K ×ˢ univ) (e, x)‖ * ‖ContinuousLinearMap.inr ℝ E (V → ℝ)‖
          ≤ max C 0 * 1 := mul_le_mul hA hB (norm_nonneg _) ((norm_nonneg _).trans hA)
        _ = max C 0 := mul_one _
  exact lipschitzOnWith_univ.1 hLO

theorem norm_iteratedFDerivWithin_add_le_sum {X : Type} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {S : Set X} (hS : UniqueDiffOn ℝ S) {f g : X → ℝ}
    (hf : ContDiffOn ℝ ∞ f S) (hg : ContDiffOn ℝ ∞ g S) {x : X} (hx : x ∈ S) (n : ℕ) :
    ‖iteratedFDerivWithin ℝ n (fun y ↦ f y + g y) S x‖ ≤
      ‖iteratedFDerivWithin ℝ n f S x‖ + ‖iteratedFDerivWithin ℝ n g S x‖ := by
  have hf' : ContDiffOn ℝ n f S := hf.of_le (by exact_mod_cast le_top)
  have hg' : ContDiffOn ℝ n g S := hg.of_le (by exact_mod_cast le_top)
  have h : iteratedFDerivWithin ℝ n (fun y ↦ f y + g y) S x =
      iteratedFDerivWithin ℝ n f S x + iteratedFDerivWithin ℝ n g S x :=
    iteratedFDerivWithin_add_apply (i := n) (hf'.contDiffWithinAt hx) (hg'.contDiffWithinAt hx)
      hS hx
  rw [h]
  exact norm_add_le _ _

end SpinGlass.W.GK014
