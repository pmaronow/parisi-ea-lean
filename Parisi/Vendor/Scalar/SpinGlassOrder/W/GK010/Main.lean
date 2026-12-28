-- Modified for this formalization. See THIRD_PARTY_NOTICES.md.
module

public import Parisi.Vendor.Scalar.SpinGlassOrder.BP.GK.Statements

@[expose] public section

set_option autoImplicit false

namespace SpinGlass.W.GK010

open Filter MeasureTheory ProbabilityTheory Set SpinGlass.BP SpinGlass.BP.GK
open scoped BigOperators ContDiff NNReal Topology Classical Pointwise

noncomputable section

namespace Aux

variable {V : Type} [Fintype V]

lemma coordinatePartial_eq_fderiv {g : (V → ℝ) → ℝ} (hg : Differentiable ℝ g)
    (x : V → ℝ) (i : V) :
    GRID0.coordinatePartial g x i = fderiv ℝ g x (Pi.single i 1) := by
  have hupd : ∀ t : ℝ, Function.update x i t = x + (t - x i) • (Pi.single i (1 : ℝ) : V → ℝ) := by
    intro t
    funext j
    by_cases hj : j = i
    · subst hj; simp
    · simp [hj]
  have hline : HasDerivAt (fun t : ℝ ↦ x + (t - x i) • (Pi.single i (1 : ℝ) : V → ℝ))
      (Pi.single i (1 : ℝ)) (x i) := by
    have h1 : HasDerivAt (fun t : ℝ ↦ t - x i) 1 (x i) := (hasDerivAt_id (x i)).sub_const (x i)
    simpa using (h1.smul_const (Pi.single i (1 : ℝ) : V → ℝ)).const_add x
  have hcomp := (hg x).hasFDerivAt.comp_hasDerivAt_of_eq (x := x i) hline
    (y := x) (by simp)
  have hd : HasDerivAt (fun t ↦ g (Function.update x i t)) (fderiv ℝ g x (Pi.single i 1))
      (x i) := by
    simp only [hupd]
    exact hcomp
  unfold GRID0.coordinatePartial
  exact hd.deriv

lemma fieldHessian_eq_iteratedFDeriv {g : (V → ℝ) → ℝ} (hg : ContDiff ℝ 2 g)
    (x : V → ℝ) (i j : V) :
    GRID0.fieldHessian g x i j =
      iteratedFDeriv ℝ 2 g x ![Pi.single j 1, Pi.single i 1] := by
  have hgd : Differentiable ℝ g := hg.differentiable (by norm_num)
  have hD : ContDiff ℝ 1 (fderiv ℝ g) := hg.fderiv_right (m := 1) (by norm_num)
  have hfun : (fun y ↦ GRID0.coordinatePartial g y i) =
      fun y ↦ fderiv ℝ g y (Pi.single i 1) :=
    funext fun y ↦ coordinatePartial_eq_fderiv hgd y i
  have hH : Differentiable ℝ (fun y ↦ fderiv ℝ g y (Pi.single i 1)) :=
    (hD.differentiable (by norm_num)).clm_apply (differentiable_const _)
  unfold GRID0.fieldHessian
  rw [hfun, coordinatePartial_eq_fderiv hH, iteratedFDeriv_two_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [fderiv_clm_apply (hD.differentiable (by norm_num) x) (differentiableAt_const _)]
  simp

lemma single_norm_le (i : V) : ‖(Pi.single i (1 : ℝ) : V → ℝ)‖ ≤ 1 := by
  refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun k ↦ ?_
  by_cases h : k = i
  · subst h; simp
  · simp [h]

lemma abs_coordinatePartial_le {g : (V → ℝ) → ℝ} (hg : Differentiable ℝ g)
    (x : V → ℝ) (i : V) :
    |GRID0.coordinatePartial g x i| ≤ ‖iteratedFDeriv ℝ 1 g x‖ := by
  have h1 : ‖fderiv ℝ g x‖ = ‖iteratedFDeriv ℝ 1 g x‖ := by
    have := norm_iteratedFDeriv_fderiv (𝕜 := ℝ) (f := g) (x := x) (n := 0)
    rw [norm_iteratedFDeriv_zero] at this
    exact this
  rw [coordinatePartial_eq_fderiv hg, ← Real.norm_eq_abs, ← h1]
  calc ‖fderiv ℝ g x (Pi.single i 1)‖ ≤ ‖fderiv ℝ g x‖ * ‖(Pi.single i (1 : ℝ) : V → ℝ)‖ :=
        ContinuousLinearMap.le_opNorm _ _
    _ ≤ ‖fderiv ℝ g x‖ * 1 := mul_le_mul_of_nonneg_left (single_norm_le i) (norm_nonneg _)
    _ = ‖fderiv ℝ g x‖ := mul_one _

lemma abs_fieldHessian_le {g : (V → ℝ) → ℝ} (hg : ContDiff ℝ 2 g) (x : V → ℝ) (i j : V) :
    |GRID0.fieldHessian g x i j| ≤ ‖iteratedFDeriv ℝ 2 g x‖ := by
  rw [fieldHessian_eq_iteratedFDeriv hg, ← Real.norm_eq_abs]
  calc ‖iteratedFDeriv ℝ 2 g x ![Pi.single j 1, Pi.single i 1]‖
      ≤ ‖iteratedFDeriv ℝ 2 g x‖ * ∏ k, ‖(![Pi.single j 1, Pi.single i 1] : Fin 2 → V → ℝ) k‖ :=
        ContinuousMultilinearMap.le_opNorm _ _
    _ ≤ ‖iteratedFDeriv ℝ 2 g x‖ * 1 := by
        apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
        rw [Fin.prod_univ_two]
        have hj := single_norm_le (V := V) j
        have hi := single_norm_le (V := V) i
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
        calc ‖(Pi.single j (1 : ℝ) : V → ℝ)‖ * ‖(Pi.single i (1 : ℝ) : V → ℝ)‖ ≤ 1 * 1 :=
              mul_le_mul hj hi (norm_nonneg _) zero_le_one
          _ = 1 := one_mul 1
    _ = ‖iteratedFDeriv ℝ 2 g x‖ := mul_one _

lemma norm_fieldShift_zero_le {ρ R : ℝ} (_h0 : 0 ≤ ρ) (hR : ρ ≤ R) (a : V → ℝ) :
    ‖fieldShift ρ 0 a‖ ≤ Real.sqrt R * ‖a‖ := by
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).2 fun i ↦ ?_
  have h1 : ‖a i‖ ≤ ‖a‖ := norm_le_pi_norm a i
  have h2 : Real.sqrt ρ ≤ Real.sqrt R := Real.sqrt_le_sqrt hR
  rw [show fieldShift ρ 0 a i = Real.sqrt ρ * a i by simp [fieldShift], norm_mul,
    Real.norm_of_nonneg (Real.sqrt_nonneg ρ)]
  exact mul_le_mul h2 h1 (norm_nonneg _) (Real.sqrt_nonneg _)

omit [Fintype V] in
lemma continuous_fieldShift_base (ρ : ℝ) (x : V → ℝ) :
    Continuous (fun a : V → ℝ ↦ fieldShift ρ x a) := by
  unfold fieldShift
  fun_prop

omit [Fintype V] in
lemma continuous_fieldShift_param {E : Type} [TopologicalSpace E] (a : V → ℝ) :
    Continuous (fun z : ℝ × E ↦ (z.2, fieldShift z.1 0 a)) := by
  refine continuous_snd.prodMk ?_
  unfold fieldShift
  refine continuous_pi fun i ↦ ?_
  fun_prop

omit [Fintype V] in
lemma prod_univ_interior {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {s : Set E}
    (hint : (interior s).Nonempty) :
    (interior (s ×ˢ (univ : Set (V → ℝ)))).Nonempty := by
  obtain ⟨x, hx⟩ := hint
  refine ⟨(x, 0), ?_⟩
  rw [interior_prod_eq, interior_univ]
  exact ⟨hx, mem_univ _⟩

lemma iteratedFDeriv_slice_le {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Set E} (hs : Convex ℝ s) (hint : (interior s).Nonempty)
    {F : E × (V → ℝ) → ℝ} (hF : ContDiffOn ℝ ∞ F (s ×ˢ univ)) {e : E} (he : e ∈ s) (n : ℕ)
    (w : V → ℝ) :
    ‖iteratedFDeriv ℝ n (fun w ↦ F (e, w)) w‖ ≤
      ‖iteratedFDerivWithin ℝ n F (s ×ˢ univ) (e, w)‖ := by
  have hSc : Convex ℝ (s ×ˢ (univ : Set (V → ℝ))) := hs.prod convex_univ
  have hSi : (interior (s ×ˢ (univ : Set (V → ℝ)))).Nonempty := prod_univ_interior hint
  set S : Set (E × (V → ℝ)) := s ×ˢ univ with hSdef
  set A : E × (V → ℝ) := (e, 0) with hA
  set U : Set (E × (V → ℝ)) := (fun z ↦ A + z) ⁻¹' S with hUdef
  have hUc : Convex ℝ U := hSc.translate_preimage_right A
  have hUi : (interior U).Nonempty := by
    obtain ⟨x, hx⟩ := hSi
    have hpre : (fun z ↦ A + z) ⁻¹' interior S = interior U :=
      (Homeomorph.addLeft A).preimage_interior S
    refine ⟨-A + x, ?_⟩
    rw [← hpre]
    show A + (-A + x) ∈ interior S
    simpa using hx
  set g := ContinuousLinearMap.inr ℝ E (V → ℝ) with hg
  have hgU : ∀ w : V → ℝ, A + g w = (e, w) := fun w ↦ by simp [hA, hg]
  have hpre_univ : (⇑g) ⁻¹' U = univ := by
    refine eq_univ_of_forall fun w ↦ ?_
    show A + g w ∈ S
    rw [hgU]
    exact ⟨he, mem_univ _⟩
  have hH : ContDiffOn ℝ ∞ (fun z ↦ F (A + z)) U :=
    hF.comp ((contDiff_const.add contDiff_id).contDiffOn) (fun z hz ↦ hz)
  have hcomp := ContinuousLinearMap.iteratedFDerivWithin_comp_right (𝕜 := ℝ) g hH
    (uniqueDiffOn_convex hUc hUi) (by rw [hpre_univ]; exact uniqueDiffOn_univ)
    (x := w) (by show A + g w ∈ S; rw [hgU]; exact ⟨he, mem_univ _⟩) (i := n) (by simp)
  rw [hpre_univ] at hcomp
  have hfun : (fun w ↦ F (e, w)) = (fun z ↦ F (A + z)) ∘ ⇑g :=
    funext fun w ↦ congrArg F (hgU w).symm
  have hAU : A +ᵥ U = S := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact hy
    · intro hx
      refine ⟨-A + x, ?_, ?_⟩
      · show A + (-A + x) ∈ S
        simpa using hx
      · simp [vadd_eq_add]
  have hslice : iteratedFDerivWithin ℝ n (fun z ↦ F (A + z)) U (g w) =
      iteratedFDerivWithin ℝ n F S (e, w) := by
    rw [iteratedFDerivWithin_comp_add_left, hAU, hgU]
  have hginr : ‖g‖ ≤ 1 := ContinuousLinearMap.norm_inr_le_one ℝ E (V → ℝ)
  calc ‖iteratedFDeriv ℝ n (fun w ↦ F (e, w)) w‖
      = ‖iteratedFDerivWithin ℝ n ((fun z ↦ F (A + z)) ∘ ⇑g) univ w‖ := by
        rw [← iteratedFDerivWithin_univ, hfun]
    _ = ‖(iteratedFDerivWithin ℝ n (fun z ↦ F (A + z)) U (g w)).compContinuousLinearMap
          (fun _ ↦ g)‖ := by rw [hcomp]
    _ ≤ ‖iteratedFDerivWithin ℝ n (fun z ↦ F (A + z)) U (g w)‖ * ∏ _i : Fin n, ‖g‖ :=
        ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _
    _ ≤ ‖iteratedFDerivWithin ℝ n (fun z ↦ F (A + z)) U (g w)‖ * 1 := by
        refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        exact pow_le_one₀ (norm_nonneg _) hginr
    _ = ‖iteratedFDerivWithin ℝ n F S (e, w)‖ := by rw [mul_one, hslice]

lemma contDiff_slice {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {s : Set E}
    {F : E × (V → ℝ) → ℝ} (hF : ContDiffOn ℝ ∞ F (s ×ˢ univ)) {e : E} (he : e ∈ s) :
    ContDiff ℝ ∞ (fun w : V → ℝ ↦ F (e, w)) := by
  have h1 : ContDiffOn ℝ ∞ (fun w : V → ℝ ↦ (e, w)) univ :=
    (contDiff_const.prodMk contDiff_id).contDiffOn
  have hm : MapsTo (fun w : V → ℝ ↦ (e, w)) univ (s ×ˢ univ) := fun w _ ↦ ⟨he, mem_univ _⟩
  exact contDiffOn_univ.1 (hF.comp h1 hm)

lemma isHeatTest_slice {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {s : Set E}
    (hs : Convex ℝ s) (hint : (interior s).Nonempty)
    {F : E × (V → ℝ) → ℝ} (hF : ExponentialJetsOn s F) {e : E} (he : e ∈ s) :
    IsHeatTest (fun w : V → ℝ ↦ F (e, w)) := by
  have hFS := hF.1
  have hjet := hF.2
  choose C hC0 hCb using hjet
  set K : ℝ := C 0 + C 1 + C 2 with hK
  have hK0 : 0 ≤ K := by linarith [hC0 0, hC0 1, hC0 2]
  have hC0K : C 0 ≤ K := by linarith [hC0 1, hC0 2]
  have hC1K : C 1 ≤ K := by linarith [hC0 0, hC0 2]
  have hC2K : C 2 ≤ K := by linarith [hC0 0, hC0 1]
  have hbd : ∀ (c t : ℝ), 0 ≤ t → 0 ≤ c → c ≤ K →
      c * Real.exp (c * t) ≤ K * Real.exp (K * t) := by
    intro c t ht hc hcK
    exact mul_le_mul hcK (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hcK ht))
      (Real.exp_nonneg _) hK0
  have hsl : ∀ n : ℕ, ∀ x : V → ℝ,
      ‖iteratedFDeriv ℝ n (fun w : V → ℝ ↦ F (e, w)) x‖ ≤ C n * Real.exp (C n * ‖x‖) := by
    intro n x
    refine (iteratedFDeriv_slice_le hs hint hFS he n x).trans ?_
    have := hCb n (e, x) ⟨he, mem_univ _⟩
    simpa using this
  have hsmooth : ContDiff ℝ 2 (fun w : V → ℝ ↦ F (e, w)) :=
    (contDiff_slice hFS he).of_le (by norm_num)
  have hgd : Differentiable ℝ (fun w : V → ℝ ↦ F (e, w)) :=
    hsmooth.differentiable (by norm_num)
  refine ⟨hsmooth, K, hK0, fun x ↦ ⟨?_, fun i ↦ ?_, fun i j ↦ ?_⟩⟩
  · have h0 := hsl 0 x
    rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at h0
    exact h0.trans (hbd _ _ (norm_nonneg _) (hC0 0) hC0K)
  · exact (abs_coordinatePartial_le hgd x i).trans
      ((hsl 1 x).trans (hbd _ _ (norm_nonneg _) (hC0 1) hC1K))
  · exact (abs_fieldHessian_le hsmooth x i j).trans
      ((hsl 2 x).trans (hbd _ _ (norm_nonneg _) (hC0 2) hC2K))

lemma param_hasFDeriv {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {s : Set E}
    (hs : Convex ℝ s) (hint : (interior s).Nonempty)
    {F : E × (V → ℝ) → ℝ} (hF : ExponentialJetsOn s F)
    (hGEM : GaussianExponentialMoment) (hRID : RelativeIntegralDerivative)
    {R ρ : ℝ} (hρ : 0 ≤ ρ) (hρR : ρ ≤ R) {x : E} (hx : x ∈ s) :
    ∃ D : E →L[ℝ] ℝ,
      HasFDerivWithinAt (fun y ↦ ∫ a, F (y, fieldShift ρ 0 a) ∂standardGaussianVector V) D s x ∧
      ∀ v, D v = ∫ a, fderivWithin ℝ F (s ×ˢ univ) (x, fieldShift ρ 0 a) (v, 0)
        ∂standardGaussianVector V := by
  have hFS := hF.1
  have hC := hF.2
  choose C hC0 hCb using hC
  have hSc : Convex ℝ (s ×ˢ (univ : Set (V → ℝ))) := hs.prod convex_univ
  have hSi : (interior (s ×ˢ (univ : Set (V → ℝ)))).Nonempty := prod_univ_interior hint
  have hSu : UniqueDiffOn ℝ (s ×ˢ (univ : Set (V → ℝ))) := uniqueDiffOn_convex hSc hSi
  set μ := standardGaussianVector V with hμ
  set df : E → (V → ℝ) → (E →L[ℝ] ℝ) := fun y a ↦
    (fderivWithin ℝ F (s ×ˢ univ) (y, fieldShift ρ 0 a)).comp (ContinuousLinearMap.inl ℝ E (V → ℝ))
    with hdf
  set B : (V → ℝ) → ℝ := fun a ↦ C 1 * Real.exp (C 1 * Real.sqrt R * ‖a‖) with hB
  have hBint : Integrable B μ := (hGEM V (C 1 * Real.sqrt R)).const_mul (C 1)
  have hnorm1 : ∀ y ∈ s, ∀ a : V → ℝ,
      ‖fderivWithin ℝ F (s ×ˢ univ) (y, fieldShift ρ 0 a)‖ ≤ B a := by
    intro y hy a
    have hp : (y, fieldShift ρ 0 a) ∈ s ×ˢ (univ : Set (V → ℝ)) := ⟨hy, mem_univ _⟩
    have h1 := hCb 1 _ hp
    rw [norm_iteratedFDerivWithin_one F (hSu _ hp)] at h1
    have h2 : C 1 * ‖fieldShift ρ 0 a‖ ≤ C 1 * Real.sqrt R * ‖a‖ := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (norm_fieldShift_zero_le hρ hρR a) (hC0 1)
    have h3 : C 1 * Real.exp (C 1 * ‖fieldShift ρ 0 a‖) ≤
        C 1 * Real.exp (C 1 * Real.sqrt R * ‖a‖) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 h2) (hC0 1)
    exact h1.trans h3
  have hdiff : ∀ y ∈ s, ∀ a : V → ℝ,
      HasFDerivWithinAt (fun y' ↦ F (y', fieldShift ρ 0 a)) (df y a) s y := by
    intro y hy a
    have hp : (y, fieldShift ρ 0 a) ∈ s ×ˢ (univ : Set (V → ℝ)) := ⟨hy, mem_univ _⟩
    have hFd : HasFDerivWithinAt F (fderivWithin ℝ F (s ×ˢ univ) (y, fieldShift ρ 0 a))
        (s ×ˢ univ) (y, fieldShift ρ 0 a) :=
      ((hFS.differentiableOn (by norm_num)) _ hp).hasFDerivWithinAt
    have hline : HasFDerivWithinAt (fun y' : E ↦ (y', fieldShift ρ 0 a))
        (ContinuousLinearMap.inl ℝ E (V → ℝ)) s y :=
      ((hasFDerivAt_id y).prodMk (hasFDerivAt_const (fieldShift ρ 0 a) y)).hasFDerivWithinAt
    exact hFd.comp y hline (fun y' hy' ↦ (⟨hy', mem_univ _⟩ : (y', fieldShift ρ 0 a) ∈ s ×ˢ (univ : Set (V → ℝ))))
  have hdfmeas : ∀ y ∈ s, AEStronglyMeasurable (df y) μ := by
    intro y hy
    have hc : Continuous (fun a : V → ℝ ↦ fderivWithin ℝ F (s ×ˢ univ) (y, fieldShift ρ 0 a)) :=
      (hFS.continuousOn_fderivWithin hSu (by norm_num)).comp_continuous
        (continuous_const.prodMk (continuous_fieldShift_base ρ 0))
        (fun a ↦ ⟨hy, mem_univ _⟩)
    exact (hc.clm_comp continuous_const).aestronglyMeasurable
  have hdfbd : ∀ y ∈ s, ∀ a : V → ℝ, ‖df y a‖ ≤ B a := by
    intro y hy a
    calc ‖df y a‖ ≤ ‖fderivWithin ℝ F (s ×ˢ univ) (y, fieldShift ρ 0 a)‖ *
          ‖ContinuousLinearMap.inl ℝ E (V → ℝ)‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ ‖fderivWithin ℝ F (s ×ˢ univ) (y, fieldShift ρ 0 a)‖ * 1 :=
          mul_le_mul_of_nonneg_left (ContinuousLinearMap.norm_inl_le_one ℝ E (V → ℝ))
            (norm_nonneg _)
      _ ≤ B a := by rw [mul_one]; exact hnorm1 y hy a
  have hcont_pt : ∀ (y : E) (ρ' : ℝ), Continuous (fun a : V → ℝ ↦ (y, fieldShift ρ' 0 a)) :=
    fun y ρ' ↦ continuous_const.prodMk (continuous_fieldShift_base ρ' 0)
  have hBint0 : Integrable (fun a : V → ℝ ↦ C 0 * Real.exp (C 0 * Real.sqrt R * ‖a‖)) μ :=
    (hGEM V (C 0 * Real.sqrt R)).const_mul (C 0)
  have hint' : ∀ y ∈ s, Integrable (fun a ↦ F (y, fieldShift ρ 0 a)) μ ∧ Integrable (df y) μ := by
    intro y hy
    have hmeasF : AEStronglyMeasurable (fun a ↦ F (y, fieldShift ρ 0 a)) μ :=
      (hFS.continuousOn.comp_continuous (hcont_pt y ρ) (fun a ↦ ⟨hy, mem_univ _⟩)).aestronglyMeasurable
    have hbdF : ∀ a : V → ℝ, ‖F (y, fieldShift ρ 0 a)‖ ≤ C 0 * Real.exp (C 0 * Real.sqrt R * ‖a‖) := by
      intro a
      have hp : (y, fieldShift ρ 0 a) ∈ s ×ˢ (univ : Set (V → ℝ)) := ⟨hy, mem_univ _⟩
      have h1 := hCb 0 _ hp
      rw [norm_iteratedFDerivWithin_zero] at h1
      have h2 : C 0 * ‖fieldShift ρ 0 a‖ ≤ C 0 * Real.sqrt R * ‖a‖ := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (norm_fieldShift_zero_le hρ hρR a) (hC0 0)
      exact h1.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 h2) (hC0 0))
    exact ⟨Integrable.mono' hBint0 hmeasF (ae_of_all _ hbdF),
      Integrable.mono' hBint (hdfmeas y hy) (ae_of_all _ fun a ↦ hdfbd y hy a)⟩
  have hD := hRID (V → ℝ) E ℝ μ s hs (fun y a ↦ F (y, fieldShift ρ 0 a)) df B hBint
    (fun y hy ↦ hint' y hy) (fun y hy a ↦ ⟨hdiff y hy a, hdfbd y hy a⟩) x hx
  refine ⟨∫ a, df x a ∂μ, hD, fun v ↦ ?_⟩
  rw [ContinuousLinearMap.integral_apply (hint' x hx).2 v]
  rfl

end Aux

end

theorem main : SpinGlass.BP.GK.HeatAverageSlices := by
  intro hGEM hRID hHeat V E _ _ _ _ s R hs hint hR F hF
  have hFS := hF.1
  choose C hC0 hCb using hF.2
  have hval : ∀ z ∈ s ×ˢ (univ : Set (V → ℝ)), ‖F z‖ ≤ C 0 * Real.exp (C 0 * ‖z.2‖) := by
    intro z hz
    have h := hCb 0 z hz
    rwa [norm_iteratedFDerivWithin_zero] at h
  have hBint0 : Integrable (fun a : V → ℝ ↦ C 0 * Real.exp (C 0 * Real.sqrt R * ‖a‖))
      (standardGaussianVector V) :=
    (hGEM V (C 0 * Real.sqrt R)).const_mul (C 0)
  have hGdom : ∀ z ∈ Icc (0 : ℝ) R ×ˢ s, ∀ a : V → ℝ,
      ‖F (z.2, fieldShift z.1 0 a)‖ ≤ C 0 * Real.exp (C 0 * Real.sqrt R * ‖a‖) := by
    intro z hz a
    have hz1 : 0 ≤ z.1 ∧ z.1 ≤ R := hz.1
    have h := hval (z.2, fieldShift z.1 0 a) ⟨hz.2, mem_univ _⟩
    have h2 : C 0 * ‖fieldShift z.1 0 a‖ ≤ C 0 * Real.sqrt R * ‖a‖ := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (Aux.norm_fieldShift_zero_le hz1.1 hz1.2 a) (hC0 0)
    exact h.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 h2) (hC0 0))
  have hcontG : ContinuousOn (fun z : ℝ × E ↦ ∫ a, F (z.2, fieldShift z.1 0 a)
      ∂standardGaussianVector V) (Icc (0 : ℝ) R ×ˢ s) := by
    refine continuousOn_of_dominated (bound := fun a ↦ C 0 * Real.exp (C 0 * Real.sqrt R * ‖a‖))
      ?_ ?_ hBint0 ?_
    · intro z hz
      exact (hFS.continuousOn.comp_continuous
        (continuous_const.prodMk (Aux.continuous_fieldShift_base z.1 0))
        (fun a ↦ ⟨hz.2, mem_univ _⟩)).aestronglyMeasurable
    · intro z hz
      exact ae_of_all _ fun a ↦ hGdom z hz a
    · exact ae_of_all _ fun a ↦ hFS.continuousOn.comp
        (Aux.continuous_fieldShift_param (E := E) a).continuousOn
        (fun z hz ↦ ⟨hz.2, mem_univ _⟩)
  have hbdd : ∃ C' : ℝ, ∀ z ∈ Icc (0 : ℝ) R ×ˢ s, |heatAverage F z| ≤ C' := by
    refine ⟨∫ a, C 0 * Real.exp (C 0 * Real.sqrt R * ‖a‖) ∂standardGaussianVector V,
      fun z hz ↦ ?_⟩
    have h := norm_integral_le_of_norm_le hBint0 (ae_of_all _ fun a ↦ hGdom z hz a)
    rw [← Real.norm_eq_abs]
    exact h
  refine ⟨hcontG, hbdd, fun z hz ↦ ⟨?_, ?_⟩⟩
  · have hρ : 0 ≤ z.1 := hz.1.1
    have hρR : z.1 ≤ R := hz.1.2
    obtain ⟨D, hD, hDv⟩ := Aux.param_hasFDeriv hs hint hF hGEM hRID hρ hρR hz.2
    exact ⟨D, hD, fun v ↦ hDv v⟩
  · have hρ : 0 ≤ z.1 := hz.1.1
    have hsl := Aux.isHeatTest_slice hs hint hF hz.2
    have hdv := (hHeat V (fun w ↦ F (z.2, w)) hsl 0 z.1 hρ).2.2
    exact hdv.mono Icc_subset_Ici_self

end SpinGlass.W.GK010

end
