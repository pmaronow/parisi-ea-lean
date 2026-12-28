-- Modified for this formalization. See THIRD_PARTY_NOTICES.md.
module

/- SPDX-License-Identifier: Apache-2.0 -/

public import Parisi.Vendor.Scalar.SpinGlassOrder.BP.GK.Statements
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

@[expose] public section

namespace SpinGlass.W.GK015

open Filter MeasureTheory Set
open scoped BigOperators Classical ContDiff ENNReal NNReal Topology

noncomputable section

section Scores

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {Ω : Type} [Fintype Ω]

def scoreSum (ℓ : Ω → E →L[ℝ] ℝ) (x : E) : ℝ :=
  ∑ σ, Real.exp (ℓ σ x)

def scoreWeight (ℓ : Ω → E →L[ℝ] ℝ) (x : E) (σ : Ω) : ℝ :=
  Real.exp (ℓ σ x) / scoreSum ℓ x

def scoreWeightSum (ℓ : Ω → E →L[ℝ] ℝ) (x h : E) : ℝ :=
  ∑ σ, scoreWeight ℓ x σ * Real.exp (ℓ σ h)

variable [Nonempty Ω]

theorem scoreSum_pos (ℓ : Ω → E →L[ℝ] ℝ) (x : E) : 0 < scoreSum ℓ x :=
  Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty

theorem scoreWeight_nonneg (ℓ : Ω → E →L[ℝ] ℝ) (x : E) (σ : Ω) : 0 ≤ scoreWeight ℓ x σ :=
  div_nonneg (Real.exp_pos _).le (scoreSum_pos ℓ x).le

theorem scoreWeight_sum (ℓ : Ω → E →L[ℝ] ℝ) (x : E) : ∑ σ, scoreWeight ℓ x σ = 1 := by
  unfold scoreWeight
  rw [← Finset.sum_div]
  exact div_self (scoreSum_pos ℓ x).ne'

theorem scoreWeightSum_zero (ℓ : Ω → E →L[ℝ] ℝ) (x : E) : scoreWeightSum ℓ x 0 = 1 := by
  unfold scoreWeightSum
  simp only [map_zero, Real.exp_zero, mul_one]
  exact scoreWeight_sum ℓ x

theorem scoreWeightSum_pos (ℓ : Ω → E →L[ℝ] ℝ) (x h : E) : 0 < scoreWeightSum ℓ x h := by
  unfold scoreWeightSum
  exact Finset.sum_pos (fun σ _ ↦ mul_pos (lt_of_le_of_ne (scoreWeight_nonneg ℓ x σ)
    (by
      intro h0
      have : scoreWeight ℓ x σ = 0 := h0.symm
      unfold scoreWeight at this
      have hz := (scoreSum_pos ℓ x).ne'
      simp only [div_eq_zero_iff, Real.exp_ne_zero, hz, or_false] at this)) (Real.exp_pos _))
    Finset.univ_nonempty

theorem scoreSum_translate (ℓ : Ω → E →L[ℝ] ℝ) (x y : E) :
    scoreSum ℓ y = scoreSum ℓ x * scoreWeightSum ℓ x (y - x) := by
  unfold scoreWeightSum scoreSum
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  have hz := (scoreSum_pos ℓ x).ne'
  have hsplit : ℓ σ y = ℓ σ x + ℓ σ (y - x) := by
    rw [← map_add]
    congr 1
    abel
  unfold scoreWeight scoreSum
  rw [hsplit, Real.exp_add]
  field_simp

theorem norm_iteratedFDeriv_exp_score_le (ℓ : E →L[ℝ] ℝ) (i : ℕ) :
    ‖iteratedFDeriv ℝ i (fun h ↦ Real.exp (ℓ h)) 0‖ ≤ ‖ℓ‖ ^ i := by
  have hcomp : (fun h ↦ Real.exp (ℓ h)) = Real.exp ∘ ℓ := rfl
  rw [hcomp, ContinuousLinearMap.iteratedFDeriv_comp_right ℓ
    (Real.contDiff_exp (n := (i : WithTop ℕ∞))) 0 le_rfl]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  have hexp : ‖iteratedFDeriv ℝ i Real.exp (ℓ 0)‖ ≤ 1 := by
    rw [map_zero, norm_iteratedFDeriv_eq_norm_iteratedDeriv]
    have : iteratedDeriv i Real.exp = Real.exp := by
      rw [iteratedDeriv_eq_iterate, Real.iter_deriv_exp]
    rw [this, Real.exp_zero, norm_one]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  calc ‖iteratedFDeriv ℝ i Real.exp (ℓ 0)‖ * ‖ℓ‖ ^ i ≤ 1 * ‖ℓ‖ ^ i := by
        gcongr
    _ = ‖ℓ‖ ^ i := one_mul _

theorem norm_iteratedFDeriv_scoreWeightSum_le (ℓ : Ω → E →L[ℝ] ℝ) (x : E) (i : ℕ) :
    ‖iteratedFDeriv ℝ i (fun h ↦ scoreWeightSum ℓ x h) 0‖ ≤
      ∑ σ, scoreWeight ℓ x σ * ‖ℓ σ‖ ^ i := by
  set f : Ω → E → ℝ := fun σ h ↦ scoreWeight ℓ x σ • Real.exp (ℓ σ h) with hf
  have hfun : (fun h ↦ scoreWeightSum ℓ x h) = fun h ↦ ∑ σ ∈ Finset.univ, f σ h := by
    funext h
    simp [hf, scoreWeightSum, smul_eq_mul]
  have hdiff : ∀ σ ∈ (Finset.univ : Finset Ω), ContDiff ℝ i (f σ) := fun σ _ ↦
    ((Real.contDiff_exp (n := (i : WithTop ℕ∞))).comp (ℓ σ).contDiff).const_smul _
  rw [hfun, iteratedFDeriv_sum hdiff, Finset.sum_apply]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun σ _ ↦ ?_)
  have hcd : ContDiffAt ℝ i (Real.exp ∘ ℓ σ) 0 :=
    ((Real.contDiff_exp (n := (i : WithTop ℕ∞))).comp (ℓ σ).contDiff).contDiffAt
  have hkey : (fun h ↦ scoreWeight ℓ x σ • Real.exp (ℓ σ h)) =
      fun h ↦ scoreWeight ℓ x σ • (Real.exp ∘ ℓ σ) h := rfl
  show ‖iteratedFDeriv ℝ i (fun h ↦ scoreWeight ℓ x σ • Real.exp (ℓ σ h)) 0‖ ≤ _
  rw [hkey, iteratedFDeriv_const_smul_apply' hcd, norm_smul,
    Real.norm_of_nonneg (scoreWeight_nonneg ℓ x σ)]
  have hT := norm_iteratedFDeriv_exp_score_le (ℓ σ) i
  have hw := scoreWeight_nonneg ℓ x σ
  exact mul_le_mul_of_nonneg_left hT hw

theorem iteratedFDeriv_const_add_eq {H : E → ℝ} (c : ℝ) {n : ℕ} (hn : n ≠ 0)
    (hH : ContDiff ℝ n H) :
    iteratedFDeriv ℝ n (fun y ↦ c + H y) = iteratedFDeriv ℝ n H := by
  funext y
  have hadd : (fun y ↦ c + H y) = (fun _ : E ↦ c) + H := rfl
  rw [hadd, iteratedFDeriv_add_apply (contDiff_const.contDiffAt) (hH.contDiffAt),
    iteratedFDeriv_const_of_ne hn, Pi.zero_apply, zero_add]

omit [Nonempty Ω] in
theorem contDiff_scoreWeightSum (ℓ : Ω → E →L[ℝ] ℝ) (x : E) :
    ContDiff ℝ ∞ (scoreWeightSum ℓ x) := by
  unfold scoreWeightSum
  exact ContDiff.sum fun σ _ ↦
    contDiff_const.mul ((Real.contDiff_exp (n := ∞)).comp (ℓ σ).contDiff)

theorem contDiff_log_scoreSum (ℓ : Ω → E →L[ℝ] ℝ) :
    ContDiff ℝ ∞ (fun y ↦ Real.log (scoreSum ℓ y)) := by
  have hZ : ContDiff ℝ ∞ (scoreSum ℓ) := by
    unfold scoreSum
    exact ContDiff.sum fun σ _ ↦ (Real.contDiff_exp (n := ∞)).comp (ℓ σ).contDiff
  exact hZ.log fun y ↦ (scoreSum_pos ℓ y).ne'

theorem scoreLog_iteratedFDeriv_bound (ℓ : Ω → E →L[ℝ] ℝ) (n : ℕ) (hn : 1 ≤ n) :
    ∃ C : ℝ, ∀ x : E, ‖iteratedFDeriv ℝ n (fun y ↦ Real.log (scoreSum ℓ y)) x‖ ≤ C := by
  set D : ℝ := 1 + ∑ σ, ‖ℓ σ‖ with hD_def
  set Clog : ℝ := ∑ i ∈ Finset.range (n + 1), ‖iteratedFDerivWithin ℝ i Real.log (Ioi 0) 1‖
    with hClog
  refine ⟨(Nat.factorial n : ℝ) * Clog * D ^ n, fun x ↦ ?_⟩
  have hle : ∀ σ, ‖ℓ σ‖ ≤ D := fun σ ↦ by
    have h := Finset.single_le_sum (f := fun σ ↦ ‖ℓ σ‖) (fun _ _ ↦ norm_nonneg _)
      (Finset.mem_univ σ)
    have h0 : (0 : ℝ) ≤ 1 := zero_le_one
    linarith
  have hlog : ContDiffOn ℝ ∞ Real.log (Ioi 0) :=
    Real.contDiffOn_log.mono fun y (hy : 0 < y) ↦ hy.ne'
  have hst : MapsTo (scoreWeightSum ℓ x) univ (Ioi 0) := fun h _ ↦ scoreWeightSum_pos ℓ x h
  have hC : ∀ i, i ≤ n → ‖iteratedFDerivWithin ℝ i Real.log (Ioi 0) (scoreWeightSum ℓ x 0)‖ ≤ Clog := by
    intro i hi
    rw [scoreWeightSum_zero]
    exact Finset.single_le_sum (f := fun i ↦ ‖iteratedFDerivWithin ℝ i Real.log (Ioi 0) 1‖)
      (fun _ _ ↦ norm_nonneg _) (Finset.mem_range.2 (Nat.lt_succ_of_le hi))
  have hD : ∀ i, 1 ≤ i → i ≤ n → ‖iteratedFDerivWithin ℝ i (scoreWeightSum ℓ x) univ 0‖ ≤ D ^ i := by
    intro i _ _
    rw [iteratedFDerivWithin_univ]
    refine (norm_iteratedFDeriv_scoreWeightSum_le ℓ x i).trans ?_
    calc ∑ σ, scoreWeight ℓ x σ * ‖ℓ σ‖ ^ i
        ≤ ∑ σ, scoreWeight ℓ x σ * D ^ i :=
          Finset.sum_le_sum fun σ _ ↦
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hle σ) i)
              (scoreWeight_nonneg ℓ x σ)
      _ = (∑ σ, scoreWeight ℓ x σ) * D ^ i := by rw [Finset.sum_mul]
      _ = D ^ i := by rw [scoreWeight_sum, one_mul]
  have hG := norm_iteratedFDerivWithin_comp_le (𝕜 := ℝ) (g := Real.log)
    (f := scoreWeightSum ℓ x) (N := ∞) hlog
    (contDiff_scoreWeightSum ℓ x).contDiffOn (by exact_mod_cast le_top) isOpen_Ioi.uniqueDiffOn
    uniqueDiffOn_univ hst (mem_univ _) hC hD
  rw [iteratedFDerivWithin_univ] at hG

  have hF : (fun y ↦ Real.log (scoreSum ℓ y)) =
      fun y ↦ Real.log (scoreSum ℓ x) + (Real.log ∘ scoreWeightSum ℓ x) (y - x) := by
    funext y
    simp only [Function.comp_apply]
    rw [scoreSum_translate ℓ x y, Real.log_mul (scoreSum_pos ℓ x).ne'
      (scoreWeightSum_pos ℓ x (y - x)).ne']
  have hGc : ContDiff ℝ ∞ (Real.log ∘ scoreWeightSum ℓ x) :=
    (contDiff_scoreWeightSum ℓ x).log fun h ↦ (scoreWeightSum_pos ℓ x h).ne'
  have hn0 : n ≠ 0 := by omega
  have hH : ContDiff ℝ n (fun y ↦ (Real.log ∘ scoreWeightSum ℓ x) (y - x)) :=
    ((hGc.comp (contDiff_id.sub contDiff_const)).of_le (by exact_mod_cast le_top))
  rw [hF, iteratedFDeriv_const_add_eq (H := fun y ↦ (Real.log ∘ scoreWeightSum ℓ x) (y - x))
    _ hn0 hH]
  have hshift := congrFun (iteratedFDeriv_comp_sub' (𝕜 := ℝ) (f := Real.log ∘ scoreWeightSum ℓ x) n x) x
  simp only [sub_self] at hshift
  rw [hshift]
  exact hG

end Scores

section Terminal

def coeffScore (V : Type) [Fintype V] (σ : SpinGlass.Config V) :
    SpinGlass.BP.GK.Coefficients V →L[ℝ] ℝ :=
  (∑ e : SpinGlass.Bond V,
      (SpinGlass.spin σ e.val.out.1 * SpinGlass.spin σ e.val.out.2) •
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : SpinGlass.Bond V ↦ ℝ) e).comp
          (ContinuousLinearMap.fst ℝ (SpinGlass.Bond V → ℝ) (V → ℝ)))) +
    ∑ x : V, SpinGlass.spin σ x •
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ ℝ) x).comp
        (ContinuousLinearMap.snd ℝ (SpinGlass.Bond V → ℝ) (V → ℝ)))

theorem finiteExponent_sumElim {V : Type} [Fintype V] (σ : SpinGlass.Config V)
    (bx : SpinGlass.BP.GK.Coefficients V) :
    SpinGlass.finiteExponent (Sum.elim bx.1 bx.2) σ = coeffScore V σ bx := by
  simp [SpinGlass.finiteExponent, SpinGlass.fieldValue, coeffScore, Sum.elim_inl, Sum.elim_inr,
    smul_eq_mul]
  congr 1 <;> refine Finset.sum_congr rfl fun _ _ ↦ by ring

theorem finitePartition_sumElim {V : Type} [Fintype V]
    (bx : SpinGlass.BP.GK.Coefficients V) :
    SpinGlass.finitePartition (Sum.elim bx.1 bx.2) = scoreSum (coeffScore V) bx := by
  unfold SpinGlass.finitePartition scoreSum
  simp only [finiteExponent_sumElim]

end Terminal

theorem main : SpinGlass.BP.GK.TerminalPositiveDerivatives := by
  unfold SpinGlass.BP.GK.TerminalPositiveDerivatives SpinGlass.BP.GK.BoundedPositiveDerivativesOn
  intro V _
  have : Nonempty (SpinGlass.Config V) := ⟨fun _ ↦ true⟩
  have hfun : (fun bx : SpinGlass.BP.GK.Coefficients V ↦
      Real.log (SpinGlass.finitePartition (Sum.elim bx.1 bx.2))) =
      fun bx ↦ Real.log (scoreSum (coeffScore V) bx) := by
    funext bx
    rw [finitePartition_sumElim]
  refine ⟨?_, ?_⟩
  · rw [hfun]
    exact (contDiff_log_scoreSum (coeffScore V)).contDiffOn
  · intro n hn
    obtain ⟨C, hC⟩ := scoreLog_iteratedFDeriv_bound (coeffScore V) n hn
    refine ⟨C, fun x _ ↦ ?_⟩
    rw [iteratedFDerivWithin_univ, hfun]
    exact hC x

end

end SpinGlass.W.GK015
