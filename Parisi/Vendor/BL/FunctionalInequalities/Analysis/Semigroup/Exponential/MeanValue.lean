-- Modified for this formalization. See THIRD_PARTY_NOTICES.md.
module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.SpecialFunctions.Exponential

@[expose] public section

noncomputable section

namespace FunctionalInequalities.Analysis.Semigroup

section MeanValue

variable {H₀ : Type*} [NormedAddCommGroup H₀] [NormedSpace ℝ H₀] [CompleteSpace H₀]

theorem hasDerivAt_exp_neg_smul_path (A : H₀ →L[ℝ] H₀) (f : H₀) (τ : ℝ) :
    HasDerivAt (fun σ : ℝ => NormedSpace.exp (-σ • A) f - f + σ • A f)
      (-(NormedSpace.exp (-τ • A) (A f)) + A f) τ := by
  have hswap : ∀ σ : ℝ, NormedSpace.exp (-σ • A) = NormedSpace.exp (σ • (-A)) := by
    intro σ
    rw [neg_smul, ← smul_neg]
  have hfun :
    (fun σ : ℝ => NormedSpace.exp (-σ • A) f - f + σ • A f) = fun σ : ℝ =>
      NormedSpace.exp (σ • (-A)) f - f + σ • A f := by
    funext σ
    rw [hswap]
  have hc :
    HasDerivAt (fun σ : ℝ => NormedSpace.exp (σ • (-A))) (NormedSpace.exp (τ • (-A)) * (-A))
      τ :=
    hasDerivAt_exp_smul_const (𝕂 := ℝ) (-A) τ
  have hu :
    HasDerivAt (fun σ : ℝ => NormedSpace.exp (σ • (-A)) f) (-(NormedSpace.exp (τ • (-A)) (A f)))
      τ := by
    have h := hc.clm_apply (hasDerivAt_const τ f)
    simpa using h
  have hs : HasDerivAt (fun σ : ℝ => σ • A f) (A f) τ := by
    have h := (hasDerivAt_id τ).smul_const (A f)
    simpa using h
  rw [hfun]
  refine ((hu.sub_const f).add hs).congr_deriv ?_
  rw [hswap]

theorem norm_exp_neg_smul_sub_add_smul_le (A : H₀ →L[ℝ] H₀) (f : H₀) {t : ℝ} (ht : 0 ≤ t)
    {C : ℝ} (hC : ∀ τ ∈ Set.Icc 0 t, ‖NormedSpace.exp (-τ • A) (A f) - A f‖ ≤ C) :
    ‖NormedSpace.exp (-t • A) f - f + t • A f‖ ≤ C * t := by
  have hbd : ∀ τ ∈ Set.Ico (0 : ℝ) t, ‖-(NormedSpace.exp (-τ • A) (A f)) + A f‖ ≤ C := by
    intro τ hτ
    have hrw :
      -(NormedSpace.exp (-τ • A) (A f)) + A f = -(NormedSpace.exp (-τ • A) (A f) - A f) := by
      abel
    rw [hrw, norm_neg]
    exact hC τ ⟨hτ.1, hτ.2.le⟩
  have hmvt :=
    norm_image_sub_le_of_norm_deriv_le_segment' (f := fun σ : ℝ =>
      NormedSpace.exp (-σ • A) f - f + σ • A f) (f' := fun τ : ℝ =>
      -(NormedSpace.exp (-τ • A) (A f)) + A f) (C := C)
      (fun x _ => (hasDerivAt_exp_neg_smul_path A f x).hasDerivWithinAt) hbd t
      (Set.right_mem_Icc.mpr ht)
  simp only [neg_zero, zero_smul, NormedSpace.exp_zero, one_apply_eq_self, sub_self, add_zero,
    sub_zero] at hmvt
  exact hmvt

end MeanValue

end FunctionalInequalities.Analysis.Semigroup
