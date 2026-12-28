-- Modified for this formalization. See THIRD_PARTY_NOTICES.md.
module

public import Mathlib.Analysis.Fourier.FiniteAbelian.Orthogonality

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality

public section

open scoped BigOperators ComplexConjugate InnerProductSpace

namespace AddSubgroup

def orthogonalAnnihilator {G : Type*} [AddCommGroup G]
    (H : AddSubgroup G) : AddSubgroup (AddChar G ℂ) where
  carrier := {χ : AddChar G ℂ | ∀ h ∈ H, χ h = 1}
  zero_mem' h _ := AddChar.zero_apply h
  add_mem' {χ ψ} hχ hψ h hh := by rw [AddChar.add_apply, hχ h hh, hψ h hh, mul_one]
  neg_mem' {χ} hχ h hh := by rw [AddChar.neg_apply, hχ (-h) (H.neg_mem hh)]

theorem orthogonalAnnihilator_def {G : Type*} [AddCommGroup G] (H : AddSubgroup G) :
    (H.orthogonalAnnihilator : Set (AddChar G ℂ)) =
      {χ : AddChar G ℂ | ∀ h ∈ H, χ h = 1} := by
  rfl

@[simp, grind =]
theorem mem_orthogonalAnnihilator_iff {G : Type*} [AddCommGroup G]
    {H : AddSubgroup G} {χ : AddChar G ℂ} :
    χ ∈ H.orthogonalAnnihilator ↔ ∀ h ∈ H, χ h = 1 := by
  rfl

@[simp] theorem orthogonalAnnihilator_bot (G : Type*) [AddCommGroup G] :
    (⊥ : AddSubgroup G).orthogonalAnnihilator = ⊤ := by ext χ; simp

@[simp] theorem orthogonalAnnihilator_top {G : Type*} [AddCommGroup G] :
    (⊤ : AddSubgroup G).orthogonalAnnihilator = ⊥ := by ext χ; simp [DFunLike.ext_iff]

theorem orthogonalAnnihilator_antitone {G : Type*} [AddCommGroup G] :
    Antitone (orthogonalAnnihilator (G := G)) :=
  fun _ _ hle _ hχ x hx ↦ hχ x (hle hx)

end AddSubgroup

namespace AddChar

section Defs

variable {G E : Type*} [AddCommGroup G] [Fintype G]

section Module

variable [AddCommMonoid E] [Module ℂ E]

noncomputable def dft (f : G → E) (χ : AddChar G ℂ) : E :=
  ∑ x : G, χ (-x) • f x

theorem dft_def (f : G → E) :
    dft f = fun χ : AddChar G ℂ ↦ ∑ x : G, χ (-x) • f x := by rfl

@[simp, grind =] theorem dft_apply (f : G → E) (χ : AddChar G ℂ) :
    dft f χ = ∑ x : G, χ (-x) • f x := by rfl

@[simp]
theorem dft_zero : dft (0 : G → E) = 0 := by ext χ; simp

theorem dft_add (f g : G → E) : dft (f + g) = dft f + dft g := by
  ext χ; simp [Finset.sum_add_distrib, smul_add]

theorem dft_smul (c : ℂ) (f : G → E) : dft (c • f) = c • dft f := by
  ext χ; simp [Finset.smul_sum, smul_comm c]

theorem dft_apply_zero (f : G → E) : dft f 0 = ∑ x : G, f x := by simp

variable (G E) in

noncomputable def dftLM : (G → E) →ₗ[ℂ] AddChar G ℂ → E where
  toFun := dft
  map_add' := dft_add
  map_smul' := dft_smul

theorem dftLM_def : dftLM G E = ⟨⟨dft, dft_add⟩, dft_smul⟩ := by rfl

@[simp, grind =] theorem dftLM_apply (f : G → E) : dftLM G E f = dft f := by rfl

noncomputable def dftInv (F : AddChar G ℂ → E) (x : G) : E :=
  (Fintype.card G : ℂ)⁻¹ • ∑ χ : AddChar G ℂ, χ x • F χ

theorem dftInv_def (F : AddChar G ℂ → E) :
    dftInv F =
      fun x : G ↦ (Fintype.card G : ℂ)⁻¹ • ∑ χ : AddChar G ℂ, χ x • F χ := by rfl

@[simp, grind =] theorem dftInv_apply (F : AddChar G ℂ → E) (x : G) :
    dftInv F x = (Fintype.card G : ℂ)⁻¹ • ∑ χ : AddChar G ℂ, χ x • F χ := by rfl

@[simp]
theorem dftInv_zero : dftInv (0 : AddChar G ℂ → E) = 0 := by ext x; simp

theorem dftInv_add (F₁ F₂ : AddChar G ℂ → E) :
    dftInv (F₁ + F₂) = dftInv F₁ + dftInv F₂ := by
  ext x; simp [Finset.sum_add_distrib, smul_add]

theorem dftInv_smul (c : ℂ) (F : AddChar G ℂ → E) :
    dftInv (c • F) = c • dftInv F := by
  ext x; simp [Finset.smul_sum, smul_comm c]

theorem dftInv_apply_zero (F : AddChar G ℂ → E) :
    dftInv F 0 = (Fintype.card G : ℂ)⁻¹ • ∑ χ : AddChar G ℂ, F χ := by simp

variable (G E) in

noncomputable def dftInvLM : (AddChar G ℂ → E) →ₗ[ℂ] G → E where
  toFun := dftInv
  map_add' := dftInv_add
  map_smul' := dftInv_smul

theorem dftInvLM_def : dftInvLM G E = ⟨⟨dftInv, dftInv_add⟩, dftInv_smul⟩ := by rfl

@[simp, grind =] theorem dftInvLM_apply (F : AddChar G ℂ → E) : dftInvLM G E F = dftInv F := by rfl

end Module

section AddCommGroupModule

variable [AddCommGroup E] [Module ℂ E]

@[simp] theorem dft_neg (f : G → E) : dft (-f) = -dft f := (dftLM G E).map_neg f

theorem dft_sub (f g : G → E) : dft (f - g) = dft f - dft g := (dftLM G E).map_sub f g

@[simp] theorem dftInv_neg (F : AddChar G ℂ → E) : dftInv (-F) = -dftInv F :=
  (dftInvLM G E).map_neg F

theorem dftInv_sub (F₁ F₂ : AddChar G ℂ → E) :
    dftInv (F₁ - F₂) = dftInv F₁ - dftInv F₂ := (dftInvLM G E).map_sub F₁ F₂

theorem dft_translate (f : G → E) (x₀ : G) (χ : AddChar G ℂ) :
    dft (fun x ↦ f (x - x₀)) χ = χ (-x₀) • dft f χ := by
  rw [dft_apply, dft_apply, Finset.smul_sum]
  refine Fintype.sum_equiv (Equiv.subRight x₀) _ _ fun x ↦ ?_
  rw [Equiv.subRight_apply, smul_smul, ← map_add_eq_mul]
  congr 2; abel

theorem dft_char_smul (χ₀ : AddChar G ℂ) (f : G → E) (χ : AddChar G ℂ) :
    dft (fun x ↦ χ₀ x • f x) χ = dft f (χ - χ₀) := by
  rw [dft_apply, dft_apply]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [smul_smul, sub_apply, neg_neg, mul_comm]

end AddCommGroupModule

def discreteConv (f g : G → ℂ) (x : G) : ℂ :=
  ∑ y : G, f y * g (x - y)

theorem discreteConv_def (f g : G → ℂ) :
    discreteConv f g = fun x : G ↦ ∑ y : G, f y * g (x - y) := by rfl

@[simp, grind =] theorem discreteConv_apply (f g : G → ℂ) (x : G) :
    discreteConv f g x = ∑ y : G, f y * g (x - y) := by rfl

@[simp] theorem discreteConv_zero_left (g : G → ℂ) : discreteConv 0 g = 0 := by ext x; simp

@[simp] theorem discreteConv_zero_right (f : G → ℂ) : discreteConv f 0 = 0 := by ext x; simp

theorem discreteConv_comm (f g : G → ℂ) : discreteConv f g = discreteConv g f := by
  ext x; rw [discreteConv_apply, discreteConv_apply]
  refine Fintype.sum_equiv (Equiv.subLeft x) _ _ fun y ↦ ?_
  rw [Equiv.subLeft_apply, sub_sub_cancel, mul_comm]

end Defs

section InversionAndPlancherel

variable {G : Type*} [AddCommGroup G] [Fintype G]

theorem sum_star_mul_eq_ite {χ ψ : AddChar G ℂ} [Decidable (χ = ψ)] :
    ∑ z : G, star (χ z) * ψ z = if χ = ψ then (Fintype.card G : ℂ) else 0 := by
  classical
  have hterm (z : G) : star (χ z) * ψ z = (ψ - χ) z := by
    rw [sub_apply, map_neg_eq_inv, inv_apply_eq_conj, RCLike.star_def, mul_comm]
  simp_rw [hterm]
  rw [sum_eq_ite]
  by_cases h : χ = ψ
  · subst h; simp
  · have hsub : ψ - χ ≠ 0 := sub_ne_zero.mpr (Ne.symm h)
    simp [h, hsub]

theorem sum_char_star_mul_eq_ite {x y : G} [Decidable (x = y)] :
    ∑ χ : AddChar G ℂ, star (χ x) * χ y = if x = y then (Fintype.card G : ℂ) else 0 := by
  classical
  have hterm (χ : AddChar G ℂ) : star (χ x) * χ y = χ (y - x) := by
    rw [sub_eq_add_neg, map_add_eq_mul, map_neg_eq_inv, inv_apply_eq_conj, RCLike.star_def,
      mul_comm]
  simp_rw [hterm]
  rw [sum_apply_eq_ite]
  by_cases h : x = y
  · subst h; simp
  · have hsub : y - x ≠ 0 := sub_ne_zero.mpr (Ne.symm h)
    simp [h, hsub]

section VectorInversion

variable {E : Type*} [AddCommMonoid E] [Module ℂ E]

theorem dftInv_dft_apply (f : G → E) (x : G) : dftInv (dft f) x = f x := by
  classical
  have hcard : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp only [dftInv_apply, dft_apply, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  have hinner (y : G) :
      (∑ χ : AddChar G ℂ, ((Fintype.card G : ℂ)⁻¹ * (χ x * χ (-y))) • f y) =
        ((Fintype.card G : ℂ)⁻¹ * if y = x then (Fintype.card G : ℂ) else 0) • f y := by
    rw [← Finset.sum_smul, ← Finset.mul_sum, ← sum_char_star_mul_eq_ite (x := y) (y := x)]
    congr 2
    refine Finset.sum_congr rfl fun χ _ ↦ ?_
    rw [map_neg_eq_inv, inv_apply_eq_conj, RCLike.star_def, mul_comm]
  simp_rw [hinner]
  have hsum :
      ∑ y : G,
          ((Fintype.card G : ℂ)⁻¹ * if y = x then (Fintype.card G : ℂ) else 0) • f y =
        ((Fintype.card G : ℂ)⁻¹ * (Fintype.card G : ℂ)) • f x := by
    rw [Finset.sum_eq_single x]
    · simp
    · intro y _ hyx; simp [hyx]
    · intro hmem; exact absurd (Finset.mem_univ x) hmem
  rw [hsum, inv_mul_cancel₀ hcard, one_smul]

@[simp]
theorem dftInv_dft (f : G → E) : dftInv (dft f) = f :=
  funext (dftInv_dft_apply f)

theorem dft_dftInv_apply (F : AddChar G ℂ → E) (ψ : AddChar G ℂ) :
    dft (dftInv F) ψ = F ψ := by
  classical
  have hcard : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp only [dft_apply, dftInv_apply, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  have hinner (χ : AddChar G ℂ) :
      (∑ x : G, (ψ (-x) * ((Fintype.card G : ℂ)⁻¹ * χ x)) • F χ) =
        ((Fintype.card G : ℂ)⁻¹ * if ψ = χ then (Fintype.card G : ℂ) else 0) • F χ := by
    have hpull : (∑ x : G, ψ (-x) * ((Fintype.card G : ℂ)⁻¹ * χ x)) =
        (Fintype.card G : ℂ)⁻¹ * ∑ x : G, star (ψ x) * χ x := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [map_neg_eq_inv, inv_apply_eq_conj, RCLike.star_def]
      ring
    rw [← Finset.sum_smul, hpull, sum_star_mul_eq_ite (χ := ψ) (ψ := χ)]
  simp_rw [hinner]
  have hsum :
      ∑ χ : AddChar G ℂ,
          ((Fintype.card G : ℂ)⁻¹ * if ψ = χ then (Fintype.card G : ℂ) else 0) • F χ =
        ((Fintype.card G : ℂ)⁻¹ * (Fintype.card G : ℂ)) • F ψ := by
    rw [Finset.sum_eq_single ψ]
    · simp
    · intro χ _ hχψ; simp [Ne.symm hχψ]
    · intro hmem; exact absurd (Finset.mem_univ ψ) hmem
  rw [hsum, inv_mul_cancel₀ hcard, one_smul]

@[simp]
theorem dft_dftInv (F : AddChar G ℂ → E) : dft (dftInv F) = F :=
  funext (dft_dftInv_apply F)

variable (G E) in

noncomputable def dftLinearEquiv : (G → E) ≃ₗ[ℂ] AddChar G ℂ → E where
  toLinearMap := dftLM G E
  invFun := dftInv
  left_inv := dftInv_dft
  right_inv := dft_dftInv

theorem dftLinearEquiv_def : (dftLinearEquiv G E).toLinearMap = dftLM G E := by rfl

@[simp, grind =] theorem dftLinearEquiv_apply (f : G → E) :
    dftLinearEquiv G E f = dft f := by rfl

@[simp, grind =] theorem dftLinearEquiv_symm_apply (F : AddChar G ℂ → E) :
    (dftLinearEquiv G E).symm F = dftInv F := by rfl

theorem dft_injective : Function.Injective (dft : (G → E) → AddChar G ℂ → E) :=
  (dftLinearEquiv G E).injective

theorem dftInv_injective : Function.Injective (dftInv : (AddChar G ℂ → E) → G → E) :=
  (dftLinearEquiv G E).symm.injective

end VectorInversion

section ParsevalPlancherel

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

theorem sum_inner_dft_eq (f g : G → E) :
    ∑ χ : AddChar G ℂ, ⟪dft f χ, dft g χ⟫_ℂ =
      (Fintype.card G : ℂ) * ∑ x : G, ⟪f x, g x⟫_ℂ := by
  classical
  have hexpand (χ : AddChar G ℂ) :
      ⟪dft f χ, dft g χ⟫_ℂ =
        ∑ x : G, ∑ y : G, (star (χ (-x)) * χ (-y)) * ⟪f x, g y⟫_ℂ := by
    rw [dft_apply, dft_apply, sum_inner]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [inner_sum]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [inner_smul_left, inner_smul_right, RCLike.star_def, mul_assoc]
  simp_rw [hexpand]
  have hswap :
      ∑ χ : AddChar G ℂ, ∑ x : G, ∑ y : G,
          (star (χ (-x)) * χ (-y)) * ⟪f x, g y⟫_ℂ =
        ∑ x : G, ∑ y : G,
          (∑ χ : AddChar G ℂ, star (χ (-x)) * χ (-y)) * ⟪f x, g y⟫_ℂ := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [Finset.sum_mul]
  rw [hswap]
  have horth (x y : G) :
      (∑ χ : AddChar G ℂ, star (χ (-x)) * χ (-y)) =
        if x = y then (Fintype.card G : ℂ) else 0 := by
    rw [sum_char_star_mul_eq_ite (x := -x) (y := -y)]
    simp [neg_inj]
  simp_rw [horth]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  simp

theorem sum_norm_dft_sq_eq (f : G → E) :
    ∑ χ : AddChar G ℂ, ‖dft f χ‖ ^ 2 =
      (Fintype.card G : ℝ) * ∑ x : G, ‖f x‖ ^ 2 := by
  have h := sum_inner_dft_eq f f
  have h1 : (∑ χ : AddChar G ℂ, ⟪dft f χ, dft f χ⟫_ℂ) =
      ((∑ χ : AddChar G ℂ, ‖dft f χ‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun χ _ ↦ ?_
    rw [inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal, Complex.ofReal_pow]
  have h2 : (Fintype.card G : ℂ) * ∑ x : G, ⟪f x, f x⟫_ℂ =
      (((Fintype.card G : ℝ) * ∑ x : G, ‖f x‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_mul, Complex.ofReal_natCast, Complex.ofReal_sum]
    congr 1
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal, Complex.ofReal_pow]
  rw [h1, h2] at h
  exact Complex.ofReal_injective h

end ParsevalPlancherel

theorem dft_discreteConv_apply (f g : G → ℂ) (χ : AddChar G ℂ) :
    dft (discreteConv f g) χ = dft f χ * dft g χ := by
  rw [dft_apply, dft_apply, dft_apply, Finset.sum_mul_sum]
  simp_rw [discreteConv_apply, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ ↦ Fintype.sum_equiv (Equiv.subRight y) _ _ fun z ↦ ?_
  have hz : -z = -y + -(z - y) := by abel
  rw [Equiv.subRight_apply, hz, map_add_eq_mul]
  ring

@[simp]
theorem dft_discreteConv (f g : G → ℂ) :
    dft (discreteConv f g) = dft f * dft g :=
  funext (dft_discreteConv_apply f g)

end InversionAndPlancherel
end AddChar
