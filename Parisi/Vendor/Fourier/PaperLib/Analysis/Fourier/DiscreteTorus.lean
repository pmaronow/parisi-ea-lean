-- Modified for this formalization. See THIRD_PARTY_NOTICES.md.
module

public import Parisi.Vendor.Fourier.PaperLib.Analysis.Fourier.FiniteAbelian
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar

import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality

public section

open scoped BigOperators ComplexConjugate InnerProductSpace Matrix

namespace ZMod

section Characters

variable {ι : Type*} [Fintype ι]

noncomputable def piAddChar (N : ℕ) [NeZero N] (m : ι → ZMod N) :
    AddChar (ι → ZMod N) ℂ where
  toFun s := ZMod.stdAddChar (m ⬝ᵥ s)
  map_zero_eq_one' := by simp
  map_add_eq_mul' s t := by rw [dotProduct_add, AddChar.map_add_eq_mul]

theorem piAddChar_def (N : ℕ) [NeZero N] (m : ι → ZMod N) :
    (piAddChar N m : (ι → ZMod N) → ℂ) = fun s ↦ ZMod.stdAddChar (m ⬝ᵥ s) := by rfl

@[simp, grind =]
theorem piAddChar_apply (N : ℕ) [NeZero N] (m s : ι → ZMod N) :
    piAddChar N m s = ZMod.stdAddChar (m ⬝ᵥ s) := by rfl

theorem piAddChar_eq_exp (N : ℕ) [NeZero N] (m s : ι → ZMod N) :
    piAddChar N m s =
      Complex.exp (2 * Real.pi * Complex.I *
        ((∑ i : ι, (m i).val * (s i).val : ℕ) : ℂ) / (N : ℂ)) := by
  have hdot : m ⬝ᵥ s = (((∑ i : ι, (m i).val * (s i).val : ℕ) : ℤ) : ZMod N) := by
    rw [Int.cast_natCast]
    simp only [dotProduct, Nat.cast_sum, Nat.cast_mul, ZMod.natCast_zmod_val]
  rw [piAddChar_apply, hdot, ZMod.stdAddChar_coe, Int.cast_natCast]

@[simp] theorem piAddChar_zero_left (N : ℕ) [NeZero N] : piAddChar (ι := ι) N 0 = 0 := by
  ext s; simp

theorem piAddChar_zero_right (N : ℕ) [NeZero N] (m : ι → ZMod N) : piAddChar N m 0 = 1 := by simp

theorem piAddChar_symm (N : ℕ) [NeZero N] (m s : ι → ZMod N) :
    piAddChar N m s = piAddChar N s m := by
  rw [piAddChar_apply, piAddChar_apply, dotProduct_comm]

theorem piAddChar_add_left (N : ℕ) [NeZero N] (m₁ m₂ : ι → ZMod N) :
    piAddChar N (m₁ + m₂) = piAddChar N m₁ + piAddChar N m₂ := by
  ext s
  rw [AddChar.add_apply, piAddChar_apply, piAddChar_apply, piAddChar_apply, add_dotProduct,
    AddChar.map_add_eq_mul]

theorem piAddChar_neg_left (N : ℕ) [NeZero N] (m : ι → ZMod N) :
    piAddChar N (-m) = -piAddChar N m := by
  ext s
  rw [AddChar.neg_apply, piAddChar_apply, piAddChar_apply, neg_dotProduct, dotProduct_neg]

theorem norm_piAddChar (N : ℕ) [NeZero N] (m s : ι → ZMod N) : ‖piAddChar N m s‖ = 1 :=
  (piAddChar N m).norm_apply s

theorem star_piAddChar (N : ℕ) [NeZero N] (m s : ι → ZMod N) :
    star (piAddChar N m s) = piAddChar N (-m) s := by
  rw [RCLike.star_def, ← AddChar.inv_apply_eq_conj, ← AddChar.map_neg_eq_inv, piAddChar_apply,
    piAddChar_apply, dotProduct_neg, neg_dotProduct]

theorem piAddChar_injective (N : ℕ) [NeZero N] : Function.Injective (piAddChar (ι := ι) N) := by
  classical
  intro m₁ m₂ h
  ext i
  have hi := DFunLike.congr_fun h (Pi.single i 1)
  simp only [piAddChar_apply, dotProduct_single, mul_one] at hi
  exact ZMod.injective_stdAddChar hi

end Characters

section CharactersEquiv

private noncomputable def piAddCharHom (ι : Type*) [Fintype ι] (N : ℕ) [NeZero N] :
    (ι → ZMod N) →+ AddChar (ι → ZMod N) ℂ where
  toFun := piAddChar N
  map_zero' := piAddChar_zero_left N
  map_add' := piAddChar_add_left N

private lemma piAddCharHom_bijective (ι : Type*) [Fintype ι] (N : ℕ) [NeZero N] :
    Function.Bijective (piAddCharHom ι N) := by
  classical
  rw [Fintype.bijective_iff_injective_and_card]
  exact ⟨piAddChar_injective N, AddChar.card_eq.symm⟩

noncomputable def piAddCharEquiv (ι : Type*) [Fintype ι] (N : ℕ) [NeZero N] :
    (ι → ZMod N) ≃+ AddChar (ι → ZMod N) ℂ :=
  AddEquiv.ofBijective (piAddCharHom ι N) (piAddCharHom_bijective ι N)

theorem piAddCharEquiv_def (ι : Type*) [Fintype ι] (N : ℕ) [NeZero N] :
    (piAddCharEquiv ι N : (ι → ZMod N) → AddChar (ι → ZMod N) ℂ) = piAddChar N := by rfl

@[simp, grind =]
theorem piAddCharEquiv_apply (ι : Type*) [Fintype ι] (N : ℕ) [NeZero N] (m : ι → ZMod N) :
    piAddCharEquiv ι N m = piAddChar N m := by rfl

@[simp] theorem piAddCharEquiv_symm_piAddChar {ι : Type*} [Fintype ι] (N : ℕ) [NeZero N]
    (m : ι → ZMod N) : (piAddCharEquiv ι N).symm (piAddChar N m) = m :=
  (piAddCharEquiv ι N).symm_apply_apply m

@[simp] theorem piAddChar_piAddCharEquiv_symm {ι : Type*} [Fintype ι] (N : ℕ) [NeZero N]
    (χ : AddChar (ι → ZMod N) ℂ) : piAddChar N ((piAddCharEquiv ι N).symm χ) = χ :=
  (piAddCharEquiv ι N).apply_symm_apply χ

end CharactersEquiv

section DiscreteFourier

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {N : ℕ} [NeZero N]

noncomputable def piDFT (f : (ι → ZMod N) → ℂ) (m : ι → ZMod N) : ℂ :=
  AddChar.dft f (piAddChar N m)

noncomputable def piIDFT (g : (ι → ZMod N) → ℂ) (n : ι → ZMod N) : ℂ :=
  AddChar.dftInv (fun χ ↦ g ((piAddCharEquiv ι N).symm χ)) n

theorem piDFT_def (f : (ι → ZMod N) → ℂ) :
    piDFT f = fun m ↦ AddChar.dft f (piAddChar N m) := by rfl

@[simp, grind =]
theorem piDFT_apply (f : (ι → ZMod N) → ℂ) (m : ι → ZMod N) :
    piDFT f m = ∑ s : ι → ZMod N, star (piAddChar N m s) * f s := by
  change AddChar.dft f (piAddChar N m) = _
  rw [AddChar.dft_apply]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [smul_eq_mul, star_piAddChar, piAddChar_apply, piAddChar_apply, neg_dotProduct, dotProduct_neg]

theorem piDFT_apply_stdAddChar (f : (ι → ZMod N) → ℂ) (m : ι → ZMod N) :
    piDFT f m = ∑ s : ι → ZMod N, ZMod.stdAddChar (-(m ⬝ᵥ s)) * f s := by
  rw [piDFT_apply]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [star_piAddChar, piAddChar_apply, neg_dotProduct]

theorem piDFT_apply_exp (f : (ι → ZMod N) → ℂ) (m : ι → ZMod N) :
    piDFT f m =
      ∑ s : ι → ZMod N,
        f s * Complex.exp (-2 * Real.pi * Complex.I *
          ((∑ i : ι, (m i).val * (s i).val : ℕ) : ℂ) / (N : ℂ)) := by
  rw [piDFT_apply_stdAddChar]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  have hneg : -(m ⬝ᵥ s) = ((-((∑ i : ι, (m i).val * (s i).val : ℕ) : ℤ) : ℤ) : ZMod N) := by
    rw [Int.cast_neg, Int.cast_natCast]
    simp only [dotProduct, Nat.cast_sum, Nat.cast_mul, ZMod.natCast_zmod_val]
  rw [hneg, ZMod.stdAddChar_coe, mul_comm]
  congr 2
  push_cast
  ring

theorem piIDFT_def (g : (ι → ZMod N) → ℂ) :
    piIDFT g = AddChar.dftInv (fun χ ↦ g ((piAddCharEquiv ι N).symm χ)) := by rfl

@[simp, grind =]
theorem piIDFT_apply_sum (g : (ι → ZMod N) → ℂ) (n : ι → ZMod N) :
    piIDFT g n = ((N : ℂ) ^ Fintype.card ι)⁻¹ * ∑ l : ι → ZMod N, g l * piAddChar N n l := by
  rw [piIDFT_def, AddChar.dftInv_apply, smul_eq_mul, Fintype.card_fun, ZMod.card, Nat.cast_pow]
  congr 1
  refine (Fintype.sum_equiv (piAddCharEquiv ι N).toEquiv _ _ fun l ↦ ?_).symm
  change g l * piAddChar N n l =
    (piAddCharEquiv ι N l) n • g ((piAddCharEquiv ι N).symm (piAddCharEquiv ι N l))
  rw [piAddCharEquiv_apply, piAddCharEquiv_symm_piAddChar, smul_eq_mul, mul_comm, piAddChar_symm]

theorem piIDFT_apply_exp (g : (ι → ZMod N) → ℂ) (n : ι → ZMod N) :
    piIDFT g n =
      ((N : ℂ) ^ Fintype.card ι)⁻¹ *
        ∑ l : ι → ZMod N,
          g l * Complex.exp (2 * Real.pi * Complex.I *
            ((∑ i : ι, (n i).val * (l i).val : ℕ) : ℂ) / (N : ℂ)) := by
  rw [piIDFT_apply_sum]
  congr 1
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [piAddChar_eq_exp]

@[simp] theorem piDFT_zero : piDFT (ι := ι) (N := N) 0 = 0 := by ext m; simp

theorem piDFT_add (f g : (ι → ZMod N) → ℂ) : piDFT (f + g) = piDFT f + piDFT g := by
  ext m
  change AddChar.dft (f + g) (piAddChar N m) =
    AddChar.dft f (piAddChar N m) + AddChar.dft g (piAddChar N m)
  rw [AddChar.dft_add, Pi.add_apply]

theorem piDFT_smul (c : ℂ) (f : (ι → ZMod N) → ℂ) : piDFT (c • f) = c • piDFT f := by
  ext m
  change AddChar.dft (c • f) (piAddChar N m) = c • AddChar.dft f (piAddChar N m)
  rw [AddChar.dft_smul, Pi.smul_apply]

@[simp] theorem piIDFT_zero : piIDFT (ι := ι) (N := N) 0 = 0 := by ext n; simp

theorem piIDFT_add (g₁ g₂ : (ι → ZMod N) → ℂ) : piIDFT (g₁ + g₂) = piIDFT g₁ + piIDFT g₂ := by
  ext n; simp only [Pi.add_apply, piIDFT_apply_sum, add_mul, Finset.sum_add_distrib, mul_add]

theorem piIDFT_smul (c : ℂ) (g : (ι → ZMod N) → ℂ) : piIDFT (c • g) = c • piIDFT g := by
  ext n; simp only [Pi.smul_apply, smul_eq_mul, piIDFT_apply_sum, mul_assoc, ← Finset.mul_sum]; ring

@[simp] theorem piIDFT_piDFT (f : (ι → ZMod N) → ℂ) : piIDFT (piDFT f) = f := by
  ext n
  rw [piIDFT_def]
  have hfun : (fun χ : AddChar (ι → ZMod N) ℂ ↦ piDFT f ((piAddCharEquiv ι N).symm χ)) =
      AddChar.dft f := by
    ext χ
    change AddChar.dft f (piAddChar N ((piAddCharEquiv ι N).symm χ)) = AddChar.dft f χ
    rw [piAddChar_piAddCharEquiv_symm]
  rw [hfun, AddChar.dftInv_dft_apply]

@[simp] theorem piDFT_piIDFT (g : (ι → ZMod N) → ℂ) : piDFT (piIDFT g) = g := by
  ext m
  change AddChar.dft (AddChar.dftInv (fun χ ↦ g ((piAddCharEquiv ι N).symm χ)))
    (piAddChar N m) = g m
  rw [AddChar.dft_dftInv_apply, piAddCharEquiv_symm_piAddChar]

theorem inner_piDFT_eq (f g : EuclideanSpace ℂ (ι → ZMod N)) :
    inner ℂ (WithLp.toLp 2 (piDFT (⇑g))) (WithLp.toLp 2 (piDFT (⇑f))) =
      (N : ℂ) ^ Fintype.card ι * inner ℂ g f := by
  rw [PiLp.inner_apply, PiLp.inner_apply]
  have hsum :
      ∑ m : ι → ZMod N, ⟪WithLp.toLp 2 (piDFT (⇑g)) m, WithLp.toLp 2 (piDFT (⇑f)) m⟫_ℂ =
        ∑ χ : AddChar (ι → ZMod N) ℂ, ⟪AddChar.dft (⇑g) χ, AddChar.dft (⇑f) χ⟫_ℂ := by
    refine Fintype.sum_equiv (piAddCharEquiv ι N).toEquiv _ _ fun m ↦ ?_
    rfl
  rw [hsum, AddChar.sum_inner_dft_eq (⇑g) (⇑f), Fintype.card_fun, ZMod.card, Nat.cast_pow]

theorem inner_eq_inv_mul_sum_piDFT (f g : EuclideanSpace ℂ (ι → ZMod N)) :
    inner ℂ g f =
      ((N : ℂ) ^ Fintype.card ι)⁻¹ * ∑ m : ι → ZMod N, piDFT (⇑f) m * star (piDFT (⇑g) m) := by
  have hN : (N : ℂ) ^ Fintype.card ι ≠ 0 :=
    pow_ne_zero (Fintype.card ι) (Nat.cast_ne_zero.mpr (NeZero.ne N))
  have h := inner_piDFT_eq f g
  rw [PiLp.inner_apply] at h
  have hinner :
      ∑ m : ι → ZMod N, ⟪WithLp.toLp 2 (piDFT (⇑g)) m, WithLp.toLp 2 (piDFT (⇑f)) m⟫_ℂ =
        ∑ m : ι → ZMod N, piDFT (⇑f) m * star (piDFT (⇑g) m) := by
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [PiLp.toLp_apply, PiLp.toLp_apply, RCLike.inner_apply, RCLike.star_def]
  rw [hinner] at h
  rw [h, inv_mul_cancel_left₀ hN]

theorem sum_norm_piDFT_sq_eq (f : EuclideanSpace ℂ (ι → ZMod N)) :
    ∑ m : ι → ZMod N, ‖piDFT (⇑f) m‖ ^ 2 = (N : ℝ) ^ Fintype.card ι * ‖f‖ ^ 2 := by
  have hsum :
      ∑ m : ι → ZMod N, ‖piDFT (⇑f) m‖ ^ 2 =
        ∑ χ : AddChar (ι → ZMod N) ℂ, ‖AddChar.dft (⇑f) χ‖ ^ 2 := by
    refine Fintype.sum_equiv (piAddCharEquiv ι N).toEquiv _ _ fun m ↦ ?_
    rfl
  rw [hsum, AddChar.sum_norm_dft_sq_eq (⇑f), EuclideanSpace.norm_sq_eq f, Fintype.card_fun,
    ZMod.card, Nat.cast_pow]

noncomputable def piTranslate (k : ι → ZMod N) :
    EuclideanSpace ℂ (ι → ZMod N) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (ι → ZMod N) where
  toFun f := WithLp.toLp 2 fun m ↦ f (m - k)
  invFun f := WithLp.toLp 2 fun m ↦ f (m + k)
  map_add' f g := by ext m; rfl
  map_smul' c f := by ext m; rfl
  left_inv f := by ext m; simp
  right_inv f := by ext m; simp
  norm_map' f := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    congr 1
    exact Fintype.sum_equiv (Equiv.subRight k) _ _ fun m ↦ rfl

theorem piTranslate_def (k : ι → ZMod N) (f : EuclideanSpace ℂ (ι → ZMod N)) :
    piTranslate k f = WithLp.toLp 2 (fun m ↦ f (m - k)) := by rfl

@[simp, grind =]
theorem piTranslate_apply (k : ι → ZMod N) (f : EuclideanSpace ℂ (ι → ZMod N)) (m : ι → ZMod N) :
    piTranslate k f m = f (m - k) := by rfl

@[simp] theorem piTranslate_zero :
    piTranslate (ι := ι) (N := N) 0 =
      LinearIsometryEquiv.refl ℂ (EuclideanSpace ℂ (ι → ZMod N)) := by ext f m; simp

theorem piTranslate_trans (k₁ k₂ : ι → ZMod N) :
    (piTranslate k₁).trans (piTranslate k₂) = piTranslate (k₁ + k₂) := by
  ext f m; simp only [LinearIsometryEquiv.trans_apply, piTranslate_apply, sub_sub, add_comm]

theorem piTranslate_add (k₁ k₂ : ι → ZMod N) (f : EuclideanSpace ℂ (ι → ZMod N)) :
    piTranslate (k₁ + k₂) f = piTranslate k₂ (piTranslate k₁ f) := by
  rw [← piTranslate_trans, LinearIsometryEquiv.trans_apply]

@[simp] theorem piTranslate_symm (k : ι → ZMod N) : (piTranslate k).symm = piTranslate (-k) := by
  ext f m; change f (m + k) = f (m - -k); rw [sub_neg_eq_add]

theorem inner_piTranslate_left (k : ι → ZMod N) (f g : EuclideanSpace ℂ (ι → ZMod N)) :
    inner ℂ (piTranslate k f) g = inner ℂ f (piTranslate (-k) g) := by
  rw [← (piTranslate k).inner_map_map f (piTranslate (-k) g), ← piTranslate_symm,
    LinearIsometryEquiv.apply_symm_apply]

theorem inner_piTranslate_right (k₁ k₂ : ι → ZMod N) (f g : EuclideanSpace ℂ (ι → ZMod N)) :
    inner ℂ (piTranslate k₁ f) (piTranslate k₂ g) = inner ℂ f (piTranslate (k₂ - k₁) g) := by
  rw [inner_piTranslate_left, ← LinearIsometryEquiv.trans_apply, piTranslate_trans, sub_eq_add_neg]

theorem piDFT_piTranslate (k : ι → ZMod N) (f : EuclideanSpace ℂ (ι → ZMod N)) (m : ι → ZMod N) :
    piDFT (⇑(piTranslate k f)) m = star (piAddChar N m k) * piDFT (⇑f) m := by
  have hcoe : (⇑(piTranslate k f) : (ι → ZMod N) → ℂ) = fun s ↦ f (s - k) := by
    ext s
    exact piTranslate_apply k f s
  change AddChar.dft (⇑(piTranslate k f)) (piAddChar N m) =
    star (piAddChar N m k) * AddChar.dft (⇑f) (piAddChar N m)
  rw [hcoe, AddChar.dft_translate (⇑f) k (piAddChar N m), smul_eq_mul, star_piAddChar,
    piAddChar_apply, piAddChar_apply, dotProduct_neg, neg_dotProduct]

theorem piTranslate_basisFun (k j : ι → ZMod N) :
    piTranslate k (EuclideanSpace.basisFun (ι → ZMod N) ℂ j) =
      EuclideanSpace.basisFun (ι → ZMod N) ℂ (j + k) := by
  ext m
  simp only [piTranslate_apply, EuclideanSpace.basisFun_apply, PiLp.single_apply, sub_eq_iff_eq_add]

theorem piDFT_basisFun (j m : ι → ZMod N) :
    piDFT (⇑(EuclideanSpace.basisFun (ι → ZMod N) ℂ j)) m = star (piAddChar N m j) := by
  rw [piDFT_apply]
  have hsum :
      ∑ s : ι → ZMod N, star (piAddChar N m s) * EuclideanSpace.basisFun (ι → ZMod N) ℂ j s =
        ∑ s : ι → ZMod N, if s = j then star (piAddChar N m s) else 0 := by
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    simp only [EuclideanSpace.basisFun_apply, PiLp.single_apply]
    split_ifs <;> simp
  rw [hsum, Finset.sum_ite_eq']
  simp

theorem piDFT_basisFun_zero (m : ι → ZMod N) :
    piDFT (⇑(EuclideanSpace.basisFun (ι → ZMod N) ℂ 0)) m = 1 := by
  rw [piDFT_basisFun, piAddChar_zero_right, star_one]

end DiscreteFourier
end ZMod
