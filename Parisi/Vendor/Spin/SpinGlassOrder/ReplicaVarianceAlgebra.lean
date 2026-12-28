-- Modified for this formalization. See THIRD_PARTY_NOTICES.md.
module

public import Parisi.Vendor.Spin.SpinGlassOrder.ReplicaSignChange

@[expose] public section

namespace SpinGlass

open scoped BigOperators Classical

noncomputable section

variable {S I : Type} [Fintype S] [Fintype I]

theorem sum_monomialGibbsWeight (sites : I → Finset S) (v g : I → ℝ) :
    ∑ σ : Config S, monomialGibbsWeight sites v g σ = 1 := by
  unfold monomialGibbsWeight
  rw [← Finset.sum_div]
  exact div_self (monomialPartition_pos sites v g).ne'

private theorem pairWeightedFactor {Ω : Type} [Fintype Ω] (w X Y : Ω → ℝ) :
    (∑ σ, ∑ τ, (w σ * w τ) * (X σ * Y τ)) = (∑ σ, w σ * X σ) * ∑ τ, w τ * Y τ := by
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro σ _
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun τ _ ↦ by ring

theorem monomialGibbsVariance_eq_half_pairSquare (sites : I → Finset S) (v g : I → ℝ)
    (X : Config S → ℝ) :
    (∑ σ, monomialGibbsWeight sites v g σ * X σ ^ 2) -
      (∑ σ, monomialGibbsWeight sites v g σ * X σ) ^ 2 =
    (1 / 2 : ℝ) * ∑ σ, ∑ τ, (monomialGibbsWeight sites v g σ * monomialGibbsWeight sites v g τ) *
      (X σ - X τ) ^ 2 := by
  let w := monomialGibbsWeight sites v g
  have hw : ∑ σ, w σ = 1 := sum_monomialGibbsWeight sites v g
  let M := ∑ σ, w σ * X σ
  let Q := ∑ σ, w σ * X σ ^ 2
  have hExpand : (∑ σ, ∑ τ, (w σ * w τ) * (X σ - X τ) ^ 2) =
      (∑ σ, ∑ τ, (w σ * w τ) * (X σ ^ 2 * 1)) - (2 : ℝ) *
        (∑ σ, ∑ τ, (w σ * w τ) * (X σ * X τ)) +
        (∑ σ, ∑ τ, (w σ * w τ) * (1 * X τ ^ 2)) := by
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro σ _
    apply Finset.sum_congr rfl
    intro τ _
    ring
  have hPair : (∑ σ, ∑ τ, (w σ * w τ) * (X σ - X τ) ^ 2) = Q - 2 * (M * M) + Q := by
    rw [hExpand, pairWeightedFactor w (fun σ ↦ X σ ^ 2) (fun _ ↦ 1), pairWeightedFactor w X X,
      pairWeightedFactor w (fun _ ↦ 1) (fun τ ↦ X τ ^ 2)]
    simp only [mul_one, hw, one_mul, Q, M]
  change Q - M ^ 2 = (1 / 2 : ℝ) * ∑ σ, ∑ τ, (w σ * w τ) * (X σ - X τ) ^ 2
  rw [hPair]
  ring

theorem negativeReplicaMonomial_mass (sites : I → Finset S) (v g : I → ℝ) (i : I) :
    (∑ σ : Config S, ∑ τ : Config S,
      if spinMonomial sites i (spinProduct σ τ) = -1 then
        monomialGibbsWeight sites v g σ * monomialGibbsWeight sites v g τ else 0) =
    (1 - (meanSpinMonomial sites v g i) ^ 2) / 2 := by
  let w := monomialGibbsWeight sites v g
  let χ := spinMonomial sites i
  have hw : ∑ σ, w σ = 1 := sum_monomialGibbsWeight sites v g
  have hIndicator (σ τ : Config S) :
      (if spinMonomial sites i (spinProduct σ τ) = -1 then w σ * w τ else 0) =
        ((w σ * w τ) * ((1 : ℝ) * 1) - (w σ * w τ) * (χ σ * χ τ)) / 2 := by
    rw [spinMonomial_spinProduct]
    change (if χ σ * χ τ = -1 then w σ * w τ else 0) = _
    by_cases h : χ σ * χ τ = -1
    · rw [ite_eq_left h, h]
      ring
    · have hs : (χ σ * χ τ) ^ 2 = 1 := by
        rw [mul_pow, spinMonomial_sq sites i σ, spinMonomial_sq sites i τ, mul_one]
      rw [ite_eq_right h, (sq_eq_one_iff.mp hs).resolve_right h]
      ring
  change (∑ σ, ∑ τ, if spinMonomial sites i (spinProduct σ τ) = -1 then w σ * w τ else 0) = _
  simp only [hIndicator, ← Finset.sum_div, Finset.sum_sub_distrib]
  rw [pairWeightedFactor w (fun _ ↦ 1) (fun _ ↦ 1), pairWeightedFactor w χ χ]
  simp only [mul_one, hw, pow_two]
  rfl

omit [Fintype S] in
private theorem spinProduct_left_involutive (σ : Config S) : Function.Involutive (spinProduct σ) := by
  intro η
  funext x
  cases hσ : σ x <;> cases hη : η x <;> simp [spinProduct, hσ, hη]

theorem sum_replicas_eq_sum_overlap (F : Config S → Config S → ℝ) :
    (∑ σ, ∑ τ, F σ τ) = ∑ η, ∑ σ, F σ (spinProduct σ η) := by
  calc
    _ = ∑ σ, ∑ η, F σ (spinProduct σ η) := by
      apply Finset.sum_congr rfl
      intro σ _
      exact (Equiv.sum_comp (spinProduct_left_involutive σ).toPerm (F σ)).symm
    _ = _ := Finset.sum_comm

theorem negativeOverlapMonomial_mass (sites : I → Finset S) (v g : I → ℝ) (i : I) :
    (∑ η : Config S with spinMonomial sites i η = -1,
      ∑ σ : Config S, monomialGibbsWeight sites v g σ * monomialGibbsWeight sites v g (spinProduct σ η)) =
    (1 - (meanSpinMonomial sites v g i) ^ 2) / 2 := by
  let w := monomialGibbsWeight sites v g
  have h := sum_replicas_eq_sum_overlap (S := S) fun σ τ ↦
    if spinMonomial sites i (spinProduct σ τ) = -1 then w σ * w τ else 0
  have hProd (σ η : Config S) : spinProduct σ (spinProduct σ η) = η := spinProduct_left_involutive σ η
  simp only [hProd] at h
  rw [Finset.sum_filter]
  calc
    _ = ∑ η : Config S, ∑ σ : Config S,
        if spinMonomial sites i η = -1 then w σ * w (spinProduct σ η) else 0 := by
      apply Finset.sum_congr rfl
      intro η _
      by_cases hη : spinMonomial sites i η = -1 <;> simp [hη, w]
    _ = _ := h.symm.trans (negativeReplicaMonomial_mass sites v g i)

end

end SpinGlass
