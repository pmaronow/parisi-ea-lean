-- Modified for this formalization. See THIRD_PARTY_NOTICES.md.
module

public import Parisi.Vendor.Volume.SpinGlassOrder.Criterion
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

@[expose] public section

namespace SpinGlass

open Filter MeasureTheory Set
open scoped BigOperators Classical ComplexConjugate ENNReal Topology

noncomputable section

theorem mem_windowCube_iff_natAbs_le {d m : ℕ} {x : Lattice d} :
    x ∈ windowCube d m ↔ ∀ i, (x i).natAbs ≤ m := by
  simp only [windowCube, Fintype.mem_piFinset, Finset.mem_Icc]
  constructor
  · intro h i
    have hi := h i
    omega
  · intro h i
    have hi := h i
    omega

theorem windowCube_card (d m : ℕ) : (windowCube d m).card = (2 * m + 1) ^ d := by
  rw [windowCube, Fintype.card_piFinset_const, Int.card_Icc]
  congr 1
  omega

private theorem windowCube_card_pos (d m : ℕ) : 0 < (windowCube d m).card :=
  Finset.card_pos.2 ⟨0, zero_mem_windowCube d m⟩

private theorem innerCube_subset_shift_overlap {d m : ℕ} (z : Lattice d) (c : ℕ)
    (hc : ∀ i, (z i).natAbs ≤ c) (hm : c ≤ m) :
    windowCube d (m - c) ⊆ (windowCube d m).filter (fun x => x + z ∈ windowCube d m) := by
  intro x hx
  have hx' := mem_windowCube_iff_natAbs_le.1 hx
  refine Finset.mem_filter.2 ⟨mem_windowCube_iff_natAbs_le.2 ?_, mem_windowCube_iff_natAbs_le.2 ?_⟩
  · intro i
    exact (hx' i).trans (Nat.sub_le _ _)
  · intro i
    have hsum := Int.natAbs_add_le (x i) (z i)
    have hi := hx' i
    have hz := hc i
    change (x i + z i).natAbs ≤ m
    omega

theorem windowCube_shift_overlap_tendsto {d : ℕ} (z : Lattice d) :
    Tendsto (fun m => (((windowCube d m).filter (fun x => x + z ∈ windowCube d m)).card : ℝ) /
      (windowCube d m).card) atTop (𝓝 1) := by
  let c := ∑ i : Fin d, (z i).natAbs
  have hc (i : Fin d) : (z i).natAbs ≤ c :=
    Finset.single_le_sum (f := fun j : Fin d => (z j).natAbs)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  have hden : Tendsto (fun m : ℕ => 2 * (m : ℝ) + 1) atTop atTop :=
    tendsto_atTop_mono (f := fun m : ℕ => (m : ℝ))
      (fun m => by linarith [Nat.cast_nonneg (α := ℝ) m]) tendsto_natCast_atTop_atTop
  have hbase : Tendsto (fun m : ℕ => (2 * ((m - c : ℕ) : ℝ) + 1) / (2 * (m : ℝ) + 1)) atTop (𝓝 1) := by
    have hdiv : Tendsto (fun m : ℕ => (2 * (c : ℝ)) / (2 * (m : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hden
    have h := tendsto_const_nhds.sub hdiv (a := (1 : ℝ))
    rw [sub_zero] at h
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop c] with m hm
    rw [Nat.cast_sub hm]
    field_simp [show 2 * (m : ℝ) + 1 ≠ 0 by positivity]
    ring
  have hlower : Tendsto (fun m : ℕ => ((windowCube d (m - c)).card : ℝ) /
      (windowCube d m).card) atTop (𝓝 1) := by
    simpa only [windowCube_card, Nat.cast_pow, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one,
      div_pow, one_pow] using hbase.pow d
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlower tendsto_const_nhds ?_ ?_
  · refine (eventually_ge_atTop c).mono fun m hm => ?_
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact_mod_cast Finset.card_le_card (innerCube_subset_shift_overlap z c hc hm)
  · exact Eventually.of_forall fun m => (div_le_one (Nat.cast_pos.2 (windowCube_card_pos d m))).2
      (by exact_mod_cast Finset.card_filter_le _ _)

private theorem latticeCharacter_add_for_window {d : ℕ} (x z : Lattice d) (θ : Frequency d) :
    latticeCharacter (x + z) θ = latticeCharacter x θ * latticeCharacter z θ := by
  simp only [latticeCharacter, Pi.add_apply, fourier_add, Finset.prod_mul_distrib]

private theorem latticeCharacter_norm_for_window {d : ℕ} (z : Lattice d) (θ : Frequency d) :
    ‖latticeCharacter z θ‖ = 1 := by
  simp [latticeCharacter, fourier_apply, norm_prod]

private theorem latticeCharacter_zero_frequency {d : ℕ} (z : Lattice d) :
    latticeCharacter z (0 : Frequency d) = 1 := by
  simp [latticeCharacter]

private theorem exists_latticeCharacter_ne_one {d : ℕ} {θ : Frequency d} (hθ : θ ≠ 0) :
    ∃ z : Lattice d, latticeCharacter z θ ≠ 1 := by
  obtain ⟨i, hi⟩ : ∃ i : Fin d, θ i ≠ 0 := by
    by_contra! h
    exact hθ (funext h)
  refine ⟨Pi.single i 1, ?_⟩
  have hc : latticeCharacter (Pi.single i 1) θ = fourier 1 (θ i) := by
    unfold latticeCharacter
    rw [Finset.prod_eq_single i]
    · simp
    · intro j _ hj
      simp [Pi.single_eq_of_ne hj]
    · simp
  rw [hc, fourier_one]
  intro h
  apply hi
  exact AddCircle.injective_toCircle (by positivity : (2 * Real.pi : ℝ) ≠ 0)
    (Subtype.ext (by simpa [AddCircle.toCircle_zero] using h))

def windowCubeCharacterMean {d : ℕ} (m : ℕ) (θ : Frequency d) : ℂ :=
  (∑ z ∈ windowCube d m, latticeCharacter z θ) / (windowCube d m).card

theorem windowCubeCharacterMean_norm_le_one {d : ℕ} (m : ℕ) (θ : Frequency d) :
    ‖windowCubeCharacterMean m θ‖ ≤ 1 := by
  have hpos : (0 : ℝ) < (windowCube d m).card := Nat.cast_pos.2 (windowCube_card_pos d m)
  rw [windowCubeCharacterMean, norm_div, norm_natCast]
  apply (div_le_one hpos).2
  exact (norm_sum_le _ _).trans (by simp [latticeCharacter_norm_for_window])

private theorem norm_sum_sub_sum_le_card_sdiff {α : Type*} [DecidableEq α] (A B : Finset α) (f : α → ℂ)
    (h : ∀ x, ‖f x‖ ≤ 1) :
    ‖(∑ x ∈ A, f x) - ∑ x ∈ B, f x‖ ≤
      ((A.card - (A ∩ B).card : ℕ) : ℝ) + ((B.card - (A ∩ B).card : ℕ) : ℝ) := by
  classical
  let I := A ∩ B
  have hA : I ⊆ A := Finset.inter_subset_left
  have hB : I ⊆ B := Finset.inter_subset_right
  have hbound (S : Finset α) : ‖∑ x ∈ S, f x‖ ≤ (S.card : ℝ) := by
    refine (norm_sum_le _ _).trans ?_
    simpa using (Finset.sum_le_sum (g := fun _ => (1 : ℝ)) fun x (_ : x ∈ S) => h x)
  rw [← Finset.sum_sdiff hA (f := f), ← Finset.sum_sdiff hB (f := f), add_sub_add_right_eq_sub]
  calc
    _ ≤ ‖∑ x ∈ A \ I, f x‖ + ‖∑ x ∈ B \ I, f x‖ := norm_sub_le _ _
    _ ≤ ((A \ I).card : ℝ) + ((B \ I).card : ℝ) := add_le_add (hbound _) (hbound _)
    _ = _ := by rw [Finset.card_sdiff_of_subset hA, Finset.card_sdiff_of_subset hB]

private theorem cubeCharacterMean_shift_bound {d : ℕ} (m : ℕ) (z : Lattice d) (θ : Frequency d) :
    ‖(latticeCharacter z θ - 1) * windowCubeCharacterMean m θ‖ ≤
      2 * (1 - (((windowCube d m).filter (fun x => x + z ∈ windowCube d m)).card : ℝ) /
        (windowCube d m).card) := by
  let B := windowCube d m
  let e := (Equiv.addRight z).toEmbedding
  let A := B.map e
  let O := B.filter (fun x => x + z ∈ B)
  have hOC : A ∩ B = O.map e := by
    ext x
    simp only [A, O, Finset.mem_inter, Finset.mem_map, Finset.mem_filter]
    constructor
    · rintro ⟨⟨y, hy, he⟩, hx⟩
      refine ⟨y, ⟨hy, ?_⟩, he⟩
      change y + z = x at he
      rwa [he]
    · rintro ⟨y, ⟨hy, hz⟩, he⟩
      refine ⟨⟨y, hy, he⟩, ?_⟩
      change y + z = x at he
      rwa [← he]
  have hcard : (A ∩ B).card = O.card := by rw [hOC, Finset.card_map]
  have hAcard : A.card = B.card := Finset.card_map _
  have ho : O.card ≤ B.card := Finset.card_filter_le _ _
  have hm : (0 : ℝ) < B.card := Nat.cast_pos.2 (windowCube_card_pos d m)
  have hmul : (latticeCharacter z θ - 1) * (∑ x ∈ B, latticeCharacter x θ) =
      (∑ x ∈ A, latticeCharacter x θ) - ∑ x ∈ B, latticeCharacter x θ := by
    rw [show A = B.map e from rfl, Finset.sum_map, sub_mul, one_mul, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun x _ => ?_
    change _ = latticeCharacter (x + z) θ
    rw [latticeCharacter_add_for_window, mul_comm]
  change ‖(latticeCharacter z θ - 1) * ((∑ x ∈ B, latticeCharacter x θ) / B.card)‖ ≤
    2 * (1 - (O.card : ℝ) / B.card)
  rw [← mul_div_assoc, norm_div, norm_natCast, hmul]
  have hb := norm_sum_sub_sum_le_card_sdiff A B (fun x => latticeCharacter x θ)
    (fun x => (latticeCharacter_norm_for_window x θ).le)
  rw [hAcard, hcard, Nat.cast_sub ho] at hb
  apply (div_le_iff₀ hm).2
  convert hb using 1
  field_simp [hm.ne']
  ring

theorem windowCubeCharacterMean_tendsto {d : ℕ} (θ : Frequency d) :
    Tendsto (fun m => windowCubeCharacterMean m θ) atTop (𝓝 (if θ = 0 then 1 else 0)) := by
  by_cases hθ : θ = 0
  · subst θ
    have hconst : (fun m => windowCubeCharacterMean m (0 : Frequency d)) = fun _ => 1 := by
      funext m
      simp only [windowCubeCharacterMean, latticeCharacter_zero_frequency, Finset.sum_const,
        nsmul_eq_mul, mul_one]
      exact div_self (by exact_mod_cast (windowCube_card_pos d m).ne')
    rw [hconst]
    simp
  · rw [ite_eq_right hθ, tendsto_zero_iff_norm_tendsto_zero]
    obtain ⟨z, hz⟩ := exists_latticeCharacter_ne_one hθ
    let c : ℝ := ‖latticeCharacter z θ - 1‖
    have hc : 0 < c := norm_pos_iff.2 (sub_ne_zero.2 hz)
    have hlim := (tendsto_const_nhds.sub (windowCube_shift_overlap_tendsto z) (a := (1 : ℝ))).const_mul
      (2 : ℝ)
    have hlim' := hlim.div_const c
    simp only [sub_self, mul_zero, zero_div] at hlim'
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim'
      (Eventually.of_forall fun _ => norm_nonneg _) (Eventually.of_forall fun m => ?_)
    apply (le_div_iff₀ hc).2
    convert cubeCharacterMean_shift_bound m z θ using 1
    simp only [norm_mul, c, mul_comm]

private theorem latticeCharacter_continuous_for_window {d : ℕ} (z : Lattice d) :
    Continuous (latticeCharacter z) := by
  unfold latticeCharacter
  exact continuous_finsetProd _ fun i _ => (fourier (z i)).continuous.comp (continuous_apply i)

private theorem windowCubeCharacterMean_continuous {d : ℕ} (m : ℕ) :
    Continuous (windowCubeCharacterMean (d := d) m) := by
  unfold windowCubeCharacterMean
  exact (continuous_finsetSum _ fun z _ => latticeCharacter_continuous_for_window z).div_const _

private theorem integral_windowCubeCharacterMean_test_tendsto_atom {d : ℕ}
    (ρ : FiniteMeasure (Frequency d)) {test : ℂ → ℝ} (ht : Continuous test)
    (hzero : test 0 = 0) (hone : test 1 = 1) (hbound : ∀ z, ‖z‖ ≤ 1 → ‖test z‖ ≤ 1) :
    Tendsto (fun m => ∫ θ, test (windowCubeCharacterMean m θ) ∂(ρ : Measure (Frequency d)))
      atTop (𝓝 (zeroAtom ρ)) := by
  let μ : Measure (Frequency d) := ρ
  let atom : Frequency d → ℝ := ({0} : Set (Frequency d)).indicator 1
  have hs : (∫ θ, atom θ ∂μ) = zeroAtom ρ :=
    integral_indicator_one (measurableSet_singleton (0 : Frequency d))
  rw [← hs]
  apply tendsto_integral_of_dominated_convergence (μ := μ) (fun _ => (1 : ℝ))
  · intro m
    exact (ht.comp (windowCubeCharacterMean_continuous m)).aestronglyMeasurable
  · exact integrable_const _
  · exact fun m => Eventually.of_forall fun θ => hbound _ (windowCubeCharacterMean_norm_le_one m θ)
  · refine Eventually.of_forall fun θ => ?_
    have hlim := ht.continuousAt.tendsto.comp (windowCubeCharacterMean_tendsto θ)
    by_cases hθ : θ = 0
    · simpa [Function.comp_def, hθ, atom, hone] using hlim
    · simpa [Function.comp_def, hθ, atom, hzero] using hlim

theorem integral_windowCubeCharacterMean_re_tendsto_atom {d : ℕ} (ρ : FiniteMeasure (Frequency d)) :
    Tendsto (fun m => ∫ θ, (windowCubeCharacterMean m θ).re ∂(ρ : Measure (Frequency d)))
      atTop (𝓝 (zeroAtom ρ)) := by
  refine integral_windowCubeCharacterMean_test_tendsto_atom ρ Complex.continuous_re ?_ ?_ ?_
  · simp
  · simp
  · intro z hz
    exact (Complex.abs_re_le_norm z).trans hz

theorem integral_windowCubeCharacterMean_sq_tendsto_atom {d : ℕ} (ρ : FiniteMeasure (Frequency d)) :
    Tendsto (fun m => ∫ θ, ‖windowCubeCharacterMean m θ‖ ^ 2 ∂(ρ : Measure (Frequency d)))
      atTop (𝓝 (zeroAtom ρ)) := by
  apply integral_windowCubeCharacterMean_test_tendsto_atom ρ (continuous_norm.pow 2) <;> simp

private theorem realPart_finsetSum {α : Type*} (s : Finset α) (f : α → ℂ) :
    (∑ x ∈ s, f x).re = ∑ x ∈ s, (f x).re := map_sum Complex.reCLM f s

private theorem windowCubeCharacterMean_re {d : ℕ} (m : ℕ) (θ : Frequency d) :
    (windowCubeCharacterMean m θ).re =
      (∑ z ∈ windowCube d m, (latticeCharacter z θ).re) / (windowCube d m).card := by
  unfold windowCubeCharacterMean
  simp only [← Complex.ofReal_natCast, Complex.div_ofReal_re, realPart_finsetSum]

private theorem latticeCharacter_neg_for_window {d : ℕ} (z : Lattice d) (θ : Frequency d) :
    latticeCharacter (-z) θ = conj (latticeCharacter z θ) := by
  simp only [latticeCharacter, Pi.neg_apply, fourier_neg, map_prod]

private theorem windowCubeCharacterMean_sq {d : ℕ} (m : ℕ) (θ : Frequency d) :
    ‖windowCubeCharacterMean m θ‖ ^ 2 =
      (∑ x ∈ windowCube d m, ∑ y ∈ windowCube d m, (latticeCharacter (y - x) θ).re) /
        ((windowCube d m).card : ℝ) ^ 2 := by
  let W := windowCube d m
  let S := ∑ z ∈ W, latticeCharacter z θ
  have hS : S * conj S = ∑ x ∈ W, ∑ y ∈ W, latticeCharacter (y - x) θ := by
    simp only [S, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun y hy => ?_
    rw [← latticeCharacter_neg_for_window, ← latticeCharacter_add_for_window, sub_eq_add_neg]
  have hre := congrArg Complex.re hS
  simp only [S, Complex.mul_conj, Complex.ofReal_re, realPart_finsetSum] at hre
  rw [windowCubeCharacterMean, norm_div, norm_natCast, div_pow, ← Complex.normSq_eq_norm_sq]
  rw [hre]

private theorem integrable_latticeCharacter_for_window {d : ℕ} (ρ : FiniteMeasure (Frequency d))
    (z : Lattice d) : Integrable (latticeCharacter z) (ρ : Measure (Frequency d)) :=
  (integrable_const (1 : ℝ)).mono' (latticeCharacter_continuous_for_window z).aestronglyMeasurable
    (Eventually.of_forall fun θ => (latticeCharacter_norm_for_window z θ).le)

private theorem spectrum_integral_re {d : ℕ} {g : Lattice d → ℝ} {ρ : FiniteMeasure (Frequency d)}
    (h : IsSpectrum g ρ) (z : Lattice d) :
    ∫ θ, (latticeCharacter z θ).re ∂(ρ : Measure (Frequency d)) = g z := by
  have hc : (∫ θ, latticeCharacter z θ ∂(ρ : Measure (Frequency d))) = (g z : ℂ) := h z
  change (∫ θ, RCLike.re (latticeCharacter z θ) ∂(ρ : Measure (Frequency d))) = _
  rw [integral_re (integrable_latticeCharacter_for_window ρ z), hc]
  simp

theorem integral_windowCubeCharacterMean_re_eq {d : ℕ} {g : Lattice d → ℝ}
    {ρ : FiniteMeasure (Frequency d)} (h : IsSpectrum g ρ) (m : ℕ) :
    (∫ θ, (windowCubeCharacterMean m θ).re ∂(ρ : Measure (Frequency d))) =
      (∑ z ∈ windowCube d m, g z) / (windowCube d m).card := by
  simp_rw [windowCubeCharacterMean_re]
  rw [integral_div, integral_finsetSum]
  · simp_rw [spectrum_integral_re h]
  · exact fun z _ => (integrable_latticeCharacter_for_window ρ z).re

theorem integral_windowCubeCharacterMean_sq_eq {d : ℕ} {g : Lattice d → ℝ}
    {ρ : FiniteMeasure (Frequency d)} (h : IsSpectrum g ρ) (m : ℕ) :
    (∫ θ, ‖windowCubeCharacterMean m θ‖ ^ 2 ∂(ρ : Measure (Frequency d))) =
      (∑ x ∈ windowCube d m, ∑ y ∈ windowCube d m, g (y - x)) / ((windowCube d m).card : ℝ) ^ 2 := by
  simp_rw [windowCubeCharacterMean_sq]
  rw [integral_div, integral_finsetSum]
  · congr 1
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [integral_finsetSum]
    · simp_rw [spectrum_integral_re h]
    · exact fun y _ => (integrable_latticeCharacter_for_window ρ (y - x)).re
  · exact fun x _ => integrable_finsetSum _ fun y _ => (integrable_latticeCharacter_for_window ρ (y - x)).re

theorem windowCube_spatial_average_tendsto_atom {d : ℕ} {g : Lattice d → ℝ}
    {ρ : FiniteMeasure (Frequency d)} (h : IsSpectrum g ρ) :
    Tendsto (fun m => (∑ z ∈ windowCube d m, g z) / (windowCube d m).card)
      atTop (𝓝 (zeroAtom ρ)) :=
  (integral_windowCubeCharacterMean_re_tendsto_atom ρ).congr
    (integral_windowCubeCharacterMean_re_eq h)

theorem windowCube_pair_average_tendsto_atom {d : ℕ} {g : Lattice d → ℝ}
    {ρ : FiniteMeasure (Frequency d)} (h : IsSpectrum g ρ) :
    Tendsto (fun m => (∑ x ∈ windowCube d m, ∑ y ∈ windowCube d m, g (y - x)) /
      ((windowCube d m).card : ℝ) ^ 2) atTop (𝓝 (zeroAtom ρ)) :=
  (integral_windowCubeCharacterMean_sq_tendsto_atom ρ).congr
    (integral_windowCubeCharacterMean_sq_eq h)

end
end SpinGlass
