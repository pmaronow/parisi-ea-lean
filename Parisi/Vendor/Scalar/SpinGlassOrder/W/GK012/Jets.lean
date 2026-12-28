-- Modified for this formalization. See THIRD_PARTY_NOTICES.md.
module

/- SPDX-License-Identifier: Apache-2.0 -/

public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
public import Mathlib.Analysis.Calculus.TangentCone.Real
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Normed.Operator.Mul

@[expose] public section

set_option autoImplicit false

namespace SpinGlass.W.GK012

open Set
open scoped ContDiff

section Generic

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

def Bd (S : Set X) (w : X → ℝ) (f : X → ℝ) : Prop :=
  ∀ n : ℕ, ∃ K : ℝ, ∀ z ∈ S, ‖iteratedFDerivWithin ℝ n f S z‖ ≤ K * w z

theorem fderivWithin_exp_eqOn {S : Set X} (hS : UniqueDiffOn ℝ S) {g : X → ℝ}
    (hg : ContDiffOn ℝ ∞ g S) :
    EqOn (fderivWithin ℝ (fun y ↦ Real.exp (g y)) S)
      (fun y ↦ Real.exp (g y) • fderivWithin ℝ g S y) S := by
  intro z hz
  have hd : DifferentiableWithinAt ℝ g S z := hg.differentiableOn (by simp) z hz
  exact (hd.hasFDerivWithinAt.exp).fderivWithin (hS z hz)

theorem exp_comp_bound {S : Set X} (hS : UniqueDiffOn ℝ S) {g M : X → ℝ}
    (hM : ∀ z ∈ S, 1 ≤ M z) (hg : ContDiffOn ℝ ∞ g S) (hgB : Bd S M g) {K0 : ℝ}
    (hg0 : ∀ z ∈ S, |g z| ≤ K0 * M z) (n : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ z ∈ S, ∀ i ≤ n,
      ‖iteratedFDerivWithin ℝ i (fun y ↦ Real.exp (g y)) S z‖ ≤
        K * M z ^ i * Real.exp (K0 * M z) := by
  choose Kg hKg using hgB
  have hexp : ContDiffOn ℝ ∞ (fun y ↦ Real.exp (g y)) S :=
    Real.contDiff_exp.comp_contDiffOn hg
  induction n with
  | zero =>
    refine ⟨1, zero_le_one, fun z hz i hi => ?_⟩
    obtain rfl : i = 0 := Nat.le_zero.mp hi
    rw [norm_iteratedFDerivWithin_zero, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
      pow_zero, one_mul, one_mul]
    exact Real.exp_le_exp.mpr ((le_abs_self _).trans (hg0 z hz))
  | succ n ih =>
    obtain ⟨K, hK0, hK⟩ := ih
    set B : ℝ := ∑ m ∈ Finset.range (n + 2), |Kg m| with hBdef
    have hB0 : 0 ≤ B := Finset.sum_nonneg fun m _ => abs_nonneg _
    refine ⟨max K (2 ^ n * K * B), le_trans hK0 (le_max_left _ _), ?_⟩
    intro z hz i hi
    have hMz : 1 ≤ M z := hM z hz
    have hMpos : 0 ≤ M z := by linarith
    rcases Nat.lt_or_ge i (n + 1) with hlt | hge
    ·
      have hiK := hK z hz i (Nat.lt_succ_iff.mp hlt)
      have hpos : 0 ≤ M z ^ i * Real.exp (K0 * M z) :=
        mul_nonneg (pow_nonneg hMpos i) (Real.exp_pos _).le
      have h1 : K ≤ max K (2 ^ n * K * B) := le_max_left _ _
      calc ‖iteratedFDerivWithin ℝ i (fun y ↦ Real.exp (g y)) S z‖
          ≤ K * M z ^ i * Real.exp (K0 * M z) := hiK
        _ = K * (M z ^ i * Real.exp (K0 * M z)) := by ring
        _ ≤ max K (2 ^ n * K * B) * (M z ^ i * Real.exp (K0 * M z)) :=
          mul_le_mul_of_nonneg_right h1 hpos
        _ = max K (2 ^ n * K * B) * M z ^ i * Real.exp (K0 * M z) := by ring
    ·
      obtain rfl : i = n + 1 := le_antisymm hi hge
      have hD : ‖iteratedFDerivWithin ℝ (n + 1) (fun y ↦ Real.exp (g y)) S z‖ =
          ‖iteratedFDerivWithin ℝ n (fun y ↦ Real.exp (g y) • fderivWithin ℝ g S y) S z‖ := by
        rw [← norm_iteratedFDerivWithin_fderivWithin hS hz]
        rw [iteratedFDerivWithin_congr (fderivWithin_exp_eqOn hS hg) hz n]
      have hgd : ContDiffOn ℝ ∞ (fun y ↦ fderivWithin ℝ g S y) S :=
        hg.fderivWithin hS (by simp)
      have hn : ((n : ℕ) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := by simp
      have hbil := (ContinuousLinearMap.lsmul ℝ ℝ :
        ℝ →L[ℝ] (X →L[ℝ] ℝ) →L[ℝ] (X →L[ℝ] ℝ)).norm_iteratedFDerivWithin_le_of_bilinear_of_le_one
          hexp hgd hS hz hn (ContinuousLinearMap.opNorm_lsmul_le)
      have hterm : ∀ j ∈ Finset.range (n + 1),
          (n.choose j : ℝ) * ‖iteratedFDerivWithin ℝ j (fun y ↦ Real.exp (g y)) S z‖ *
            ‖iteratedFDerivWithin ℝ (n - j) (fun y ↦ fderivWithin ℝ g S y) S z‖ ≤
          (n.choose j : ℝ) * (K * B * M z ^ (n + 1) * Real.exp (K0 * M z)) := by
        intro j hj
        have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        have h1 := hK z hz j (by omega)
        have h2 : ‖iteratedFDerivWithin ℝ (n - j) (fun y ↦ fderivWithin ℝ g S y) S z‖ ≤
            B * M z := by
          rw [norm_iteratedFDerivWithin_fderivWithin hS hz]
          have hmem : n - j + 1 ∈ Finset.range (n + 2) := by
            rw [Finset.mem_range]; omega
          have hBk : |Kg (n - j + 1)| ≤ B :=
            Finset.single_le_sum (f := fun m ↦ |Kg m|) (fun m _ => abs_nonneg _) hmem
          exact (hKg (n - j + 1) z hz).trans
            (mul_le_mul_of_nonneg_right ((le_abs_self _).trans hBk) hMpos)
        have hC0 : (0 : ℝ) ≤ (n.choose j : ℝ) := Nat.cast_nonneg _
        have hAt : ‖iteratedFDerivWithin ℝ j (fun y ↦ Real.exp (g y)) S z‖ ≤
            K * M z ^ j * Real.exp (K0 * M z) := h1
        have hpow : M z ^ j ≤ M z ^ (n + 1) := pow_le_pow_right₀ hMz (by omega)
        have hEpos : 0 ≤ Real.exp (K0 * M z) := (Real.exp_pos _).le
        have hKB : 0 ≤ K * B := mul_nonneg hK0 hB0
        calc (n.choose j : ℝ) * ‖iteratedFDerivWithin ℝ j (fun y ↦ Real.exp (g y)) S z‖ *
              ‖iteratedFDerivWithin ℝ (n - j) (fun y ↦ fderivWithin ℝ g S y) S z‖
            ≤ (n.choose j : ℝ) * (K * M z ^ j * Real.exp (K0 * M z)) * (B * M z) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hAt hC0) h2 (norm_nonneg _)
                (mul_nonneg hC0 (mul_nonneg (mul_nonneg hK0 (pow_nonneg hMpos j)) hEpos))
          _ = (n.choose j : ℝ) * (K * B * (M z ^ j * M z) * Real.exp (K0 * M z)) := by ring
          _ ≤ (n.choose j : ℝ) * (K * B * M z ^ (n + 1) * Real.exp (K0 * M z)) := by
              apply mul_le_mul_of_nonneg_left _ hC0
              have hMM : M z ^ j * M z = M z ^ (j + 1) := (pow_succ _ _).symm
              have hpow' : M z ^ (j + 1) ≤ M z ^ (n + 1) := pow_le_pow_right₀ hMz (by omega)
              rw [hMM]
              exact mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hpow' hKB) hEpos
      have hC : ∑ j ∈ Finset.range (n + 1), (n.choose j : ℝ) = 2 ^ n := by
        exact_mod_cast Nat.sum_range_choose n
      have hfin : (2 : ℝ) ^ n * (K * B * M z ^ (n + 1) * Real.exp (K0 * M z)) ≤
          max K (2 ^ n * K * B) * M z ^ (n + 1) * Real.exp (K0 * M z) := by
        have hEM : 0 ≤ M z ^ (n + 1) * Real.exp (K0 * M z) :=
          mul_nonneg (pow_nonneg hMpos _) (Real.exp_pos _).le
        have hle : 2 ^ n * K * B ≤ max K (2 ^ n * K * B) := le_max_right _ _
        calc (2 : ℝ) ^ n * (K * B * M z ^ (n + 1) * Real.exp (K0 * M z))
            = (2 ^ n * K * B) * (M z ^ (n + 1) * Real.exp (K0 * M z)) := by ring
          _ ≤ max K (2 ^ n * K * B) * (M z ^ (n + 1) * Real.exp (K0 * M z)) :=
            mul_le_mul_of_nonneg_right hle hEM
          _ = max K (2 ^ n * K * B) * M z ^ (n + 1) * Real.exp (K0 * M z) := by ring
      rw [hD]
      refine le_trans hbil ?_
      refine le_trans (Finset.sum_le_sum hterm) ?_
      rw [← Finset.sum_mul, hC]
      exact hfin

theorem bd_mul {S : Set X} (hS : UniqueDiffOn ℝ S) {f g P Q : X → ℝ}
    (hf : ContDiffOn ℝ ∞ f S) (hg : ContDiffOn ℝ ∞ g S)
    (hP0 : ∀ z ∈ S, 0 ≤ P z) (hQ0 : ∀ z ∈ S, 0 ≤ Q z)
    (hfB : Bd S P f) (hgB : Bd S Q g) : Bd S (fun z ↦ P z * Q z) (fun z ↦ f z * g z) := by
  choose Kf hKf using hfB
  choose Kg hKg using hgB
  intro n
  refine ⟨∑ j ∈ Finset.range (n + 1), (n.choose j : ℝ) * |Kf j| * |Kg (n - j)|, fun z hz => ?_⟩
  have hn : ((n : ℕ) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := by simp
  have h := norm_iteratedFDerivWithin_mul_le hf hg hS hz hn
  refine le_trans h ?_
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro j hj
  have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hC0 : (0 : ℝ) ≤ (n.choose j : ℝ) := Nat.cast_nonneg _
  have h1 : ‖iteratedFDerivWithin ℝ j f S z‖ ≤ |Kf j| * P z :=
    (hKf j z hz).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (hP0 z hz))
  have h2 : ‖iteratedFDerivWithin ℝ (n - j) g S z‖ ≤ |Kg (n - j)| * Q z :=
    (hKg (n - j) z hz).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (hQ0 z hz))
  calc (n.choose j : ℝ) * ‖iteratedFDerivWithin ℝ j f S z‖ *
        ‖iteratedFDerivWithin ℝ (n - j) g S z‖
      ≤ (n.choose j : ℝ) * (|Kf j| * P z) * (|Kg (n - j)| * Q z) :=
        mul_le_mul (mul_le_mul_of_nonneg_left h1 hC0) h2 (norm_nonneg _)
          (mul_nonneg hC0 (mul_nonneg (abs_nonneg _) (hP0 z hz)))
    _ = (n.choose j : ℝ) * |Kf j| * |Kg (n - j)| * (P z * Q z) := by ring

theorem bd_clm {S : Set X} (hS : UniqueDiffOn ℝ S) (ℓ : X →L[ℝ] ℝ) {c : ℝ}
    (hc : ∀ z ∈ S, |ℓ z| ≤ c) : Bd S (fun _ ↦ 1) ℓ := by
  intro n
  refine ⟨|c| + ‖ℓ‖, fun z hz => ?_⟩
  cases n with
  | zero =>
    rw [norm_iteratedFDerivWithin_zero, Real.norm_eq_abs, mul_one]
    have h0 : |ℓ z| ≤ |c| := (hc z hz).trans (le_abs_self c)
    linarith [norm_nonneg ℓ]
  | succ m =>
    rw [← norm_iteratedFDerivWithin_fderivWithin hS hz]
    have hEq : EqOn (fderivWithin ℝ (⇑ℓ) S) (fun _ ↦ ℓ) S := fun y hy =>
      ℓ.fderivWithin (hS y hy)
    rw [iteratedFDerivWithin_congr hEq hz m, mul_one]
    cases m with
    | zero =>
      rw [norm_iteratedFDerivWithin_zero]
      linarith [abs_nonneg c]
    | succ k =>
      rw [iteratedFDerivWithin_const_of_ne (Nat.succ_ne_zero k)]
      simp only [Pi.zero_apply, norm_zero]
      linarith [abs_nonneg c, norm_nonneg ℓ]

theorem bd_congr {S : Set X} {w w' f : X → ℝ} (h : ∀ z ∈ S, w z = w' z) (hf : Bd S w f) :
    Bd S w' f := by
  intro n
  obtain ⟨K, hK⟩ := hf n
  exact ⟨K, fun z hz => (hK z hz).trans (by rw [h z hz])⟩

theorem iteratedFDerivWithin_comp_clm_bound {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {S : Set X} {T : Set Y} {F : Y → ℝ} (hS : UniqueDiffOn ℝ S) (hSne : (interior S).Nonempty)
    (hT : Convex ℝ T) (hTint : (interior T).Nonempty) (hF : ContDiffOn ℝ ∞ F T)
    (L : X →L[ℝ] Y) (hST : S ⊆ L ⁻¹' T) (n : ℕ) {K : ℝ}
    (hK : ∀ y ∈ T, ‖iteratedFDerivWithin ℝ n F T y‖ ≤ K) {z : X} (hz : z ∈ S) :
    ‖iteratedFDerivWithin ℝ n (fun x ↦ F (L x)) S z‖ ≤ ‖L‖ ^ n * K := by
  have hTU : UniqueDiffOn ℝ T := uniqueDiffOn_convex hT hTint
  have hpreconv : Convex ℝ (L ⁻¹' T) := hT.linear_preimage L.toLinearMap
  have hpreint : (interior (L ⁻¹' T)).Nonempty := hSne.mono (interior_mono hST)
  have hpreU : UniqueDiffOn ℝ (L ⁻¹' T) := uniqueDiffOn_convex hpreconv hpreint
  have hpreC : ContDiffOn ℝ ∞ (F ∘ L) (L ⁻¹' T) := hF.comp_continuousLinearMap L
  have hLz : L z ∈ T := hST hz
  have hn : ((n : ℕ) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := by simp
  have e1 : iteratedFDerivWithin ℝ n (F ∘ L) S z =
      iteratedFDerivWithin ℝ n (F ∘ L) (L ⁻¹' T) z :=
    iteratedFDerivWithin_subset hST hS hpreU (hpreC.of_le hn) hz
  have e2 := L.iteratedFDerivWithin_comp_right hF hTU hpreU hLz hn
  show ‖iteratedFDerivWithin ℝ n (F ∘ L) S z‖ ≤ _
  rw [e1, e2]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left (hK _ hLz) (pow_nonneg (norm_nonneg _) n)

theorem exp_weight_bound (K c : ℝ) (hK : 0 ≤ K) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r : ℝ, 0 ≤ r →
      K * (1 + r) ^ n * Real.exp (c * (1 + r)) ≤ C * Real.exp (C * r) := by
  have hC0 : 0 ≤ max (K * Real.exp |c|) ((n : ℝ) + |c|) :=
    le_trans (mul_nonneg hK (Real.exp_pos _).le) (le_max_left _ _)
  refine ⟨max (K * Real.exp |c|) ((n : ℝ) + |c|), hC0, fun r hr => ?_⟩
  set C := max (K * Real.exp |c|) ((n : ℝ) + |c|) with hCdef
  have hC1 : K * Real.exp |c| ≤ C := le_max_left _ _
  have hC2 : (n : ℝ) + |c| ≤ C := le_max_right _ _
  have h1 : (1 + r) ^ n ≤ Real.exp ((n : ℝ) * r) := by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp r]) n
  have h2 : Real.exp (c * (1 + r)) ≤ Real.exp |c| * Real.exp (|c| * r) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    nlinarith [le_abs_self c, abs_nonneg c]
  have h3 : Real.exp ((n : ℝ) * r) * Real.exp (|c| * r) = Real.exp (((n : ℝ) + |c|) * r) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have h4 : Real.exp (((n : ℝ) + |c|) * r) ≤ Real.exp (C * r) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hC2 hr)
  have hEn : 0 ≤ Real.exp ((n : ℝ) * r) := (Real.exp_pos _).le
  have hEc : 0 ≤ Real.exp |c| := (Real.exp_pos _).le
  have hEr : 0 ≤ Real.exp (|c| * r) := (Real.exp_pos _).le
  calc K * (1 + r) ^ n * Real.exp (c * (1 + r))
      ≤ K * Real.exp ((n : ℝ) * r) * (Real.exp |c| * Real.exp (|c| * r)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left h1 hK) h2 (Real.exp_pos _).le
          (mul_nonneg hK hEn)
    _ = (K * Real.exp |c|) * (Real.exp ((n : ℝ) * r) * Real.exp (|c| * r)) := by ring
    _ = (K * Real.exp |c|) * Real.exp (((n : ℝ) + |c|) * r) := by rw [h3]
    _ ≤ C * Real.exp (C * r) := mul_le_mul hC1 (h4) (Real.exp_pos _).le (le_trans
        (mul_nonneg hK hEc) hC1)

end Generic

end SpinGlass.W.GK012
