-- Modified for this formalization. See THIRD_PARTY_NOTICES.md.
module

/- SPDX-License-Identifier: Apache-2.0 -/

public import Parisi.Vendor.Scalar.SpinGlassOrder.BP.GK.Statements

@[expose] public section

namespace SpinGlass.W.GK018

open MeasureTheory
open scoped Classical

noncomputable section

theorem heatTilt_eq_max (V : Type) [Fintype V] (a ρ : ℝ) (F : (V → ℝ) → ℝ) (x : V → ℝ) :
    SpinGlass.BP.GK.heatTilt a ρ F x = SpinGlass.BP.GK.heatTilt (max a 0) ρ F x := by
  by_cases h : 0 < a
  · rw [max_eq_left h.le]
  · have h0 : max a 0 = 0 := max_eq_right (not_lt.mp h)
    rw [h0]
    simp [SpinGlass.BP.GK.heatTilt, h]

theorem gridHeat_shift (V : Type) [Fintype V] (ρ : ℝ) (f : (V → ℝ) → ℝ) (w x : V → ℝ) :
    SpinGlass.gridHeat ρ (fun y ↦ f (y + w)) x = SpinGlass.gridHeat ρ f (x + w) := by
  unfold SpinGlass.gridHeat
  congr 1
  funext z
  have h : (fun i ↦ x i + Real.sqrt ρ * z i) + w =
      (fun i ↦ (x + w) i + Real.sqrt ρ * z i) := by
    funext i
    simp only [Pi.add_apply]
    ring
  exact congrArg f h

theorem heatTilt_shift (V : Type) [Fintype V] (a ρ : ℝ) (Φ : (V → ℝ) → ℝ) (w x : V → ℝ) :
    SpinGlass.BP.GK.heatTilt a ρ (fun y ↦ Φ (y + w)) x =
      SpinGlass.BP.GK.heatTilt a ρ Φ (x + w) := by
  by_cases h : 0 < a
  · simp only [SpinGlass.BP.GK.heatTilt, h, ↓reduceIte]
    congr 2
    exact gridHeat_shift V ρ (fun z ↦ Real.exp (a * Φ z)) w x
  · simp only [SpinGlass.BP.GK.heatTilt, h, ↓reduceIte]
    exact gridHeat_shift V ρ Φ w x

theorem heatTilt_sup_bound (V : Type) [Fintype V]
    (hMom : SpinGlass.BP.GK.GaussianExponentialMoment)
    (hH : SpinGlass.BP.GK.HeatTiltContraction) (a ρ D : ℝ) (hD : 0 ≤ D)
    (F G : (V → ℝ) → ℝ) (L M : NNReal) (hF : LipschitzWith L F) (hG : LipschitzWith M G)
    (hFG : ∀ y, |F y - G y| ≤ D) (x : V → ℝ) :
    |SpinGlass.BP.GK.heatTilt a ρ F x - SpinGlass.BP.GK.heatTilt a ρ G x| ≤ D := by
  rw [heatTilt_eq_max V a ρ F x, heatTilt_eq_max V a ρ G x]
  exact hH hMom V (max a 0) ρ D (le_max_right a 0) hD F G L M hF hG hFG x

theorem lipschitz_section (V : Type) [Fintype V] {K : NNReal}
    (Φ : (SpinGlass.Bond V → ℝ) → (V → ℝ) → ℝ)
    (hJ : LipschitzWith K (fun bx : (SpinGlass.Bond V → ℝ) × (V → ℝ) ↦ Φ bx.1 bx.2))
    (b : SpinGlass.Bond V → ℝ) : LipschitzWith K (Φ b) := by
  have hemb : LipschitzWith 1 (fun y : V → ℝ ↦ (b, y)) := by
    refine LipschitzWith.of_dist_le_mul fun y z ↦ ?_
    simp [Prod.dist_eq]
  have h := hJ.comp hemb
  rwa [mul_one] at h

theorem lipschitz_shift (V : Type) [Fintype V] {K : NNReal} (Φ : (V → ℝ) → ℝ)
    (hΦ : LipschitzWith K Φ) (w : V → ℝ) : LipschitzWith K (fun y ↦ Φ (y + w)) := by
  have hadd : LipschitzWith 1 (fun y : V → ℝ ↦ y + w) := by
    refine LipschitzWith.of_dist_le_mul fun y z ↦ ?_
    simp [dist_add_right]
  have h := hΦ.comp hadd
  rwa [mul_one] at h

theorem step_lipschitz (V : Type) [Fintype V]
    (hMom : SpinGlass.BP.GK.GaussianExponentialMoment)
    (hH : SpinGlass.BP.GK.HeatTiltContraction) (a ρ : ℝ) {K : NNReal}
    (Φ : (SpinGlass.Bond V → ℝ) → (V → ℝ) → ℝ)
    (hJ : LipschitzWith K (fun bx : (SpinGlass.Bond V → ℝ) × (V → ℝ) ↦ Φ bx.1 bx.2))
    (hC : ∀ (b : SpinGlass.Bond V → ℝ) (x : V → ℝ) (i : V),
      LipschitzWith 1 (fun s : ℝ ↦ Φ b (Function.update x i s))) :
    LipschitzWith K
        (fun bx : (SpinGlass.Bond V → ℝ) × (V → ℝ) ↦
          SpinGlass.BP.GK.heatTilt a ρ (Φ bx.1) bx.2) ∧
      ∀ (b : SpinGlass.Bond V → ℝ) (x : V → ℝ) (i : V),
        LipschitzWith 1 (fun s : ℝ ↦
          SpinGlass.BP.GK.heatTilt a ρ (Φ b) (Function.update x i s)) := by
  constructor
  · refine LipschitzWith.of_dist_le_mul ?_
    rintro ⟨b, x⟩ ⟨b', x'⟩
    dsimp only
    have hw : x + (x' - x) = x' := by abel
    have hFG : ∀ y, |Φ b y - Φ b' (y + (x' - x))| ≤ (K : ℝ) * dist (b, x) (b', x') := by
      intro y
      have h1 := hJ.dist_le_mul (b, y) (b', y + (x' - x))
      have h2 : dist (b, y) (b', y + (x' - x)) = dist (b, x) (b', x') := by
        rw [Prod.dist_eq, Prod.dist_eq]
        dsimp only
        rw [dist_self_add_right, dist_eq_norm x x', norm_sub_rev]
      rw [h2, Real.dist_eq] at h1
      exact h1
    have hD : (0 : ℝ) ≤ (K : ℝ) * dist (b, x) (b', x') := by positivity
    have hHT := heatTilt_sup_bound V hMom hH a ρ _ hD (Φ b) (fun y ↦ Φ b' (y + (x' - x)))
      K K (lipschitz_section V Φ hJ b)
      (lipschitz_shift V (Φ b') (lipschitz_section V Φ hJ b') (x' - x)) hFG x
    rw [heatTilt_shift V a ρ (Φ b') (x' - x) x, hw] at hHT
    rw [Real.dist_eq]
    exact hHT
  · intro b x i
    refine LipschitzWith.of_dist_le_mul fun s t ↦ ?_
    obtain ⟨w, hwdef⟩ : ∃ w : V → ℝ, w = Pi.single i (t - s) := ⟨_, rfl⟩
    have hx : Function.update x i s + w = Function.update x i t := by
      funext j
      by_cases hj : j = i
      · subst hj
        simp only [hwdef, Pi.add_apply, Function.update_self, Pi.single_eq_same]
        ring
      · simp [hwdef, hj]
    have hFG : ∀ y, |Φ b y - Φ b (y + w)| ≤ |t - s| := by
      intro y
      have hy : y + w = Function.update y i (y i + (t - s)) := by
        funext j
        by_cases hj : j = i
        · subst hj
          simp [hwdef]
        · simp [hwdef, hj]
      have h1 := (hC b y i).dist_le_mul (y i) (y i + (t - s))
      have hd : dist (y i) (y i + (t - s)) = |t - s| := by
        rw [dist_self_add_right, Real.norm_eq_abs]
      rw [Function.update_eq_self, ← hy, hd, NNReal.coe_one, one_mul, Real.dist_eq] at h1
      exact h1
    have hHT := heatTilt_sup_bound V hMom hH a ρ |t - s| (abs_nonneg _) (Φ b)
      (fun y ↦ Φ b (y + w)) K K (lipschitz_section V Φ hJ b)
      (lipschitz_shift V (Φ b) (lipschitz_section V Φ hJ b) w) hFG (Function.update x i s)
    rw [heatTilt_shift V a ρ (Φ b) w (Function.update x i s), hx] at hHT
    simp only [Real.dist_eq, NNReal.coe_one, one_mul]
    rw [abs_sub_comm s t]
    exact hHT

theorem gridValue_terminal (V : Type) [Fintype V] (hT : SpinGlass.BP.GK.TerminalLipschitz)
    (c : ℝ) (ν : SpinGlass.OrderParameter) (L : List ℝ)
    (hL : ∀ (b : SpinGlass.Bond V → ℝ) (x : V → ℝ),
      SpinGlass.finiteGridValue b c ν L x =
        Real.log (SpinGlass.finitePartition (Sum.elim b x))) :
    SpinGlass.BP.GK.GridValueLipschitz V c ν L := by
  obtain ⟨h1, h2⟩ := hT V
  unfold SpinGlass.BP.GK.GridValueLipschitz
  simp only [hL]
  exact ⟨h1, h2⟩

theorem gridValue_lipschitz (V : Type) [Fintype V]
    (hMom : SpinGlass.BP.GK.GaussianExponentialMoment)
    (hT : SpinGlass.BP.GK.TerminalLipschitz) (hH : SpinGlass.BP.GK.HeatTiltContraction)
    (c : ℝ) (ν : SpinGlass.OrderParameter) :
    ∀ levels : List ℝ, SpinGlass.BP.GK.GridValueLipschitz V c ν levels
  | [] => gridValue_terminal V hT c ν [] (fun _ _ ↦ rfl)
  | [q] => gridValue_terminal V hT c ν [q] (fun _ _ ↦ rfl)
  | q :: r :: rest => by
    obtain ⟨hJ, hC⟩ := gridValue_lipschitz V hMom hT hH c ν (r :: rest)
    have hstep := step_lipschitz V hMom hH (SpinGlass.cumulative ν q) (c * (r - q))
      (fun b y ↦ SpinGlass.finiteGridValue b c ν (r :: rest) y) hJ hC
    have e : ∀ (b : SpinGlass.Bond V → ℝ) (x : V → ℝ),
        SpinGlass.finiteGridValue b c ν (q :: r :: rest) x =
          SpinGlass.BP.GK.heatTilt (SpinGlass.cumulative ν q) (c * (r - q))
            (fun y ↦ SpinGlass.finiteGridValue b c ν (r :: rest) y) x := fun _ _ ↦ rfl
    unfold SpinGlass.BP.GK.GridValueLipschitz
    simp only [e]
    exact hstep

end

theorem main : SpinGlass.BP.GK.RecursionLipschitz := by
  unfold SpinGlass.BP.GK.RecursionLipschitz
  intro hMom hT hH V _ c ν levels
  exact gridValue_lipschitz V hMom hT hH c ν levels

end SpinGlass.W.GK018
