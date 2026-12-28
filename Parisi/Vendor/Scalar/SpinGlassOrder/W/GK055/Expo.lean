-- Modified for this formalization. See THIRD_PARTY_NOTICES.md.
module

/- SPDX-License-Identifier: Apache-2.0 -/

public import Parisi.Vendor.Scalar.SpinGlassOrder.W.GK055.CellFacts

@[expose] public section

set_option autoImplicit false

namespace SpinGlass.W.GK055

open SpinGlass.BP.GRID0 Set Filter
open scoped ContDiff Classical Topology

noncomputable section

variable {V : Type} [Fintype V]

abbrev Jet (V : Type) := ℝ × ℝ × (V → ℝ) × Matrix V V ℝ

def tupleMul {V : Type} (a b : Jet V) : Jet V :=
  (a.1 * b.1, a.2.1 * b.1 + a.1 * b.2.1, a.1 • b.2.2.1 + b.1 • a.2.2.1,
    a.1 • b.2.2.2 + b.1 • a.2.2.2 +
      Matrix.of fun i j ↦ a.2.2.1 j * b.2.2.1 i + a.2.2.1 i * b.2.2.1 j)

theorem tupleMul_continuous {V : Type} :
    Continuous (fun p : Jet V × Jet V ↦ tupleMul p.1 p.2) := by
  unfold tupleMul
  fun_prop

theorem tupleMul_eq {V : Type} [Fintype V] {f g : (V → ℝ) → ℝ} (hf : ContDiff ℝ 2 f)
    (hg : ContDiff ℝ 2 g) (dfv dgv : ℝ) (x : V → ℝ) :
    (f x * g x, dfv * g x + f x * dgv, coordinatePartial (fun y ↦ f y * g y) x,
      fieldHessian (fun y ↦ f y * g y) x) =
      tupleMul (f x, dfv, coordinatePartial f x, fieldHessian f x)
        (g x, dgv, coordinatePartial g x, fieldHessian g x) := by
  have hfd : Differentiable ℝ f := hf.differentiable (by norm_num)
  have hgd : Differentiable ℝ g := hg.differentiable (by norm_num)
  refine Prod.ext rfl (Prod.ext rfl (Prod.ext ?_ ?_))
  · funext i
    simp only [tupleMul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [coordinatePartial_mul hfd hgd x i]
  · ext i j
    simp only [tupleMul, Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
    rw [fieldHessian_mul hf hg x i j]

theorem hasDerivWithinAt_expMul {V : Type} [Fintype V] {l u a : ℝ} {U W f dt : ℝ → (V → ℝ) → ℝ}
    (hUt : ∀ r ∈ Icc l u, ∀ y, HasDerivWithinAt (fun t ↦ U t y) (W r y) (Icc l u) r)
    (hft : ∀ r ∈ Icc l u, ∀ y, HasDerivWithinAt (fun t ↦ f t y) (dt r y) (Icc l u) r)
    {r : ℝ} (hr : r ∈ Icc l u) (y : V → ℝ) :
    HasDerivWithinAt (fun t ↦ Real.exp (a * U t y) * f t y)
      (Real.exp (a * U r y) * (dt r y + a * W r y * f r y)) (Icc l u) r := by
  have h1 := ((hUt r hr y).const_mul a).exp
  have h2 := h1.mul (hft r hr y)
  exact h2.congr_deriv (by ring)

theorem generator_identity {a c : ℝ} {U f : (V → ℝ) → ℝ} {dtv W : ℝ}
    (hU : ContDiff ℝ 2 U) (hf : ContDiff ℝ 2 f) (y : V → ℝ)
    (hW : W = -(c / 2) * (fieldLaplacian U y + a * ∑ i, coordinatePartial U y i ^ 2)) :
    Real.exp (a * U y) * (dtv + a * W * f y) +
        c / 2 * fieldLaplacian (fun z ↦ Real.exp (a * U z) * f z) y =
      Real.exp (a * U y) * (dtv + c / 2 * fieldLaplacian f y +
        c * a * ∑ i, coordinatePartial U y i * coordinatePartial f y i) := by
  set E := Real.exp (a * U y) with hEdef
  have hE : ContDiff ℝ 2 (fun z ↦ Real.exp (a * U z)) :=
    Real.contDiff_exp.comp (contDiff_const.mul hU)
  have hdiag : ∀ i, fieldHessian (fun z ↦ Real.exp (a * U z) * f z) y i i =
      E * fieldHessian f y i i + f y * (E * (a * fieldHessian U y i i + a ^ 2 * coordinatePartial U y i ^ 2))
        + 2 * (E * (a * coordinatePartial U y i) * coordinatePartial f y i) := by
    intro i
    rw [fieldHessian_mul hE hf y i i, fieldHessian_exp hU a y i i, coordinatePartial_exp
      (hU.differentiable (by norm_num)) a y i]
    ring
  have hLap : fieldLaplacian (fun z ↦ Real.exp (a * U z) * f z) y =
      E * fieldLaplacian f y + f y * (E * (a * fieldLaplacian U y + a ^ 2 * ∑ i, coordinatePartial U y i ^ 2))
        + 2 * (E * a * ∑ i, coordinatePartial U y i * coordinatePartial f y i) := by
    rw [fieldLaplacian_eq_sum, fieldLaplacian_eq_sum, fieldLaplacian_eq_sum]
    have hsum2 : ∑ i, E * (a * coordinatePartial U y i) * coordinatePartial f y i =
        E * a * ∑ i, coordinatePartial U y i * coordinatePartial f y i := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    simp only [hdiag, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hsum2]
  rw [hLap, hW]
  ring

theorem continuousOn_exp_jet {l u a : ℝ} {U W : ℝ → (V → ℝ) → ℝ}
    (hUd : ∀ r ∈ Icc l u, ContDiff ℝ 2 (U r))
    (hUc : ContinuousOn (fun q : ℝ × (V → ℝ) ↦ U q.1 q.2) (Icc l u ×ˢ (univ : Set (V → ℝ))))
    (hUg : ∀ i, ContinuousOn (fun q : ℝ × (V → ℝ) ↦ coordinatePartial (U q.1) q.2 i)
      (Icc l u ×ˢ (univ : Set (V → ℝ))))
    (hUH : ∀ i j, ContinuousOn (fun q : ℝ × (V → ℝ) ↦ fieldHessian (U q.1) q.2 i j)
      (Icc l u ×ˢ (univ : Set (V → ℝ))))
    (hWc : ContinuousOn (fun q : ℝ × (V → ℝ) ↦ W q.1 q.2) (Icc l u ×ˢ (univ : Set (V → ℝ)))) :
    ContinuousOn (fun q : ℝ × (V → ℝ) ↦
      (Real.exp (a * U q.1 q.2), Real.exp (a * U q.1 q.2) * (a * W q.1 q.2),
        coordinatePartial (fun z ↦ Real.exp (a * U q.1 z)) q.2,
        fieldHessian (fun z ↦ Real.exp (a * U q.1 z)) q.2))
      (Icc l u ×ˢ (univ : Set (V → ℝ))) := by
  set T := Icc l u ×ˢ (univ : Set (V → ℝ)) with hT
  have hEc : ContinuousOn (fun q : ℝ × (V → ℝ) ↦ Real.exp (a * U q.1 q.2)) T :=
    Real.continuous_exp.comp_continuousOn (continuousOn_const.mul hUc)
  have hG : ContinuousOn (fun q : ℝ × (V → ℝ) ↦ coordinatePartial (fun z ↦ Real.exp (a * U q.1 z)) q.2)
      T := by
    have hform : ContinuousOn (fun q : ℝ × (V → ℝ) ↦
        (fun i : V ↦ Real.exp (a * U q.1 q.2) * (a * coordinatePartial (U q.1) q.2 i))) T :=
      continuousOn_pi.2 fun i ↦ hEc.mul (continuousOn_const.mul (hUg i))
    refine hform.congr ?_
    rintro q hq
    dsimp only
    funext i
    exact coordinatePartial_exp ((hUd q.1 hq.1).differentiable (by norm_num)) a q.2 i
  have hH : ContinuousOn (fun q : ℝ × (V → ℝ) ↦ fieldHessian (fun z ↦ Real.exp (a * U q.1 z)) q.2) T := by
    have hform : ContinuousOn (fun q : ℝ × (V → ℝ) ↦
        (fun i j : V ↦ Real.exp (a * U q.1 q.2) * (a * fieldHessian (U q.1) q.2 i j +
          a ^ 2 * (coordinatePartial (U q.1) q.2 i * coordinatePartial (U q.1) q.2 j)))) T :=
      continuousOn_pi.2 fun i ↦ continuousOn_pi.2 fun j ↦
        hEc.mul ((continuousOn_const.mul (hUH i j)).add
          (continuousOn_const.mul ((hUg i).mul (hUg j))))
    refine hform.congr ?_
    rintro q hq
    dsimp only
    funext i j
    exact fieldHessian_exp (hUd q.1 hq.1) a q.2 i j
  have hEW : ContinuousOn (fun q : ℝ × (V → ℝ) ↦ Real.exp (a * U q.1 q.2) * (a * W q.1 q.2)) T :=
    hEc.mul (continuousOn_const.mul hWc)
  exact hEc.prodMk (hEW.prodMk (hG.prodMk hH))

theorem continuousOn_expMul_tuple {l u a : ℝ} {U W f dt : ℝ → (V → ℝ) → ℝ}
    (hUd : ∀ r ∈ Icc l u, ContDiff ℝ 2 (U r)) (hfd : ∀ r ∈ Icc l u, ContDiff ℝ 2 (f r))
    (hUc : ContinuousOn (fun q : ℝ × (V → ℝ) ↦ U q.1 q.2) (Icc l u ×ˢ (univ : Set (V → ℝ))))
    (hUg : ∀ i, ContinuousOn (fun q : ℝ × (V → ℝ) ↦ coordinatePartial (U q.1) q.2 i)
      (Icc l u ×ˢ (univ : Set (V → ℝ))))
    (hUH : ∀ i j, ContinuousOn (fun q : ℝ × (V → ℝ) ↦ fieldHessian (U q.1) q.2 i j)
      (Icc l u ×ˢ (univ : Set (V → ℝ))))
    (hWc : ContinuousOn (fun q : ℝ × (V → ℝ) ↦ W q.1 q.2) (Icc l u ×ˢ (univ : Set (V → ℝ))))
    (hfc : ContinuousOn (fun q : ℝ × (V → ℝ) ↦
      (f q.1 q.2, dt q.1 q.2, coordinatePartial (f q.1) q.2, fieldHessian (f q.1) q.2))
      (Icc l u ×ˢ (univ : Set (V → ℝ)))) :
    ContinuousOn (fun q : ℝ × (V → ℝ) ↦
      (Real.exp (a * U q.1 q.2) * f q.1 q.2,
        Real.exp (a * U q.1 q.2) * (dt q.1 q.2 + a * W q.1 q.2 * f q.1 q.2),
        coordinatePartial (fun z ↦ Real.exp (a * U q.1 z) * f q.1 z) q.2,
        fieldHessian (fun z ↦ Real.exp (a * U q.1 z) * f q.1 z) q.2))
      (Icc l u ×ˢ (univ : Set (V → ℝ))) := by
  have hJ := continuousOn_exp_jet (a := a) hUd hUc hUg hUH hWc
  have hcomb := tupleMul_continuous.comp_continuousOn (hJ.prodMk hfc)
  refine hcomb.congr ?_
  rintro q hq
  dsimp only
  have hEd : ContDiff ℝ 2 (fun z ↦ Real.exp (a * U q.1 z)) :=
    Real.contDiff_exp.comp (contDiff_const.mul (hUd q.1 hq.1))
  have key := tupleMul_eq hEd (hfd q.1 hq.1) (Real.exp (a * U q.1 q.2) * (a * W q.1 q.2))
    (dt q.1 q.2) q.2
  simp only [Function.comp_apply]
  rw [← key]
  refine Prod.ext rfl (Prod.ext ?_ (Prod.ext rfl rfl))
  · ring

theorem abs_sum_le_card {ι : Type} [Fintype ι] (g : ι → ℝ) (B : ℝ) (h : ∀ i, |g i| ≤ B) :
    |∑ i, g i| ≤ Fintype.card ι * B := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have : ∑ i, |g i| ≤ ∑ _i : ι, B := Finset.sum_le_sum fun i _ ↦ h i
  simpa using this

theorem exp_envelope {a M C1 : ℝ} (hM : 0 ≤ M) (hC1 : 0 ≤ C1) (x : V → ℝ) {u : ℝ}
    (hu : |u| ≤ M + C1 * ‖x‖) :
    Real.exp (a * u) ≤ Real.exp (|a| * (M + C1)) * Real.exp (|a| * (M + C1) * ‖x‖) := by
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hxn : 0 ≤ ‖x‖ := norm_nonneg _
  have ha : 0 ≤ |a| := abs_nonneg _
  have h1 : a * u ≤ |a| * |u| := by
    rw [← abs_mul]
    exact le_abs_self _
  have h2 : |a| * |u| ≤ |a| * (M + C1 * ‖x‖) := mul_le_mul_of_nonneg_left hu ha
  nlinarith [mul_nonneg ha hM, mul_nonneg ha hC1, mul_nonneg (mul_nonneg ha hC1) hxn,
    mul_nonneg (mul_nonneg ha hM) hxn]

theorem abs_W_le {a c C1 C2 : ℝ} {U : (V → ℝ) → ℝ} {W : ℝ}
    (hc : 0 ≤ c) (_hC1 : 0 ≤ C1) (_hC2 : 0 ≤ C2) (x : V → ℝ)
    (hgrad : ∀ i, |coordinatePartial U x i| ≤ C1) (hHess : ∀ i j, |fieldHessian U x i j| ≤ C2)
    (hW : W = -(c / 2) * (fieldLaplacian U x + a * ∑ i, coordinatePartial U x i ^ 2)) :
    |W| ≤ c / 2 * (Fintype.card V * C2 + |a| * (Fintype.card V * C1 ^ 2)) := by
  have hL : |fieldLaplacian U x| ≤ Fintype.card V * C2 := by
    rw [fieldLaplacian_eq_sum]
    exact abs_sum_le_card _ _ fun i ↦ hHess i i
  have hS : |∑ i, coordinatePartial U x i ^ 2| ≤ Fintype.card V * C1 ^ 2 := by
    refine abs_sum_le_card _ _ fun i ↦ ?_
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (hgrad i) 2
  have hc2 : 0 ≤ c / 2 := by linarith
  rw [hW, abs_mul, abs_neg, abs_of_nonneg hc2]
  have hS' : |a * ∑ i, coordinatePartial U x i ^ 2| ≤ |a| * (Fintype.card V * C1 ^ 2) := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left hS (abs_nonneg _)
  have h1 := abs_add_le (fieldLaplacian U x) (a * ∑ i, coordinatePartial U x i ^ 2)
  calc c / 2 * |fieldLaplacian U x + a * ∑ i, coordinatePartial U x i ^ 2|
      ≤ c / 2 * (|fieldLaplacian U x| + |a * ∑ i, coordinatePartial U x i ^ 2|) :=
        mul_le_mul_of_nonneg_left h1 hc2
    _ ≤ c / 2 * (Fintype.card V * C2 + |a| * (Fintype.card V * C1 ^ 2)) :=
        mul_le_mul_of_nonneg_left (add_le_add hL hS') hc2

theorem abs_mul_le_of {x y X Y : ℝ} (hx : |x| ≤ X) (hy : |y| ≤ Y) (hX : 0 ≤ X) :
    |x * y| ≤ X * Y := by
  rw [abs_mul]
  exact mul_le_mul hx hy (abs_nonneg _) hX

theorem expMul_bounds {l u a c Cf M C1 C2 : ℝ} {U W f dt : ℝ → (V → ℝ) → ℝ}
    (hc : 0 ≤ c) (hCf : 0 ≤ Cf) (hM : 0 ≤ M) (hC1 : 0 ≤ C1) (hC2 : 0 ≤ C2)
    (hUd : ∀ r ∈ Icc l u, ContDiff ℝ 2 (U r))
    (hfd : ∀ r ∈ Icc l u, ContDiff ℝ 2 (f r))
    (hgrad : ∀ r ∈ Icc l u, ∀ y i, |coordinatePartial (U r) y i| ≤ C1)
    (hHess : ∀ r ∈ Icc l u, ∀ y i j, |fieldHessian (U r) y i j| ≤ C2)
    (hgrow : ∀ r ∈ Icc l u, ∀ y, |U r y| ≤ M + C1 * ‖y‖)
    (hW : ∀ r y, W r y = -(c / 2) * (fieldLaplacian (U r) y + a * ∑ i, coordinatePartial (U r) y i ^ 2))
    (hfb : ∀ r ∈ Icc l u, ∀ x : V → ℝ, |f r x| ≤ Cf ∧ |dt r x| ≤ Cf ∧
      (∀ i, |coordinatePartial (f r) x i| ≤ Cf) ∧ (∀ i j, |fieldHessian (f r) x i j| ≤ Cf)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r ∈ Icc l u, ∀ x : V → ℝ,
      |Real.exp (a * U r x) * f r x| ≤ C * Real.exp (C * ‖x‖) ∧
      |Real.exp (a * U r x) * (dt r x + a * W r x * f r x)| ≤ C * Real.exp (C * ‖x‖) ∧
      (∀ i, |coordinatePartial (fun z ↦ Real.exp (a * U r z) * f r z) x i| ≤
        C * Real.exp (C * ‖x‖)) ∧
      (∀ i j, |fieldHessian (fun z ↦ Real.exp (a * U r z) * f r z) x i j| ≤
        C * Real.exp (C * ‖x‖)) := by
  obtain ⟨Bw, hBw⟩ : ∃ B : ℝ, B = c / 2 * (Fintype.card V * C2 + |a| * (Fintype.card V * C1 ^ 2)) :=
    ⟨_, rfl⟩
  have hBw0 : 0 ≤ Bw := by rw [hBw]; positivity
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = Cf * (2 + |a| * Bw + 3 * |a| * C1 + |a| * C2 + a ^ 2 * C1 ^ 2) :=
    ⟨_, rfl⟩
  have hA0 : 0 ≤ A := by rw [hA]; positivity
  have hAf : Cf ≤ A := by
    have hX : 0 ≤ |a| * Bw + 3 * |a| * C1 + |a| * C2 + a ^ 2 * C1 ^ 2 := by positivity
    rw [hA]
    nlinarith [mul_nonneg hCf hX]
  have hAdt : Cf + |a| * Bw * Cf ≤ A := by
    have hX : 0 ≤ 3 * Cf * |a| * C1 + Cf * |a| * C2 + Cf * a ^ 2 * C1 ^ 2 := by positivity
    rw [hA]
    nlinarith [hX]
  have hAgr : Cf + Cf * (|a| * C1) ≤ A := by
    have hX : 0 ≤ Cf * |a| * C1 * 2 + Cf * |a| * C2 + Cf * a ^ 2 * C1 ^ 2 + Cf * |a| * Bw := by
      positivity
    rw [hA]
    nlinarith [hX]
  have hAhs : Cf + Cf * (|a| * C2 + a ^ 2 * (C1 * C1)) + 2 * (Cf * (|a| * C1)) ≤ A := by
    have hX : 0 ≤ Cf * |a| * Bw + Cf * |a| * C1 := by positivity
    rw [hA]
    nlinarith [hX]
  obtain ⟨C, hC⟩ : ∃ C : ℝ, C = A * Real.exp (|a| * (M + C1)) + |a| * (M + C1) := ⟨_, rfl⟩
  have hK0 : 0 ≤ |a| * (M + C1) := by positivity
  have hC0 : 0 ≤ C := by rw [hC]; positivity
  have hKC : |a| * (M + C1) ≤ C := by
    rw [hC]
    exact le_add_of_nonneg_left (by positivity)
  have hCA : A * Real.exp (|a| * (M + C1)) ≤ C := by
    rw [hC]
    exact le_add_of_nonneg_right hK0
  refine ⟨C, hC0, fun r hr x ↦ ?_⟩
  obtain ⟨G, hGdef⟩ : ∃ G : ℝ, G = Real.exp (|a| * (M + C1)) * Real.exp (|a| * (M + C1) * ‖x‖) :=
    ⟨_, rfl⟩
  have hG0 : 0 ≤ G := by rw [hGdef]; positivity
  have hAG : A * G ≤ C * Real.exp (C * ‖x‖) := by
    rw [hGdef]
    have h1 : A * (Real.exp (|a| * (M + C1)) * Real.exp (|a| * (M + C1) * ‖x‖)) =
        (A * Real.exp (|a| * (M + C1))) * Real.exp (|a| * (M + C1) * ‖x‖) := by ring
    rw [h1]
    exact mul_le_mul hCA
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hKC (norm_nonneg x)))
      (Real.exp_nonneg _) hC0
  have hEGx : |Real.exp (a * U r x)| ≤ G := by
    rw [abs_of_pos (Real.exp_pos _), hGdef]
    exact exp_envelope (a := a) hM hC1 x (hgrow r hr x)
  have hEdiff : Differentiable ℝ (U r) := (hUd r hr).differentiable (by norm_num)
  have hfdiff : Differentiable ℝ (f r) := (hfd r hr).differentiable (by norm_num)
  have hEexp : ContDiff ℝ 2 (fun z ↦ Real.exp (a * U r z)) :=
    Real.contDiff_exp.comp (contDiff_const.mul (hUd r hr))
  have hEexpd : Differentiable ℝ (fun z ↦ Real.exp (a * U r z)) :=
    hEexp.differentiable (by norm_num)
  obtain ⟨hf1, hdt1, hfg, hfh⟩ := hfb r hr x

  have b1 : |Real.exp (a * U r x) * f r x| ≤ A * G := by
    calc |Real.exp (a * U r x) * f r x| ≤ G * Cf := abs_mul_le_of hEGx hf1 hG0
      _ ≤ G * A := mul_le_mul_of_nonneg_left hAf hG0
      _ = A * G := mul_comm _ _

  have hWb : |W r x| ≤ Bw := by
    rw [hBw]
    exact abs_W_le hc hC1 hC2 x (fun i ↦ hgrad r hr x i) (fun i j ↦ hHess r hr x i j) (hW r x)
  have b2 : |Real.exp (a * U r x) * (dt r x + a * W r x * f r x)| ≤ A * G := by
    have h2 : |a * W r x * f r x| ≤ |a| * Bw * Cf := by
      rw [abs_mul, abs_mul]
      exact mul_le_mul (mul_le_mul_of_nonneg_left hWb (abs_nonneg a)) hf1 (abs_nonneg _)
        (mul_nonneg (abs_nonneg _) hBw0)
    have hin : |dt r x + a * W r x * f r x| ≤ Cf + |a| * Bw * Cf :=
      (abs_add_le _ _).trans (add_le_add hdt1 h2)
    calc |Real.exp (a * U r x) * (dt r x + a * W r x * f r x)| ≤ G * (Cf + |a| * Bw * Cf) :=
          abs_mul_le_of hEGx hin hG0
      _ ≤ A * G := by rw [mul_comm A G]; exact mul_le_mul_of_nonneg_left hAdt hG0

  have hy : ∀ i, |Real.exp (a * U r x) * (a * coordinatePartial (U r) x i)| ≤ G * (|a| * C1) := by
    intro i
    have hm : |a * coordinatePartial (U r) x i| ≤ |a| * C1 :=
      abs_mul_le_of (le_refl |a|) (hgrad r hr x i) (abs_nonneg a)
    exact abs_mul_le_of hEGx hm hG0
  have bgrad : ∀ i, |coordinatePartial (fun z ↦ Real.exp (a * U r z) * f r z) x i| ≤ A * G := by
    intro i
    rw [coordinatePartial_mul hEexpd hfdiff x i, coordinatePartial_exp (hUd r hr |>.differentiable (by norm_num)) a x i]
    have hX : |Real.exp (a * U r x) * coordinatePartial (f r) x i| ≤ G * Cf :=
      abs_mul_le_of hEGx (hfg i) hG0
    have hY : |f r x * (Real.exp (a * U r x) * (a * coordinatePartial (U r) x i))| ≤
        Cf * (G * (|a| * C1)) := abs_mul_le_of hf1 (hy i) hCf
    calc _ ≤ |Real.exp (a * U r x) * coordinatePartial (f r) x i| +
          |f r x * (Real.exp (a * U r x) * (a * coordinatePartial (U r) x i))| := abs_add_le _ _
      _ ≤ G * Cf + Cf * (G * (|a| * C1)) := add_le_add hX hY
      _ = G * (Cf + Cf * (|a| * C1)) := by ring
      _ ≤ G * A := mul_le_mul_of_nonneg_left hAgr hG0
      _ = A * G := mul_comm _ _

  have hK : ∀ i j, |a * fieldHessian (U r) x i j + a ^ 2 * (coordinatePartial (U r) x i * coordinatePartial (U r) x j)| ≤ |a| * C2 + a ^ 2 * (C1 * C1) := by
    intro i j
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · exact abs_mul_le_of (le_refl |a|) (hHess r hr x i j) (abs_nonneg a)
    · rw [abs_mul, abs_of_nonneg (sq_nonneg a)]
      exact mul_le_mul_of_nonneg_left (abs_mul_le_of (hgrad r hr x i) (hgrad r hr x j) hC1) (sq_nonneg a)
  have bhess : ∀ i j, |fieldHessian (fun z ↦ Real.exp (a * U r z) * f r z) x i j| ≤ A * G := by
    intro i j
    rw [fieldHessian_mul hEexp (hfd r hr) x i j, fieldHessian_exp (hUd r hr) a x i j,
      coordinatePartial_exp (hUd r hr |>.differentiable (by norm_num)) a x i,
      coordinatePartial_exp (hUd r hr |>.differentiable (by norm_num)) a x j]
    have hT1 : |Real.exp (a * U r x) * fieldHessian (f r) x i j| ≤ G * Cf :=
      abs_mul_le_of hEGx (hfh i j) hG0
    have hT2 : |f r x * (Real.exp (a * U r x) * (a * fieldHessian (U r) x i j +
        a ^ 2 * (coordinatePartial (U r) x i * coordinatePartial (U r) x j)))| ≤
        Cf * (G * (|a| * C2 + a ^ 2 * (C1 * C1))) :=
      abs_mul_le_of hf1 (abs_mul_le_of hEGx (hK i j) hG0) hCf
    have hT3a : |Real.exp (a * U r x) * (a * coordinatePartial (U r) x j) * coordinatePartial (f r) x i|
        ≤ G * (|a| * C1) * Cf := abs_mul_le_of (hy j) (hfg i) (mul_nonneg hG0 (mul_nonneg (abs_nonneg a) hC1))
    have hT3b : |Real.exp (a * U r x) * (a * coordinatePartial (U r) x i) * coordinatePartial (f r) x j|
        ≤ G * (|a| * C1) * Cf := abs_mul_le_of (hy i) (hfg j) (mul_nonneg hG0 (mul_nonneg (abs_nonneg a) hC1))
    have hsum : G * Cf + Cf * (G * (|a| * C2 + a ^ 2 * (C1 * C1))) + (G * (|a| * C1) * Cf + G * (|a| * C1) * Cf)
        = G * (Cf + Cf * (|a| * C2 + a ^ 2 * (C1 * C1)) + 2 * (Cf * (|a| * C1))) := by ring
    have hfin : G * (Cf + Cf * (|a| * C2 + a ^ 2 * (C1 * C1)) + 2 * (Cf * (|a| * C1))) ≤ A * G := by
      rw [mul_comm A G]
      exact mul_le_mul_of_nonneg_left hAhs hG0
    refine le_trans ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) (abs_add_le _ _))) ?_
    linarith [hT1, hT2, hT3a, hT3b, hsum, hfin]
  refine ⟨b1.trans hAG, b2.trans hAG, fun i ↦ (bgrad i).trans hAG, fun i j ↦ (bhess i j).trans hAG⟩

end

end SpinGlass.W.GK055
