-- Modified for this formalization. See THIRD_PARTY_NOTICES.md.
module

/- SPDX-License-Identifier: Apache-2.0 -/

public import Parisi.Vendor.Scalar.SpinGlassOrder.BP.GC.Statements
public import Mathlib.Analysis.Calculus.Deriv.Pi
public import Mathlib.Analysis.Calculus.FDeriv.Pi
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM
public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Topology.Instances.Matrix

@[expose] public section

set_option autoImplicit false

namespace SpinGlass.W.GC012

open SpinGlass.BP.GRID0 SpinGlass.BP.GC Set
open scoped Classical

noncomputable section

theorem coordinatePartial_eq_fderiv {V : Type} [Fintype V] {h : (V → ℝ) → ℝ} (hh : Differentiable ℝ h)
    (x : V → ℝ) (i : V) :
    coordinatePartial h x i = fderiv ℝ h x (Pi.single i 1) := by
  have h1 : HasDerivAt (Function.update x i) (Pi.single i (1 : ℝ)) (x i) :=
    hasDerivAt_update x i (x i)
  have h2 := (hh (Function.update x i (x i))).hasFDerivAt.comp_hasDerivAt (x i) h1
  rw [Function.update_eq_self] at h2
  unfold coordinatePartial
  exact h2.deriv

theorem differentiable_coordinatePartial {V : Type} [Fintype V] {h : (V → ℝ) → ℝ} (hh : ContDiff ℝ 2 h)
    (i : V) : Differentiable ℝ (fun y ↦ coordinatePartial h y i) := by
  have hfd : Differentiable ℝ (fderiv ℝ h) :=
    (hh.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  have hfun : (fun y ↦ coordinatePartial h y i) = fun y ↦ fderiv ℝ h y (Pi.single i 1) :=
    funext fun y ↦ coordinatePartial_eq_fderiv (hh.differentiable (by norm_num)) y i
  rw [hfun]
  exact hfd.clm_apply (differentiable_const _)

theorem coordinatePartial_add {V : Type} [Fintype V] {A B : (V → ℝ) → ℝ} (hA : Differentiable ℝ A)
    (hB : Differentiable ℝ B) (x : V → ℝ) (i : V) :
    coordinatePartial (fun y ↦ A y + B y) x i =
      coordinatePartial A x i + coordinatePartial B x i := by
  have hAB : Differentiable ℝ (fun y ↦ A y + B y) := hA.add hB
  have hderiv : fderiv ℝ (fun y ↦ A y + B y) x = fderiv ℝ A x + fderiv ℝ B x :=
    ((hA x).hasFDerivAt.add (hB x).hasFDerivAt).fderiv
  rw [coordinatePartial_eq_fderiv hAB x i, hderiv,
    coordinatePartial_eq_fderiv hA x i, coordinatePartial_eq_fderiv hB x i]
  rfl

theorem coordinatePartial_mul {V : Type} [Fintype V] {f g : (V → ℝ) → ℝ} (hf : Differentiable ℝ f)
    (hg : Differentiable ℝ g) (x : V → ℝ) (i : V) :
    coordinatePartial (fun y ↦ f y * g y) x i =
      f x * coordinatePartial g x i + g x * coordinatePartial f x i := by
  have hfg : Differentiable ℝ (fun y ↦ f y * g y) := hf.mul hg
  have hderiv : fderiv ℝ (fun y ↦ f y * g y) x =
      f x • fderiv ℝ g x + g x • fderiv ℝ f x :=
    ((hf x).hasFDerivAt.mul (hg x).hasFDerivAt).fderiv
  rw [coordinatePartial_eq_fderiv hfg x i, hderiv,
    coordinatePartial_eq_fderiv hg x i, coordinatePartial_eq_fderiv hf x i]
  simp only [add_apply, smul_apply, smul_eq_mul]

theorem fieldHessian_mul {V : Type} [Fintype V] {f g : (V → ℝ) → ℝ} (hf : ContDiff ℝ 2 f)
    (hg : ContDiff ℝ 2 g) (x : V → ℝ) (i j : V) :
    fieldHessian (fun y ↦ f y * g y) x i j =
      f x * fieldHessian g x i j + g x * fieldHessian f x i j +
        (coordinatePartial f x j * coordinatePartial g x i +
          coordinatePartial f x i * coordinatePartial g x j) := by
  have hfd : Differentiable ℝ f := hf.differentiable (by norm_num)
  have hgd : Differentiable ℝ g := hg.differentiable (by norm_num)
  have hG : Differentiable ℝ (fun y ↦ coordinatePartial g y i) :=
    differentiable_coordinatePartial hg i
  have hK : Differentiable ℝ (fun y ↦ coordinatePartial f y i) :=
    differentiable_coordinatePartial hf i
  have hfun : (fun y ↦ coordinatePartial (fun z ↦ f z * g z) y i) =
      fun y ↦ f y * coordinatePartial g y i + g y * coordinatePartial f y i :=
    funext fun y ↦ coordinatePartial_mul hfd hgd y i
  have hA1 : Differentiable ℝ (fun y ↦ f y * coordinatePartial g y i) := hfd.mul hG
  have hB1 : Differentiable ℝ (fun y ↦ g y * coordinatePartial f y i) := hgd.mul hK
  unfold fieldHessian
  rw [hfun, coordinatePartial_add hA1 hB1,
    coordinatePartial_mul hfd hG x j, coordinatePartial_mul hgd hK x j]
  ring

theorem fieldLaplacian_eq_sum {V : Type} [Fintype V] (h : (V → ℝ) → ℝ) (x : V → ℝ) :
    fieldLaplacian h x = ∑ i, fieldHessian h x i i := rfl

abbrev Jet (V : Type) := ℝ × ℝ × (V → ℝ) × Matrix V V ℝ

def tupleMul {V : Type} (a b : Jet V) : Jet V :=
  (a.1 * b.1, a.2.1 * b.1 + a.1 * b.2.1, a.1 • b.2.2.1 + b.1 • a.2.2.1,
    a.1 • b.2.2.2 + b.1 • a.2.2.2 +
      Matrix.of fun i j ↦ a.2.2.1 j * b.2.2.1 i + a.2.2.1 i * b.2.2.1 j)

theorem tupleMul_continuous {V : Type} :
    Continuous (fun p : Jet V × Jet V ↦ tupleMul p.1 p.2) := by
  unfold tupleMul
  fun_prop

def tupleAt {V : Type} (f df : ℝ → (V → ℝ) → ℝ) (z : ℝ × (V → ℝ)) : Jet V :=
  (f z.1 z.2, df z.1 z.2, coordinatePartial (f z.1) z.2, fieldHessian (f z.1) z.2)

theorem tupleMul_eq {V : Type} [Fintype V] {f g : (V → ℝ) → ℝ} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (dfv dgv : ℝ) (x : V → ℝ) :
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

theorem abs_mul_le_of {a b A B : ℝ} (ha : |a| ≤ A) (hb : |b| ≤ B) (hA : 0 ≤ A) (_hB : 0 ≤ B) :
    |a * b| ≤ A * B := by
  rw [abs_mul]
  exact mul_le_mul ha hb (abs_nonneg _) hA

theorem transition_mul {V : Type} [Fintype V] {l u : ℝ} {f g df dg : ℝ → (V → ℝ) → ℝ}
    (hf : IsTransitionTest l u f df) (hg : IsTransitionTest l u g dg) :
    IsTransitionTest l u (fun r x ↦ f r x * g r x) (fun r x ↦ df r x * g r x + f r x * dg r x) := by
  obtain ⟨hfd, hfc, Cf, hCf⟩ := hf
  obtain ⟨hgd, hgc, Cg, hCg⟩ := hg
  refine ⟨?_, ?_, ?_⟩
  · intro r hr
    refine ⟨(hfd r hr).1.mul (hgd r hr).1, fun x ↦ ?_⟩
    exact ((hfd r hr).2 x).mul ((hgd r hr).2 x)
  · have hfc' : ContinuousOn (tupleAt f df) (Icc l u ×ˢ univ) := hfc
    have hgc' : ContinuousOn (tupleAt g dg) (Icc l u ×ˢ univ) := hgc
    have hcomb : ContinuousOn (fun z ↦ tupleMul (tupleAt f df z) (tupleAt g dg z))
        (Icc l u ×ˢ univ) :=
      tupleMul_continuous.comp_continuousOn (hfc'.prodMk hgc')
    refine hcomb.congr ?_
    rintro ⟨r, x⟩ hz
    exact tupleMul_eq (hfd r hz.1).1 (hgd r hz.1).1 (df r x) (dg r x) x
  · refine ⟨4 * (|Cf| + |Cg|) ^ 2, ?_⟩
    intro r hr x
    dsimp only
    obtain ⟨hf1, hf2, hf3, hf4⟩ := hCf r hr x
    obtain ⟨hg1, hg2, hg3, hg4⟩ := hCg r hr x
    have hfr : ContDiff ℝ 2 (f r) := (hfd r hr).1
    have hgr : ContDiff ℝ 2 (g r) := (hgd r hr).1
    have hA : 0 ≤ |Cf| := abs_nonneg _
    have hB : 0 ≤ |Cg| := abs_nonneg _
    have hAB0 : 0 ≤ |Cf| * |Cg| := mul_nonneg hA hB
    have hBA : |Cg| * |Cf| = |Cf| * |Cg| := mul_comm _ _
    have hAB : 4 * (|Cf| * |Cg|) ≤ 4 * (|Cf| + |Cg|) ^ 2 := by
      nlinarith [sq_nonneg |Cf|, sq_nonneg |Cg|, mul_nonneg hA hB]
    have F0 : |f r x| ≤ |Cf| := hf1.trans (le_abs_self _)
    have dF0 : |df r x| ≤ |Cf| := hf2.trans (le_abs_self _)
    have dF : ∀ i, |coordinatePartial (f r) x i| ≤ |Cf| := fun i ↦ (hf3 i).trans (le_abs_self _)
    have HF : ∀ i j, |fieldHessian (f r) x i j| ≤ |Cf| := fun i j ↦ (hf4 i j).trans (le_abs_self _)
    have G0 : |g r x| ≤ |Cg| := hg1.trans (le_abs_self _)
    have dG0 : |dg r x| ≤ |Cg| := hg2.trans (le_abs_self _)
    have dG : ∀ i, |coordinatePartial (g r) x i| ≤ |Cg| := fun i ↦ (hg3 i).trans (le_abs_self _)
    have HG : ∀ i j, |fieldHessian (g r) x i j| ≤ |Cg| := fun i j ↦ (hg4 i j).trans (le_abs_self _)
    refine ⟨?_, ?_, ?_, ?_⟩
    · linarith [abs_mul_le_of F0 G0 hA hB]
    · have h1 := abs_add_le (df r x * g r x) (f r x * dg r x)
      linarith [abs_mul_le_of dF0 G0 hA hB, abs_mul_le_of F0 dG0 hA hB]
    · intro i
      rw [coordinatePartial_mul (hfr.differentiable (by norm_num))
        (hgr.differentiable (by norm_num)) x i]
      have h1 := abs_add_le (f r x * coordinatePartial (g r) x i)
        (g r x * coordinatePartial (f r) x i)
      linarith [abs_mul_le_of F0 (dG i) hA hB, abs_mul_le_of G0 (dF i) hB hA]
    · intro i j
      rw [fieldHessian_mul hfr hgr x i j]
      have h1 := abs_add_le (f r x * fieldHessian (g r) x i j + g r x * fieldHessian (f r) x i j)
        (coordinatePartial (f r) x j * coordinatePartial (g r) x i +
          coordinatePartial (f r) x i * coordinatePartial (g r) x j)
      have h2 := abs_add_le (f r x * fieldHessian (g r) x i j) (g r x * fieldHessian (f r) x i j)
      have h3 := abs_add_le (coordinatePartial (f r) x j * coordinatePartial (g r) x i)
        (coordinatePartial (f r) x i * coordinatePartial (g r) x j)
      linarith [abs_mul_le_of F0 (HG i j) hA hB, abs_mul_le_of G0 (HF i j) hB hA,
        abs_mul_le_of (dF j) (dG i) hA hB, abs_mul_le_of (dF i) (dG j) hA hB]

theorem main : SpinGlass.BP.GC.TransitionProductRule := by
  intro V _ p b l u a f g df dg hf hg
  dsimp only
  refine ⟨transition_mul hf hg, fun r hr x ↦ ?_⟩
  obtain ⟨hfd0, -, -, -⟩ := hf
  obtain ⟨hgd0, -, -, -⟩ := hg
  have hfr : ContDiff ℝ 2 (f r) := (hfd0 r hr).1
  have hgr : ContDiff ℝ 2 (g r) := (hgd0 r hr).1
  have hfdiff : Differentiable ℝ (f r) := hfr.differentiable (by norm_num)
  have hgdiff : Differentiable ℝ (g r) := hgr.differentiable (by norm_num)
  have hgrad : ∀ i, coordinatePartial (fun y ↦ f r y * g r y) x i =
      f r x * coordinatePartial (g r) x i + g r x * coordinatePartial (f r) x i :=
    fun i ↦ coordinatePartial_mul hfdiff hgdiff x i
  have hdiag : ∀ i, fieldHessian (fun y ↦ f r y * g r y) x i i =
      f r x * fieldHessian (g r) x i i + g r x * fieldHessian (f r) x i i +
        2 * (coordinatePartial (f r) x i * coordinatePartial (g r) x i) := by
    intro i
    rw [fieldHessian_mul hfr hgr x i i]
    ring
  have hlap : fieldLaplacian (fun y ↦ f r y * g r y) x =
      f r x * fieldLaplacian (g r) x + g r x * fieldLaplacian (f r) x +
        2 * ∑ i, coordinatePartial (f r) x i * coordinatePartial (g r) x i := by
    simp only [fieldLaplacian_eq_sum, hdiag, Finset.sum_add_distrib, Finset.mul_sum]
  have hmag : ∑ i, p.magnetization b r x i * coordinatePartial (fun y ↦ f r y * g r y) x i =
      f r x * ∑ i, p.magnetization b r x i * coordinatePartial (g r) x i +
        g r x * ∑ i, p.magnetization b r x i * coordinatePartial (f r) x i := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hgrad i]
    ring
  simp only [Trial.generator]
  rw [hlap, hmag]
  ring

end

end SpinGlass.W.GC012
