-- Modified for this formalization. See THIRD_PARTY_NOTICES.md.
/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Calculus.FDeriv.Linear
public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Add

@[expose] public section

namespace Real

open Finset

variable {ι : Type*} [Fintype ι]

noncomputable def dotL (x : ι → ℝ) : (ι → ℝ) →L[ℝ] ℝ :=
  ∑ i, x i • ContinuousLinearMap.proj i

@[simp]
theorem dotL_apply (x v : ι → ℝ) : dotL x v = v ⬝ᵥ x := by
  simp [dotL, dotProduct, mul_comm]

theorem hasFDerivAt_dotProduct (x w : ι → ℝ) : HasFDerivAt (fun w => w ⬝ᵥ x) (dotL x) w := by
  convert (dotL x).hasFDerivAt (x := w) using 1
  funext v
  simp

theorem hasDerivWithinAt_dotProduct {x : ℝ → ι → ℝ} {x' : ι → ℝ} {s : Set ℝ} {t : ℝ}
    (v : ι → ℝ) (hx : HasDerivWithinAt x x' s t) :
    HasDerivWithinAt (fun τ => v ⬝ᵥ x τ) (v ⬝ᵥ x') s t := by
  have h := (hasFDerivAt_dotProduct v (x t)).comp_hasDerivWithinAt t hx
  rw [dotL_apply] at h
  convert h using 1
  · ext τ
    simp [dotProduct_comm]
  · rw [dotProduct_comm]

theorem hasGradientAt_ofLp {f : (ι → ℝ) → ℝ} {g z : ι → ℝ} (hf : HasFDerivAt f (dotL g) z) :
    HasGradientAt (fun w : EuclideanSpace ℝ ι => f (WithLp.ofLp w)) (WithLp.toLp 2 g)
      (WithLp.toLp 2 z) := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have e : InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι) (WithLp.toLp 2 g) =
      (dotL g).comp (EuclideanSpace.equiv ι ℝ : EuclideanSpace ℝ ι →L[ℝ] ι → ℝ) := by
    refine ContinuousLinearMap.ext fun v => ?_
    simp [PiLp.inner_apply, dotProduct, mul_comm]
  rw [e]
  exact hf.comp (WithLp.toLp 2 z) (EuclideanSpace.equiv ι ℝ).hasFDerivAt

theorem hasDerivAt_line_of_hasFDerivAt {f : (ι → ℝ) → ℝ} {g z : ι → ℝ}
    (hf : HasFDerivAt f (dotL g) z) (v : ι → ℝ) :
    HasDerivAt (fun t : ℝ => f (z + t • v)) (v ⬝ᵥ g) 0 := by
  have hline : HasDerivAt (fun t : ℝ => z + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add z
  have := (by simpa using hf : HasFDerivAt f (dotL g) (z + (0 : ℝ) • v)).comp_hasDerivAt 0 hline
  rw [dotL_apply] at this
  exact this

end Real
