-- Modified for this formalization. See THIRD_PARTY_NOTICES.md.
module

/- SPDX-License-Identifier: Apache-2.0 -/

public import Parisi.Vendor.Scalar.SpinGlassOrder.BP.GS.Statements
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic

@[expose] public section

namespace SpinGlass.W.GS032

open scoped MatrixOrder

theorem trace_mul_psd_nonneg {V : Type} [Fintype V] [DecidableEq V] (C B : Matrix V V ℝ)
    (hC : C.PosSemidef) (hB : B.PosSemidef) : 0 ≤ Matrix.trace (C * B) := by

  have hS : 0 ≤ CFC.sqrt C := CFC.sqrt_nonneg C
  have hSpsd : (CFC.sqrt C).PosSemidef := Matrix.nonneg_iff_posSemidef.mp hS
  have hSherm : (CFC.sqrt C).conjTranspose = CFC.sqrt C := hSpsd.isHermitian.eq
  have hsq : C = CFC.sqrt C * CFC.sqrt C := by
    have h := CFC.sq_sqrt C hC.nonneg
    rw [sq] at h
    exact h.symm

  have hcyc : Matrix.trace (C * B) = Matrix.trace (CFC.sqrt C * B * CFC.sqrt C) := by
    conv_lhs => rw [hsq]
    rw [Matrix.mul_assoc, Matrix.trace_mul_comm (CFC.sqrt C) (CFC.sqrt C * B)]

  have hconj : (CFC.sqrt C * B * (CFC.sqrt C).conjTranspose).PosSemidef :=
    hB.mul_mul_conjTranspose_same (CFC.sqrt C)
  rw [hcyc]
  rw [hSherm] at hconj
  exact hconj.trace_nonneg

theorem main : SpinGlass.BP.GS.TraceSquareMonotone := by
  classical
  intro V _ A B hB hAB
  obtain ⟨C, hCdef⟩ : ∃ C : Matrix V V ℝ, C = A - B := ⟨_, rfl⟩
  have hA : A = C + B := by rw [hCdef, sub_add_cancel]
  have hC : C.PosSemidef := by rw [hCdef]; exact hAB
  have h1 : 0 ≤ Matrix.trace (C * C) := trace_mul_psd_nonneg C C hC hC
  have h2 : 0 ≤ Matrix.trace (C * B) := trace_mul_psd_nonneg C B hC hB
  have h3 : Matrix.trace (B * C) = Matrix.trace (C * B) := Matrix.trace_mul_comm B C
  rw [hA]
  simp only [add_mul, mul_add, Matrix.trace_add]
  linarith

end SpinGlass.W.GS032
