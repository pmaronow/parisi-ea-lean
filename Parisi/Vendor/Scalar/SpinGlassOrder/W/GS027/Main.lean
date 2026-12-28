-- Modified for this formalization. See THIRD_PARTY_NOTICES.md.
module

/- SPDX-License-Identifier: Apache-2.0 -/

public import Parisi.Vendor.Scalar.SpinGlassOrder.BP.GS.Statements
public import Mathlib.Analysis.Matrix.PosDef

@[expose] public section

set_option autoImplicit false

namespace SpinGlass.W.GS027

open Matrix

noncomputable section

private lemma diag_le_of_sub_posSemidef {V : Type} [Fintype V] [DecidableEq V]
    {A : Matrix V V ℝ} {R : ℝ} (h : (R • (1 : Matrix V V ℝ) - A).PosSemidef) (i : V) :
    A i i ≤ R := by
  have h0 := h.diag_nonneg (i := i)
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul,
    mul_one] at h0
  linarith

private lemma abs_entry_le_of_psd {V : Type} [Fintype V] [DecidableEq V]
    {A : Matrix V V ℝ} {R : ℝ} (hA : A.PosSemidef)
    (h : (R • (1 : Matrix V V ℝ) - A).PosSemidef) (i j : V) :
    |A i j| ≤ R := by
  have hsym : A j i = A i j := by
    have := hA.isHermitian.apply j i
    simpa using this.symm
  have hii := diag_le_of_sub_posSemidef h i
  have hjj := diag_le_of_sub_posSemidef h j
  have hq := (posSemidef_iff_dotProduct_mulVec.mp hA).2
  have q1 := hq (Pi.single i 1 + Pi.single j 1)
  have q2 := hq (Pi.single i 1 - Pi.single j 1)
  have e1 : star (Pi.single i 1 + Pi.single j 1 : V → ℝ) ⬝ᵥ
      (A *ᵥ (Pi.single i 1 + Pi.single j 1)) = A i i + A i j + A j i + A j j := by
    simp only [star_trivial, mulVec_add, mulVec_single_one, col_apply, dotProduct_add,
      add_dotProduct, single_dotProduct, one_mul]
    ring_nf
  have e2 : star (Pi.single i 1 - Pi.single j 1 : V → ℝ) ⬝ᵥ
      (A *ᵥ (Pi.single i 1 - Pi.single j 1)) = A i i - A i j - A j i + A j j := by
    simp only [star_trivial, mulVec_sub, mulVec_single_one, col_apply, dotProduct_sub,
      sub_dotProduct, single_dotProduct, one_mul]
    ring_nf
  rw [e1] at q1
  rw [e2] at q2
  rw [abs_le]
  constructor <;> linarith

private lemma conj_unit {V : Type} [Fintype V] [DecidableEq V] (U D : Matrix V V ℝ)
    (hU : star U * U = 1) : star U * (U * D * star U) * U = D := by
  calc star U * (U * D * star U) * U
      = (star U * U) * D * (star U * U) := by simp only [mul_assoc]
    _ = D := by rw [hU]; simp

private lemma conj_sub_mul {V : Type} [Fintype V] [DecidableEq V]
    (U N : Matrix V V ℝ) (hU : star U * U = 1) (R : ℝ) :
    R • (U * N * star U) - (U * N * star U) * (U * N * star U) =
      U * (R • N - N * N) * star U := by
  have h1 : (U * N * star U) * (U * N * star U) = U * (N * N) * star U := by
    calc (U * N * star U) * (U * N * star U)
        = U * N * (star U * U) * N * star U := by simp only [mul_assoc]
      _ = U * (N * N) * star U := by rw [hU]; simp only [mul_one, mul_assoc]
  rw [h1]
  simp only [mul_sub, sub_mul, Matrix.mul_smul, Matrix.smul_mul, mul_assoc]

open scoped ComplexOrder in

private lemma posSemidef_diagonal_of_nonneg {V : Type} [Fintype V] [DecidableEq V]
    {d : V → ℝ} (h : ∀ i, 0 ≤ d i) : (diagonal d).PosSemidef :=
  PosSemidef.diagonal (fun i => h i)

private lemma square_psd_of_psd {V : Type} [Fintype V] [DecidableEq V]
    {A : Matrix V V ℝ} {R : ℝ} (hA : A.PosSemidef)
    (h : (R • (1 : Matrix V V ℝ) - A).PosSemidef) :
    (R • A - A * A).PosSemidef := by
  have hH : A.IsHermitian := hA.isHermitian
  set U : Matrix V V ℝ := (Matrix.IsHermitian.eigenvectorUnitary hH : Matrix V V ℝ) with hUdef
  set e : V → ℝ := Matrix.IsHermitian.eigenvalues hH with he
  have hU : star U * U = 1 := by rw [hUdef]; exact Unitary.coe_star_mul_self _
  have hS : A = U * diagonal e * star U := by
    simpa [he, hUdef] using Matrix.IsHermitian.spectral_theorem hH
  have hN : star U * A * U = diagonal e := by
    conv_lhs => rw [hS]
    exact conj_unit U (diagonal e) hU
  have hAeq : U * (star U * A * U) * star U = A := by
    rw [hN]; exact hS.symm
  have hE : star U * (R • (1 : Matrix V V ℝ) - A) * U = R • (1 : Matrix V V ℝ) - diagonal e := by
    simp only [mul_sub, sub_mul, Matrix.mul_smul, Matrix.smul_mul, mul_one, hU, hN]
  have hEpsd : (R • (1 : Matrix V V ℝ) - diagonal e).PosSemidef := by
    rw [← hE]
    exact h.conjTranspose_mul_mul_same U
  have hle : ∀ i, e i ≤ R := by
    intro i
    have h0 := hEpsd.diag_nonneg (i := i)
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one,
      diagonal_apply_eq] at h0
    linarith
  have hge : ∀ i, 0 ≤ e i := fun i => Matrix.PosSemidef.eigenvalues_nonneg hA i
  have hdiag : (diagonal (fun i => R * e i - e i * e i)).PosSemidef := by
    refine posSemidef_diagonal_of_nonneg fun i => ?_
    have := hle i
    have := hge i
    show 0 ≤ R * e i - e i * e i
    nlinarith
  have key := conj_sub_mul U (star U * A * U) hU R
  rw [hAeq] at key
  rw [hN] at key
  rw [key]
  have hdd : R • diagonal e - diagonal e * diagonal e =
      diagonal (fun i => R * e i - e i * e i) := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij]
  rw [hdd]
  exact hdiag.mul_mul_conjTranspose_same U

theorem main : SpinGlass.BP.GS.HessianSquareBound := by
  intro V _ A R _ hA h
  classical
  exact ⟨square_psd_of_psd hA h, fun i j => abs_entry_le_of_psd hA h i j⟩

end

end SpinGlass.W.GS027
