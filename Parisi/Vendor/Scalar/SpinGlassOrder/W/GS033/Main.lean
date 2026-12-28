-- Modified for this formalization. See THIRD_PARTY_NOTICES.md.
module

/- SPDX-License-Identifier: Apache-2.0 -/

public import Parisi.Vendor.Scalar.SpinGlassOrder.BP.GS.Statements
public import Mathlib.Analysis.Convex.Integral

@[expose] public section

namespace SpinGlass.W.GS033

open MeasureTheory Set
open scoped BigOperators

set_option autoImplicit false

theorem sq_integral_le_integral_sq {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {f : Ω → ℝ} (hf : Integrable f μ)
    (hf2 : Integrable (fun z ↦ f z ^ 2) μ) :
    (∫ z, f z ∂μ) ^ 2 ≤ ∫ z, f z ^ 2 ∂μ := by
  have hconv : ConvexOn ℝ univ (fun x : ℝ ↦ x ^ 2) := Even.convexOn_pow (by decide)
  have h := ConvexOn.map_integral_le (μ := μ) (f := f) (g := fun x : ℝ ↦ x ^ 2)
    (s := univ) hconv (by fun_prop) isClosed_univ (ae_of_all _ fun _ ↦ mem_univ _) hf hf2
  simpa using h

theorem main : SpinGlass.BP.GS.HessianSquareJensen := by
  intro Ω V _ _ μ _ D hherm hint A

  have hA : ∀ i j, A i j = ∫ z, D z i j ∂μ := fun _ _ ↦ rfl

  have hsymm : ∀ i j, A i j = A j i := by
    intro i j
    rw [hA, hA]
    congr 1
    funext z
    have h := (hherm z).apply i j

    simp only [star_trivial] at h
    exact h.symm

  have htrA : Matrix.trace (A * A) = ∑ i, ∑ j, A i j ^ 2 := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hsymm j i, sq]
  have htrD : ∀ z, Matrix.trace (D z * D z) = ∑ i, ∑ j, D z i j ^ 2 := by
    intro z
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    have h := (hherm z).apply i j
    simp only [star_trivial] at h
    rw [h, sq]

  have hsqInt : ∀ i, Integrable (fun z ↦ ∑ j, D z i j ^ 2) μ := by
    intro i
    exact integrable_finsetSum _ fun j _ ↦ (hint i j).2

  have hRHS : ∫ z, Matrix.trace (D z * D z) ∂μ = ∑ i, ∑ j, ∫ z, D z i j ^ 2 ∂μ := by
    simp_rw [htrD]
    rw [integral_finsetSum _ fun i _ ↦ hsqInt i]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_finsetSum _ fun j _ ↦ (hint i j).2]
  rw [htrA, hRHS]

  refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
  rw [hA]
  exact sq_integral_le_integral_sq μ (hint i j).1 (hint i j).2

end SpinGlass.W.GS033
