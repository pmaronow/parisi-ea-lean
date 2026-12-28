-- Modified for this formalization. See THIRD_PARTY_NOTICES.md.
module

/- SPDX-License-Identifier: Apache-2.0 -/

public import Parisi.Vendor.Scalar.SpinGlassOrder.BP.GC.Statements
public import Mathlib.Algebra.Order.Star.Real

@[expose] public section

set_option autoImplicit false

namespace SpinGlass.W.GC023

open MeasureTheory Set
open scoped Matrix

theorem integral_weighted_posSemidef {V : Type} [Fintype V] (q r : ℝ) (hqr : q ≤ r)
    (w : ℝ → ℝ) (N : ℝ → Matrix V V ℝ)
    (hw : ∀ s ∈ Icc q r, 0 ≤ w s) (hN : ∀ s ∈ Icc q r, (N s).PosSemidef)
    (hint : ∀ i j, IntervalIntegrable (fun s ↦ w s * N s i j) volume q r) :
    (Matrix.of fun i j ↦ ∫ s in q..r, w s * N s i j).PosSemidef := by
  refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨?_, fun x ↦ ?_⟩
  · refine Matrix.IsHermitian.ext fun i j ↦ ?_
    simp only [Matrix.of_apply, star_trivial]
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    have hs' : s ∈ Icc q r := by
      rw [uIcc_of_le hqr] at hs
      exact hs
    have hsym : star (N s i j) = N s j i := (hN s hs').isHermitian.apply j i
    simp only [star_trivial] at hsym
    simp only [hsym]
  · have hquad : ∀ s, w s * (star x ⬝ᵥ (N s *ᵥ x)) =
        ∑ i, ∑ j, (x i * x j) * (w s * N s i j) := by
      intro s
      simp only [dotProduct, Matrix.mulVec, star_trivial, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    have hmat : star x ⬝ᵥ ((Matrix.of fun i j ↦ ∫ s in q..r, w s * N s i j) *ᵥ x) =
        ∑ i, ∑ j, ∫ s in q..r, (x i * x j) * (w s * N s i j) := by
      simp only [dotProduct, Matrix.mulVec, star_trivial, Matrix.of_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [intervalIntegral.integral_const_mul]
      ring
    have hint' : ∀ i j, IntervalIntegrable (fun s ↦ (x i * x j) * (w s * N s i j)) volume q r :=
      fun i j ↦ (hint i j).const_mul (x i * x j)
    have hrow : ∀ i, IntervalIntegrable (fun s ↦ ∑ j, (x i * x j) * (w s * N s i j)) volume q r :=
      fun i ↦ by
        have h := IntervalIntegrable.sum (Finset.univ : Finset V) (fun j _ ↦ hint' i j)
        convert h using 1
        funext s
        simp [Finset.sum_apply]
    have hsplit : ∫ s in q..r, ∑ i, ∑ j, (x i * x j) * (w s * N s i j) =
        ∑ i, ∑ j, ∫ s in q..r, (x i * x j) * (w s * N s i j) := by
      rw [intervalIntegral.integral_finsetSum]
      · refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [intervalIntegral.integral_finsetSum]
        intro j _
        exact hint' i j
      · intro i _
        exact hrow i
    have hnn : 0 ≤ ∫ s in q..r, w s * (star x ⬝ᵥ (N s *ᵥ x)) :=
      intervalIntegral.integral_nonneg hqr fun s hs ↦
        mul_nonneg (hw s hs) (Matrix.PosSemidef.dotProduct_mulVec_nonneg (hN s hs) x)
    rw [hmat, ← hsplit]
    have hfun : (fun s ↦ ∑ i, ∑ j, (x i * x j) * (w s * N s i j)) =
        fun s ↦ w s * (star x ⬝ᵥ (N s *ᵥ x)) := by
      funext s
      exact (hquad s).symm
    rw [hfun]
    exact hnn

theorem main : SpinGlass.BP.GC.HessianCovarianceOrder := by
  intro hCum V _ p hValid hF q hq b x a A c C D hT hA hint
  obtain ⟨hmono, hrange, -⟩ := hCum V p hValid
  have hcov : (p.covariance b q x).PosSemidef := hF.posSemidef q hq b x
  have hc : 0 ≤ c := hValid.2.1.2.1
  have hq1 : q ≤ 1 := hq.2
  have hA' : ∀ i j, IntervalIntegrable (A i j) volume q 1 := fun i j ↦ by
    obtain ⟨h1, -, -, -⟩ := hint i j
    exact h1
  have hAa : ∀ i j, IntervalIntegrable (fun s ↦ a s * A i j s) volume q 1 := fun i j ↦ by
    obtain ⟨-, h2, -, -⟩ := hint i j
    exact h2
  have hCeq : ∀ i j, C i j = p.transition b q 1 x (fun y ↦ p.covariance b 1 y i j) +
      c * (∫ s in q..1, A i j s) := fun i j ↦ by
    obtain ⟨-, -, h3, -⟩ := hint i j
    exact h3
  have hDeq : ∀ i j, D i j = p.transition b q 1 x (fun y ↦ p.covariance b 1 y i j) +
      c * (∫ s in q..1, a s * A i j s) := fun i j ↦ by
    obtain ⟨-, -, -, h4⟩ := hint i j
    exact h4

  have hPSD_w1 : (Matrix.of fun i j ↦ ∫ s in q..1, (1 - a s) * A i j s).PosSemidef := by
    refine integral_weighted_posSemidef q 1 hq1 (fun s ↦ 1 - a s) (fun s ↦ Matrix.of fun i j ↦ A i j s)
      ?_ ?_ ?_
    · intro s hs
      have := (hrange s).2
      show 0 ≤ 1 - a s
      linarith
    · intro s hs
      exact hA s hs
    · intro i j
      show IntervalIntegrable (fun s ↦ (1 - a s) * A i j s) volume q 1
      have hfun : (fun s ↦ (1 - a s) * A i j s) = fun s ↦ A i j s - a s * A i j s := by
        funext s
        ring
      rw [hfun]
      exact (hA' i j).sub (hAa i j)

  have hPSD_w2 : (Matrix.of fun i j ↦ ∫ s in q..1, (a s - a q) * A i j s).PosSemidef := by
    refine integral_weighted_posSemidef q 1 hq1 (fun s ↦ a s - a q)
      (fun s ↦ Matrix.of fun i j ↦ A i j s) ?_ ?_ ?_
    · intro s hs
      show 0 ≤ a s - a q
      exact sub_nonneg.mpr (hmono hs.1)
    · intro s hs
      exact hA s hs
    · intro i j
      show IntervalIntegrable (fun s ↦ (a s - a q) * A i j s) volume q 1
      have hfun : (fun s ↦ (a s - a q) * A i j s) = fun s ↦ a s * A i j s - a q * A i j s := by
        funext s
        ring
      rw [hfun]
      exact (hAa i j).sub ((hA' i j).const_mul (a q))
  have hint2 : ∀ i j, ∫ s in q..1, (a s - a q) * A i j s =
      (∫ s in q..1, a s * A i j s) - a q * ∫ s in q..1, A i j s := by
    intro i j
    have hfun : (fun s ↦ (a s - a q) * A i j s) = fun s ↦ a s * A i j s - a q * A i j s := by
      funext s
      ring
    rw [hfun, intervalIntegral.integral_sub (hAa i j) ((hA' i j).const_mul (a q)),
      intervalIntegral.integral_const_mul]
  have hint3 : ∀ i j, ∫ s in q..1, (1 - a s) * A i j s =
      (∫ s in q..1, A i j s) - ∫ s in q..1, a s * A i j s := by
    intro i j
    have hfun : (fun s ↦ (1 - a s) * A i j s) = fun s ↦ A i j s - a s * A i j s := by
      funext s
      ring
    rw [hfun, intervalIntegral.integral_sub (hA' i j) (hAa i j)]
  refine ⟨hcov.smul (show (0 : ℝ) ≤ a q from (hrange q).1), ?_, ?_⟩
  · have hEq : D - a q • C = (1 - a q) • (Matrix.of fun i j ↦
        p.transition b q 1 x (fun y ↦ p.covariance b 1 y i j)) +
        c • (Matrix.of fun i j ↦ ∫ s in q..1, (a s - a q) * A i j s) := by
      ext i j
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply,
        smul_eq_mul]
      rw [hDeq i j, hCeq i j, hint2 i j]
      ring
    rw [hEq]
    exact (hT.smul (show (0 : ℝ) ≤ 1 - a q by linarith [(hrange q).2])).add (hPSD_w2.smul hc)
  · have hEq : C - D = c • (Matrix.of fun i j ↦ ∫ s in q..1, (1 - a s) * A i j s) := by
      ext i j
      simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
      rw [hCeq i j, hDeq i j, hint3 i j]
      ring
    rw [hEq]
    exact hPSD_w1.smul hc

end SpinGlass.W.GC023
