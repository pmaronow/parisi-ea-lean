-- Modified for this formalization. See THIRD_PARTY_NOTICES.md.
module

/- SPDX-License-Identifier: Apache-2.0 -/

public import Parisi.Vendor.Scalar.SpinGlassOrder.BP.ADAPT.Statements
public import Parisi.Vendor.Scalar.SpinGlassOrder.ScalarGridLipschitz
public import Parisi.Vendor.Scalar.SpinGlassOrder.ScalarGaussianSemigroup

@[expose] public section

namespace SpinGlass.W.ADAPT005

open MeasureTheory

noncomputable section

theorem le_of_mem_of_getLast? (L : List ℝ) (b x : ℝ) (hp : L.Pairwise (· < ·))
    (hL : L.getLast? = some b) (hx : x ∈ L) : x ≤ b := by
  induction L with
  | nil => simp at hL
  | cons a L ih =>
    cases L with
    | nil =>
      simp only [List.getLast?_singleton, Option.some.injEq] at hL
      simp only [List.mem_singleton] at hx
      rw [hx, hL]
    | cons c L =>
      rw [List.getLast?_cons_cons] at hL
      rcases List.mem_cons.1 hx with rfl | hx'
      · have hb : b ∈ c :: L := List.mem_of_getLast? hL
        exact ((List.pairwise_cons.1 hp).1 b hb).le
      · exact ih (List.pairwise_cons.1 hp).2 hL hx'

theorem grid_eq_of_suffix (t : ℝ) (ht : 0 ≤ t) (η : SpinGlass.OrderParameter)
    (levels : List ℝ) (V : ℝ → ℝ → ℝ)
    (hV1 : ∀ x : ℝ, V 1 x = Real.log (2 * Real.cosh x))
    (hcell : ∀ (earlier : List ℝ) (q r : ℝ) (tail : List ℝ),
      earlier ++ q :: r :: tail = levels →
      0 ≤ q → q < r → r ≤ 1 →
      V q = SpinGlass.scalarGaussianTilt (SpinGlass.cumulative η q)
        (t * (r - q)).toNNReal (V r)) :
    ∀ (tail earlier : List ℝ) (q : ℝ), earlier ++ q :: tail = levels → 0 ≤ q →
      (q :: tail).Pairwise (· < ·) → (q :: tail).getLast? = some 1 →
      V q = SpinGlass.gridValue t η (q :: tail) := by
  intro tail
  induction tail with
  | nil =>
    intro earlier q _ _ _ hlast
    simp only [List.getLast?_singleton, Option.some.injEq] at hlast
    subst hlast
    funext x
    rw [hV1 x]
    rfl
  | cons r tail ih =>
    intro earlier q hlevels hq hpair hlast
    have hqr : q < r := (List.pairwise_cons.1 hpair).1 r (List.mem_cons_self)
    have hpair' : (r :: tail).Pairwise (· < ·) := (List.pairwise_cons.1 hpair).2
    have hlast' : (r :: tail).getLast? = some 1 := by
      rw [List.getLast?_cons_cons] at hlast
      exact hlast
    have hr1 : r ≤ 1 :=
      le_of_mem_of_getLast? (r :: tail) 1 r hpair' hlast' List.mem_cons_self
    have hr0 : 0 ≤ r := le_trans hq hqr.le
    have hVr : V r = SpinGlass.gridValue t η (r :: tail) :=
      ih (earlier ++ [q]) r (by simpa using hlevels) hr0 hpair' hlast'
    have hcellq := hcell earlier q r tail hlevels hq hqr hr1
    have hnn : 0 ≤ t * (r - q) := mul_nonneg ht (by linarith)
    have hmeas : Measurable (SpinGlass.gridValue t η (r :: tail)) :=
      (lipschitzWith_one_gridValue t η (r :: tail)).continuous.measurable
    rw [hcellq, hVr]
    funext x
    rw [SpinGlass.scalarGaussianTilt_eq_standardNormal _ _ hmeas x,
      Real.coe_toNNReal _ hnn]
    simp only [SpinGlass.gridValue]

theorem main : SpinGlass.BP.ADAPT.GridRecursionFromCells := by
  intro t ht η levels V hGrid hV1 hcell
  obtain ⟨hhead, hlast, hpair, -⟩ := hGrid
  cases levels with
  | nil => simp at hhead
  | cons q tail =>
    have hq : q = 0 := by simpa using hhead
    subst hq
    exact grid_eq_of_suffix t ht η (0 :: tail) V hV1 hcell tail [] 0 rfl le_rfl hpair hlast

end

end SpinGlass.W.ADAPT005

end
