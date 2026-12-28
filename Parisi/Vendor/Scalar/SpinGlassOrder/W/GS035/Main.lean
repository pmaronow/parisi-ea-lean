-- Modified for this formalization. See THIRD_PARTY_NOTICES.md.
module

/- SPDX-License-Identifier: Apache-2.0 -/

public import Parisi.Vendor.Scalar.SpinGlassOrder.BP.GS.Statements

@[expose] public section

namespace SpinGlass.W.GS035

open MeasureTheory ProbabilityTheory Set
open SpinGlass.BP.GRID0 SpinGlass.BP.GS
open scoped Classical

noncomputable section

theorem abs_trace_mul_self_le {V : Type} [Fintype V] (D : Matrix V V ℝ) (R : ℝ) (hR : 0 ≤ R)
    (hD : ∀ i j, |D i j| ≤ R) :
    |Matrix.trace (D * D)| ≤ (Fintype.card V : ℝ) ^ 2 * R ^ 2 := by
  have hterm : ∀ i j, |D i j * D j i| ≤ R ^ 2 := by
    intro i j
    rw [abs_mul, sq]
    exact mul_le_mul (hD i j) (hD j i) (abs_nonneg _) hR
  calc |Matrix.trace (D * D)|
      = |∑ i, ∑ j, D i j * D j i| := by simp [Matrix.trace, Matrix.mul_apply]
    _ ≤ ∑ i, |∑ j, D i j * D j i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : V, ∑ _j : V, R ^ 2 := by
        apply Finset.sum_le_sum
        intro i _
        exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ hterm i j)
    _ = (Fintype.card V : ℝ) ^ 2 * R ^ 2 := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        ring

theorem trace_mul_self_nonneg {V : Type} [Fintype V] (D : Matrix V V ℝ) (hD : D.PosSemidef) :
    0 ≤ Matrix.trace (D * D) := by
  have hsym : ∀ i j, D j i = D i j := fun i j ↦ by
    have h := congrFun (congrFun hD.isHermitian.eq i) j
    simpa [Matrix.conjTranspose_apply] using h
  calc (0 : ℝ) ≤ ∑ i, ∑ j, D i j * D i j :=
        Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ mul_self_nonneg _
    _ = ∑ i, ∑ j, D i j * D j i :=
        Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by rw [hsym i j]
    _ = Matrix.trace (D * D) := by simp [Matrix.trace, Matrix.mul_apply]

theorem main : SpinGlass.BP.GS.CellCurvatureLower := by
  intro hK hC hH hHTB hBTT hIHF hHLE hHT V _ p hp q u hcell hpt
  have hq0 : 0 ≤ q := hcell.1
  have hqu : q < u := hcell.2.1
  have hu1 : u ≤ 1 := hcell.2.2.1
  have hq1 : q ∈ Icc (0 : ℝ) 1 := ⟨hq0, hqu.le.trans hu1⟩
  have hc : 0 ≤ p.variances.2.1 := hp.2.1.2.1
  have hN : (0 : ℝ) ≤ (Fintype.card V : ℝ) := Nat.cast_nonneg _
  have hK0 : 0 ≤ p.variances.2.1 / (Fintype.card V : ℝ) := div_nonneg hc hN
  have hcont : ∀ r ∈ Icc (0 : ℝ) 1,
      Continuous (fun z : (Bond V → ℝ) × (V → ℝ) ↦ p.hessian z.1 r z.2) :=
    fun r hr ↦ (hHTB hK hC hH V p hp r hr).1
  have hpos : ∀ r ∈ Icc (0 : ℝ) 1, ∀ (b : Bond V → ℝ) (x : V → ℝ),
      (p.hessian b r x).PosSemidef :=
    fun r hr b x ↦ ((hHTB hK hC hH V p hp r hr).2 b x).1
  have hentry : ∀ r ∈ Icc (0 : ℝ) 1, ∀ (b : Bond V → ℝ) (x : V → ℝ) (i j : V),
      |p.hessian b r x i j| ≤ (Fintype.card V : ℝ) :=
    fun r hr b x i j ↦ ((hHTB hK hC hH V p hp r hr).2 b x).2.2 i j
  have htm : ∀ r ∈ Icc (0 : ℝ) 1, Measurable
      (fun z : (Bond V → ℝ) × (V → ℝ) ↦ Matrix.trace (p.hessian z.1 r z.2 * p.hessian z.1 r z.2)) :=
    fun r hr ↦ ((hcont r hr).matrix_mul (hcont r hr)).matrix_trace.measurable
  have hbd : ∀ r ∈ Icc (0 : ℝ) 1, ∀ z : (Bond V → ℝ) × (V → ℝ),
      |Matrix.trace (p.hessian z.1 r z.2 * p.hessian z.1 r z.2)| ≤
        (Fintype.card V : ℝ) ^ 2 * (Fintype.card V : ℝ) ^ 2 :=
    fun r hr z ↦ abs_trace_mul_self_le _ _ hN (fun i j ↦ hentry r hr z.1 z.2 i j)
  have hLE : ∀ s ∈ Icc (0 : ℝ) 1, ∀ f : (Bond V → ℝ) × (V → ℝ) → ℝ, Measurable f →
      (∃ C : ℝ, ∀ z, |f z| ≤ C) →
      Integrable f (historyLaw p s) ∧
        p.expectAt s (fun b x ↦ f (b, x)) = ∫ z, f z ∂historyLaw p s :=
    fun s hs f hf hb ↦ (hHLE hK hIHF V p hp s hs).2 f hf hb

  have hSq : p.expectAt q (fun b x ↦ Matrix.trace (p.hessian b q x * p.hessian b q x)) =
      ∫ z, Matrix.trace (p.hessian z.1 q z.2 * p.hessian z.1 q z.2) ∂historyLaw p q :=
    (hLE q hq1 _ (htm q hq1) ⟨_, hbd q hq1⟩).2
  have hSqnn : 0 ≤ p.expectAt q (fun b x ↦ Matrix.trace (p.hessian b q x * p.hessian b q x)) := by
    rw [hSq]
    exact integral_nonneg fun z ↦ trace_mul_self_nonneg _ (hpos q hq1 z.1 z.2)
  refine ⟨mul_nonneg hK0 hSqnn, ?_⟩
  intro r hr
  have hrq : q ≤ r := hr.1
  have hr1 : r ≤ 1 := hr.2.trans hu1
  have hr01 : r ∈ Icc (0 : ℝ) 1 := ⟨hq0.trans hrq, hr1⟩
  have hr' : r ∈ Icc q 1 := ⟨hrq, hr1⟩
  set a : ℝ := Real.exp (-(2 * (p.variances.2.1 * Fintype.card V) * (r - q))) with ha_def
  have ha0 : 0 ≤ a := (Real.exp_pos _).le

  have hfA : Measurable (fun z : (Bond V → ℝ) × (V → ℝ) ↦
      a * Matrix.trace (p.hessian z.1 q z.2 * p.hessian z.1 q z.2)) :=
    (htm q hq1).const_mul a
  have hbA : ∃ C : ℝ, ∀ z : (Bond V → ℝ) × (V → ℝ),
      |a * Matrix.trace (p.hessian z.1 q z.2 * p.hessian z.1 q z.2)| ≤ C :=
    ⟨a * ((Fintype.card V : ℝ) ^ 2 * (Fintype.card V : ℝ) ^ 2), fun z ↦ by
      rw [abs_mul, abs_of_nonneg ha0]
      exact mul_le_mul_of_nonneg_left (hbd q hq1 z) ha0⟩

  have hBT := hBTT hK V p hp q hq1 r hr'
    (fun z ↦ Matrix.trace (p.hessian z.1 r z.2 * p.hessian z.1 r z.2)) (htm r hr01) _ (hbd r hr01)
  have hBm : Measurable (fun z : (Bond V → ℝ) × (V → ℝ) ↦
      p.transition z.1 q r z.2 (fun y ↦ Matrix.trace (p.hessian z.1 r y * p.hessian z.1 r y))) :=
    hBT.1
  have hBb : ∃ C : ℝ, ∀ z : (Bond V → ℝ) × (V → ℝ),
      |p.transition z.1 q r z.2 (fun y ↦ Matrix.trace (p.hessian z.1 r y * p.hessian z.1 r y))| ≤ C :=
    ⟨_, hBT.2⟩
  have hTower : p.expectAt q (fun b x ↦ p.transition b q r x
      (fun y ↦ Matrix.trace (p.hessian b r y * p.hessian b r y))) =
      p.expectAt r (fun b x ↦ Matrix.trace (p.hessian b r x * p.hessian b r x)) :=
    hHT hK hIHF V p hp q hq1 r hr'
      (fun z ↦ Matrix.trace (p.hessian z.1 r z.2 * p.hessian z.1 r z.2)) (htm r hr01) ⟨_, hbd r hr01⟩
  have hBe : p.expectAt q (fun b x ↦ p.transition b q r x
      (fun y ↦ Matrix.trace (p.hessian b r y * p.hessian b r y))) =
      ∫ z, p.transition z.1 q r z.2 (fun y ↦ Matrix.trace (p.hessian z.1 r y * p.hessian z.1 r y))
        ∂historyLaw p q :=
    (hLE q hq1 _ hBm hBb).2
  have hAint := hLE q hq1 (fun z ↦ a * Matrix.trace (p.hessian z.1 q z.2 * p.hessian z.1 q z.2))
    hfA hbA
  have hmono : ∫ z, a * Matrix.trace (p.hessian z.1 q z.2 * p.hessian z.1 q z.2)
      ∂historyLaw p q ≤
      ∫ z, p.transition z.1 q r z.2 (fun y ↦ Matrix.trace (p.hessian z.1 r y * p.hessian z.1 r y))
        ∂historyLaw p q :=
    integral_mono hAint.1 (hLE q hq1 _ hBm hBb).1 (fun z ↦ hpt r hr z.1 z.2)
  have hA_eq : ∫ z, a * Matrix.trace (p.hessian z.1 q z.2 * p.hessian z.1 q z.2)
      ∂historyLaw p q =
      a * p.expectAt q (fun b x ↦ Matrix.trace (p.hessian b q x * p.hessian b q x)) := by
    rw [hSq, integral_const_mul]
  have hB_eq : ∫ z, p.transition z.1 q r z.2 (fun y ↦ Matrix.trace (p.hessian z.1 r y * p.hessian z.1 r y))
        ∂historyLaw p q =
      p.expectAt r (fun b x ↦ Matrix.trace (p.hessian b r x * p.hessian b r x)) :=
    hBe.symm.trans hTower
  have hchain : a * p.expectAt q (fun b x ↦ Matrix.trace (p.hessian b q x * p.hessian b q x)) ≤
      p.expectAt r (fun b x ↦ Matrix.trace (p.hessian b r x * p.hessian b r x)) :=
    calc a * p.expectAt q (fun b x ↦ Matrix.trace (p.hessian b q x * p.hessian b q x))
        = ∫ z, a * Matrix.trace (p.hessian z.1 q z.2 * p.hessian z.1 q z.2)
            ∂historyLaw p q := hA_eq.symm
      _ ≤ ∫ z, p.transition z.1 q r z.2 (fun y ↦ Matrix.trace (p.hessian z.1 r y * p.hessian z.1 r y))
            ∂historyLaw p q := hmono
      _ = _ := hB_eq
  unfold Trial.overlapSlope
  calc _ = (p.variances.2.1 / (Fintype.card V : ℝ)) *
        (a * p.expectAt q (fun b x ↦ Matrix.trace (p.hessian b q x * p.hessian b q x))) := by ring
    _ ≤ (p.variances.2.1 / (Fintype.card V : ℝ)) *
        p.expectAt r (fun b x ↦ Matrix.trace (p.hessian b r x * p.hessian b r x)) :=
      mul_le_mul_of_nonneg_left hchain hK0

end

end SpinGlass.W.GS035
