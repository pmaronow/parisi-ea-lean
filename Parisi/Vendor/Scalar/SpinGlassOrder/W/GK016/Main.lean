-- Modified for this formalization. See THIRD_PARTY_NOTICES.md.
module

/- SPDX-License-Identifier: Apache-2.0 -/

public import Parisi.Vendor.Scalar.SpinGlassOrder.BP.GK.Statements

@[expose] public section

set_option autoImplicit false

namespace SpinGlass.W.GK016

open SpinGlass
open scoped BigOperators Classical NNReal

noncomputable section

variable {V : Type} [Fintype V]

omit [Fintype V] in

theorem abs_spin_eq_one (σ : Config V) (x : V) : |spin σ x| = 1 := by
  unfold spin
  split_ifs <;> simp

theorem abs_log_finitePartition_sub_le (ω ω' : Disorder V) (D : ℝ)
    (h : ∀ σ : Config V, |finiteExponent ω σ - finiteExponent ω' σ| ≤ D) :
    |Real.log (finitePartition ω) - Real.log (finitePartition ω')| ≤ D := by
  have key : ∀ ω₁ ω₂ : Disorder V, (∀ σ : Config V, finiteExponent ω₁ σ ≤ finiteExponent ω₂ σ + D) →
      Real.log (finitePartition ω₁) ≤ Real.log (finitePartition ω₂) + D := by
    intro ω₁ ω₂ hle
    have hZ : finitePartition ω₁ ≤ Real.exp D * finitePartition ω₂ := by
      unfold finitePartition
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun σ _ => ?_
      calc Real.exp (finiteExponent ω₁ σ)
          ≤ Real.exp (finiteExponent ω₂ σ + D) := Real.exp_le_exp.mpr (hle σ)
        _ = Real.exp D * Real.exp (finiteExponent ω₂ σ) := by rw [add_comm, Real.exp_add]
    have hlog := Real.log_le_log (finitePartition_pos ω₁) hZ
    rw [Real.log_mul (Real.exp_pos D).ne' (finitePartition_pos ω₂).ne', Real.log_exp] at hlog
    linarith
  have h1 : Real.log (finitePartition ω) ≤ Real.log (finitePartition ω') + D :=
    key ω ω' fun σ => by have := (abs_le.mp (h σ)).2; linarith
  have h2 : Real.log (finitePartition ω') ≤ Real.log (finitePartition ω) + D :=
    key ω' ω fun σ => by
      have := (abs_le.mp (h σ)).1
      have := (abs_le.mp (h σ)).2
      linarith
  rw [abs_sub_le_iff]
  constructor <;> linarith

theorem abs_finiteExponent_sub_le (ω ω' : Disorder V) (σ : Config V) :
    |finiteExponent ω σ - finiteExponent ω' σ| ≤
      (∑ e : Bond V, |ω (Sum.inl e) - ω' (Sum.inl e)|) +
        ∑ x : V, |ω (Sum.inr x) - ω' (Sum.inr x)| := by
  have hdiff : finiteExponent ω σ - finiteExponent ω' σ =
      (∑ e : Bond V, (ω (Sum.inl e) - ω' (Sum.inl e)) * (spin σ e.val.out.1 * spin σ e.val.out.2)) +
        ∑ x : V, (ω (Sum.inr x) - ω' (Sum.inr x)) * spin σ x := by
    simp only [finiteExponent, fieldValue, sub_mul, Finset.sum_sub_distrib, mul_assoc]
    ring
  rw [hdiff]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [abs_mul, abs_mul, abs_spin_eq_one, abs_spin_eq_one, mul_one, mul_one]
  · refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [abs_mul, abs_spin_eq_one, mul_one]

theorem dist_terminal_le (p q : (Bond V → ℝ) × (V → ℝ)) :
    dist (Real.log (finitePartition (Sum.elim p.1 p.2)))
        (Real.log (finitePartition (Sum.elim q.1 q.2))) ≤
      ((Fintype.card (Bond V) + Fintype.card V : ℝ≥0) : ℝ) * dist p q := by
  set r := dist p q with hr
  have hb : ∀ e : Bond V, |p.1 e - q.1 e| ≤ r := fun e => by
    rw [← Real.dist_eq]
    refine (dist_le_pi_dist p.1 q.1 e).trans ?_
    rw [hr, Prod.dist_eq]
    exact le_max_left _ _
  have hx : ∀ i : V, |p.2 i - q.2 i| ≤ r := fun i => by
    rw [← Real.dist_eq]
    refine (dist_le_pi_dist p.2 q.2 i).trans ?_
    rw [hr, Prod.dist_eq]
    exact le_max_right _ _
  have hr0 : 0 ≤ r := dist_nonneg
  have hsum : ∀ σ : Config V,
      |finiteExponent (Sum.elim p.1 p.2) σ - finiteExponent (Sum.elim q.1 q.2) σ| ≤
        ((Fintype.card (Bond V) + Fintype.card V : ℕ) : ℝ) * r := by
    intro σ
    refine (abs_finiteExponent_sub_le _ _ σ).trans ?_
    have h1 : (∑ e : Bond V, |Sum.elim p.1 p.2 (Sum.inl e) - Sum.elim q.1 q.2 (Sum.inl e)|) ≤
        (Fintype.card (Bond V) : ℝ) * r := by
      simp only [Sum.elim_inl]
      refine (Finset.sum_le_sum fun e _ => hb e).trans (le_of_eq ?_)
      simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have h2 : (∑ x : V, |Sum.elim p.1 p.2 (Sum.inr x) - Sum.elim q.1 q.2 (Sum.inr x)|) ≤
        (Fintype.card V : ℝ) * r := by
      simp only [Sum.elim_inr]
      refine (Finset.sum_le_sum fun x _ => hx x).trans (le_of_eq ?_)
      simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    push_cast
    linarith
  rw [Real.dist_eq]
  refine (abs_log_finitePartition_sub_le _ _ _ hsum).trans (le_of_eq ?_)
  push_cast
  ring

theorem dist_terminal_update_le (b : Bond V → ℝ) (x : V → ℝ) (i : V) (s t : ℝ) :
    dist (Real.log (finitePartition (Sum.elim b (Function.update x i s))))
        (Real.log (finitePartition (Sum.elim b (Function.update x i t)))) ≤
      (1 : ℝ≥0) * dist s t := by
  rw [Real.dist_eq, NNReal.coe_one, one_mul, Real.dist_eq]
  refine abs_log_finitePartition_sub_le _ _ _ fun σ => ?_
  refine (abs_finiteExponent_sub_le _ _ σ).trans ?_
  have hterm : ∀ x' : V, |Function.update x i s x' - Function.update x i t x'| =
      if x' = i then |s - t| else 0 := by
    intro x'
    by_cases h : x' = i
    · subst h
      simp
    · simp [h]
  simp only [Sum.elim_inl, Sum.elim_inr, sub_self, abs_zero, Finset.sum_const_zero, zero_add,
    hterm, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  exact le_rfl

theorem main : SpinGlass.BP.GK.TerminalLipschitz := by
  unfold SpinGlass.BP.GK.TerminalLipschitz
  intro V _
  dsimp only
  refine ⟨LipschitzWith.of_dist_le_mul fun p q => dist_terminal_le p q,
    fun b x i => LipschitzWith.of_dist_le_mul fun s t => ?_⟩
  exact dist_terminal_update_le b x i s t

end

end SpinGlass.W.GK016
