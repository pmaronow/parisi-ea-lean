module
public import Parisi.ExchangeScore.Statements.Orders

namespace Parisi.ExchangeScore.Proofs

open Set

private theorem weight_hasDerivWithinAt (f g : ℝ → ℝ) (a θ : ℝ)
    (hf : HasDerivWithinAt f (g θ) (Icc (0:ℝ) 1) θ) :
    HasDerivWithinAt (fun y => Real.exp (-(a * y)) * f y)
      (Real.exp (-(a * θ)) * (-a) * f θ + Real.exp (-(a * θ)) * g θ) (Icc (0:ℝ) 1) θ := by
  have h : HasDerivAt (fun y : ℝ => a * y) a θ := by
    simpa using (hasDerivAt_id θ).const_mul a
  have hl : HasDerivWithinAt (fun y => -(a * y)) (-a) (Icc (0:ℝ) 1) θ :=
    (h.fun_neg).hasDerivWithinAt
  exact hl.exp.mul hf

private theorem weight_deriv_nonpos (f g : ℝ → ℝ) (a : ℝ) (y : ℝ)
    (hgf : g y ≤ a * f y) :
    Real.exp (-(a * y)) * (-a) * f y + Real.exp (-(a * y)) * g y ≤ 0 := by
  have hpos : 0 < Real.exp (-(a * y)) := Real.exp_pos _
  have heq : Real.exp (-(a * y)) * (-a) * f y + Real.exp (-(a * y)) * g y
      = Real.exp (-(a * y)) * (g y - a * f y) := by ring
  rw [heq]
  exact mul_nonpos_of_nonneg_of_nonpos hpos.le (by linarith)

public theorem XsGronwall : Parisi.XsGronwallStatement := by
  intro f g a ha hc hfg θ hθ
  unfold Parisi.xsClosed at hc
  obtain ⟨-, hd⟩ := hc
  have hW : ∀ y ∈ Icc (0:ℝ) 1, HasDerivWithinAt (fun y => Real.exp (-(a * y)) * f y)
      (Real.exp (-(a * y)) * (-a) * f y + Real.exp (-(a * y)) * g y) (Icc (0:ℝ) 1) y :=
    fun y hy => weight_hasDerivWithinAt f g a y (hd y hy)
  have hcont : ContinuousOn (fun y => Real.exp (-(a * y)) * f y) (Icc (0:ℝ) 1) :=
    fun y hy => (hW y hy).continuousWithinAt
  have hnonpos : ∀ y ∈ interior (Icc (0:ℝ) 1),
      Real.exp (-(a * y)) * (-a) * f y + Real.exp (-(a * y)) * g y ≤ 0 := by
    intro y hy
    have hy' : y ∈ Icc (0:ℝ) 1 := interior_subset hy
    exact weight_deriv_nonpos f g a y ((le_abs_self _).trans (hfg y hy').2)
  have hanti : AntitoneOn (fun y => Real.exp (-(a * y)) * f y) (Icc (0:ℝ) 1) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 1) hcont
      (f' := fun y => Real.exp (-(a * y)) * (-a) * f y + Real.exp (-(a * y)) * g y)
      (fun y hy => (hW y (interior_subset hy)).mono interior_subset) hnonpos
  have h0 : (0:ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : Real.exp (-(a * θ)) * f θ ≤ Real.exp (-(a * 0)) * f 0 :=
    hanti h0 hθ hθ.1
  rw [mul_zero, neg_zero, Real.exp_zero, one_mul] at h1
  have hf0 : 0 ≤ f 0 := (hfg 0 h0).1
  have hmul : Real.exp (a * θ) * Real.exp (-(a * θ)) = 1 := by
    rw [← Real.exp_add]; simp
  have hfθ : f θ = Real.exp (a * θ) * (Real.exp (-(a * θ)) * f θ) := by
    rw [← mul_assoc, hmul, one_mul]
  have hE : Real.exp (a * θ) ≤ Real.exp a :=
    Real.exp_le_exp.2 (mul_le_of_le_one_right ha hθ.2)
  calc f θ = Real.exp (a * θ) * (Real.exp (-(a * θ)) * f θ) := hfθ
    _ ≤ Real.exp (a * θ) * f 0 :=
        mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
    _ ≤ Real.exp a * f 0 := mul_le_mul_of_nonneg_right hE hf0

end Parisi.ExchangeScore.Proofs
