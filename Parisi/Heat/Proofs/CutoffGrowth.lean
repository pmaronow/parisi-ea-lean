module
public import Parisi.Heat.Statements.Scalar
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.ContDiff.Deriv

namespace Parisi.Heat.Proofs

open Parisi.Heat

private lemma abs_sub_le_abs_add_abs' (a b : ℝ) : |a - b| ≤ |a| + |b| := by
  rw [sub_eq_add_neg, ← abs_neg b]
  exact abs_add_le a (-b)

private lemma sub_bound_of_bounds (u v E F : ℝ) (hu : |u| ≤ E) (hv : |v| ≤ F) :
    |u - v| ≤ E + F :=
  (abs_sub_le_abs_add_abs' u v).trans (add_le_add hu hv)

private lemma one_le_one_add_abs (x : ℝ) : (1 : ℝ) ≤ 1 + |x| := by
  linarith [abs_nonneg x]

private lemma exp_add_const_le (C K y : ℝ) (hC : 0 ≤ C) (hK : 0 ≤ K) (hy : 1 ≤ y) :
    Real.exp (C * y) + K ≤ Real.exp ((C + K) * y) := by
  have ha : 1 ≤ Real.exp (C * y) := Real.one_le_exp (by nlinarith)
  have hc : K + 1 ≤ Real.exp (K * y) := by
    have h1 : K ≤ K * y := by nlinarith [mul_nonneg hK (sub_nonneg.2 hy)]
    have h2 : K + 1 ≤ Real.exp K := Real.add_one_le_exp K
    have h3 : Real.exp K ≤ Real.exp (K * y) := Real.exp_le_exp.mpr h1
    linarith
  have hsplit : Real.exp ((C + K) * y) = Real.exp (C * y) * Real.exp (K * y) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [hsplit]
  nlinarith [mul_le_mul_of_nonneg_left hc (by linarith : (0 : ℝ) ≤ Real.exp (C * y)),
    mul_nonneg (sub_nonneg.2 ha) hK]

private lemma deriv_sub_fun (g b : ℝ → ℝ) (hg : ContDiff ℝ 2 g) (hb : ContDiff ℝ 2 b) :
    deriv (g - b) = deriv g - deriv b := by
  funext x
  have hgx : DifferentiableAt ℝ g x := (hg.differentiable (by norm_num)) x
  have hbx : DifferentiableAt ℝ b x := (hb.differentiable (by norm_num)) x
  exact deriv_sub hgx hbx

private lemma deriv_deriv_sub_fun (g b : ℝ → ℝ) (hg : ContDiff ℝ 2 g) (hb : ContDiff ℝ 2 b) :
    deriv (deriv (g - b)) = deriv (deriv g) - deriv (deriv b) := by
  rw [deriv_sub_fun g b hg hb]
  funext x
  exact deriv_sub (hg.differentiable_deriv_two x) (hb.differentiable_deriv_two x)

public theorem CutoffGrowth : Parisi.Heat.CutoffGrowthStatement := by
  unfold CutoffGrowthStatement
  intro g b hg hb2 hbK
  obtain ⟨K, hK, hbb⟩ := hbK
  unfold scalarTest at hg ⊢
  obtain ⟨hg2, C, hC, hgb⟩ := hg
  have hC0 : 0 ≤ C := hC.le
  have hK0 : 0 ≤ K := hK.le
  have hbound : ∀ x : ℝ, K ≤ Real.exp ((C + K) * (1 + |x|)) := fun x => by
    have h1 := exp_add_const_le C K (1 + |x|) hC0 hK0 (one_le_one_add_abs x)
    have h2 := Real.exp_pos (C * (1 + |x|))
    linarith
  refine ⟨⟨hb2, C + K, by linarith, fun x =>
    ⟨(hbb x).1.trans (hbound x), (hbb x).2.1.trans (hbound x),
      (hbb x).2.2.trans (hbound x)⟩⟩,
    ⟨hg2.sub hb2, C + K, by linarith, fun x => ?_⟩⟩
  have hdiff := exp_add_const_le C K (1 + |x|) hC0 hK0 (one_le_one_add_abs x)
  have hd1 : deriv (g - b) x = deriv g x - deriv b x :=
    congrFun (deriv_sub_fun g b hg2 hb2) x
  have hd2 : deriv (deriv (g - b)) x = deriv (deriv g) x - deriv (deriv b) x :=
    congrFun (deriv_deriv_sub_fun g b hg2 hb2) x
  refine ⟨?_, ?_, ?_⟩
  · rw [show (g - b) x = g x - b x from rfl]
    exact (sub_bound_of_bounds _ _ _ _ (hgb x).1 (hbb x).1).trans hdiff
  · rw [hd1]
    exact (sub_bound_of_bounds _ _ _ _ (hgb x).2.1 (hbb x).2.1).trans hdiff
  · rw [hd2]
    exact (sub_bound_of_bounds _ _ _ _ (hgb x).2.2 (hbb x).2.2).trans hdiff

end Parisi.Heat.Proofs
