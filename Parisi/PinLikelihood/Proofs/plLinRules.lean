module
public import Parisi.PinLikelihood.Statements.Images

namespace Parisi.PinLikelihood.Proofs

private lemma lin_unit_left {I : Type} [Fintype I] (i : I) (x : I → ℝ) :
    Parisi.Local.lin (Parisi.plUnit i) x = x i := by
  unfold Parisi.Local.lin
  rw [Finset.sum_eq_single i]
  · simp [Parisi.plUnit]
  · intro j _ hj
    simp [Parisi.plUnit, hj]
  · intro h
    exact absurd (Finset.mem_univ i) h

private lemma lin_unit_right {I : Type} [Fintype I] (i : I) (x : I → ℝ) :
    Parisi.Local.lin x (Parisi.plUnit i) = x i := by
  unfold Parisi.Local.lin
  rw [Finset.sum_eq_single i]
  · simp [Parisi.plUnit]
  · intro j _ hj
    simp [Parisi.plUnit, hj]
  · intro h
    exact absurd (Finset.mem_univ i) h

private lemma lin_add_left {I : Type} [Fintype I] (x y z : I → ℝ) :
    Parisi.Local.lin (x + y) z = Parisi.Local.lin x z + Parisi.Local.lin y z := by
  unfold Parisi.Local.lin
  simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]

private lemma lin_add_right {I : Type} [Fintype I] (z x y : I → ℝ) :
    Parisi.Local.lin z (x + y) = Parisi.Local.lin z x + Parisi.Local.lin z y := by
  unfold Parisi.Local.lin
  simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]

private lemma lin_smul_left {I : Type} [Fintype I] (a : ℝ) (x z : I → ℝ) :
    Parisi.Local.lin (a • x) z = a * Parisi.Local.lin x z := by
  unfold Parisi.Local.lin
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

private lemma lin_smul_right {I : Type} [Fintype I] (a : ℝ) (z x : I → ℝ) :
    Parisi.Local.lin z (a • x) = a * Parisi.Local.lin z x := by
  unfold Parisi.Local.lin
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

public theorem plLinRules : Parisi.plLinRulesStatement := by
  unfold Parisi.plLinRulesStatement
  intro I _ i x y z a
  exact ⟨lin_unit_left i x, lin_unit_right i x,
    lin_add_left x y z, lin_add_right z x y,
    lin_smul_left a x z, lin_smul_right a z x⟩

end Parisi.PinLikelihood.Proofs
