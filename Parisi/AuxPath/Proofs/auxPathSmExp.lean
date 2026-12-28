module
public import Parisi.AuxPath.Statements.Smooth
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

open scoped ContDiff

namespace Parisi.AuxPath.Proofs

variable {E : Type}

private lemma unif_bound (f : ℕ → E → ℝ) (w : E → ℝ) (hw : ∀ x, 0 ≤ w x)
    (h : ∀ j, ∃ C : ℝ, 0 ≤ C ∧ ∀ x, f j x ≤ C * w x) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ j, j ≤ n → ∀ x, f j x ≤ C * w x := by
  induction n with
  | zero =>
    obtain ⟨C, hC0, hC⟩ := h 0
    refine ⟨C, hC0, fun j hj x => ?_⟩
    have hj0 : j = 0 := by omega
    subst hj0
    exact hC x
  | succ n ih =>
    obtain ⟨C, hC0, hC⟩ := ih
    obtain ⟨C', _, hC'⟩ := h (n + 1)
    refine ⟨max C C', le_max_of_le_left hC0, fun j hj x => ?_⟩
    rcases Nat.lt_or_ge j (n + 1) with hlt | hge
    · exact (hC j (by omega) x).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (hw x))
    · have hj' : j = n + 1 := by omega
      subst hj'
      exact (hC' x).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (hw x))

section Helpers

variable [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma contDiff_exp_mul {F : E → ℝ} (hF : ContDiff ℝ ∞ F) (m : ℝ) :
    ContDiff ℝ ∞ (fun x => Real.exp (m * F x)) :=
  Real.contDiff_exp.comp (contDiff_const.mul hF)

private lemma fderiv_exp_mul {F : E → ℝ} (hF : ContDiff ℝ ∞ F) (m : ℝ) :
    fderiv ℝ (fun x => Real.exp (m * F x)) =
      fun x => Real.exp (m * F x) • fderiv ℝ (fun y => m * F y) x := by
  funext x
  have hd : DifferentiableAt ℝ (fun y => m * F y) x :=
    ((contDiff_const.mul hF).differentiable (by simp)) x
  exact hd.hasFDerivAt.exp.fderiv

private lemma contDiff_fderiv_mul {F : E → ℝ} (hF : ContDiff ℝ ∞ F) (m : ℝ) :
    ContDiff ℝ ∞ (fderiv ℝ (fun y => m * F y)) :=
  (contDiff_infty_iff_fderiv.mp (contDiff_const.mul hF)).2

private lemma fderiv_mul_bound {F : E → ℝ} (hF : ContDiff ℝ ∞ F)
    (hB : ∀ n : ℕ, 1 ≤ n → ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖iteratedFDeriv ℝ n F x‖ ≤ C)
    (m : ℝ) (j : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x,
      ‖iteratedFDeriv ℝ j (fderiv ℝ (fun y => m * F y)) x‖ ≤ K * 1 := by
  obtain ⟨C, hC0, hC⟩ := hB (j + 1) (by omega)
  refine ⟨|m| * C, mul_nonneg (abs_nonneg m) hC0, fun x => ?_⟩
  have hg : (fun y => m * F y) = m • F := by
    funext y
    simp [smul_eq_mul]
  have hFa : ContDiffAt ℝ ((j + 1 : ℕ) : ℕ∞ω) F x :=
    (hF.contDiffAt (x := x)).of_le (by exact_mod_cast le_top)
  rw [mul_one, norm_iteratedFDeriv_fderiv, hg, iteratedFDeriv_const_smul_apply hFa,
    norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (hC x) (abs_nonneg m)

private lemma exp_iteratedFDeriv_bound {F : E → ℝ} (hF : ContDiff ℝ ∞ F)
    (hB : ∀ n : ℕ, 1 ≤ n → ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖iteratedFDeriv ℝ n F x‖ ≤ C)
    (m : ℝ) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ j, j ≤ n → ∀ x,
      ‖iteratedFDeriv ℝ j (fun y => Real.exp (m * F y)) x‖ ≤
        C * Real.exp (m * F x) := by
  have hW := contDiff_exp_mul hF m
  have hL := contDiff_fderiv_mul hF m
  have hfd := fderiv_exp_mul hF m
  have hWpos : ∀ x : E, 0 ≤ Real.exp (m * F x) := fun x => (Real.exp_pos _).le
  have hLbound := unif_bound (fun j x => ‖iteratedFDeriv ℝ j (fderiv ℝ (fun y => m * F y)) x‖)
    (fun _ => (1 : ℝ)) (fun _ => zero_le_one) (fun j => fderiv_mul_bound hF hB m j)
  induction n with
  | zero =>
    refine ⟨1, zero_le_one, fun j hj x => ?_⟩
    have hj0 : j = 0 := by omega
    subst hj0
    rw [norm_iteratedFDeriv_zero, one_mul, Real.norm_of_nonneg (hWpos x)]
  | succ n ih =>
    obtain ⟨C, hC0, hC⟩ := ih
    obtain ⟨K, hK0, hK⟩ := hLbound n

    have hK' : ∀ i, i ≤ n → ∀ x,
        ‖iteratedFDeriv ℝ i (fderiv ℝ (fun y => m * F y)) x‖ ≤ K := fun i hi x =>
      (hK i hi x).trans_eq (mul_one K)

    have hnew : ∀ x, ‖iteratedFDeriv ℝ (n + 1) (fun y => Real.exp (m * F y)) x‖ ≤
        (∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * C * K) * Real.exp (m * F x) := by
      intro x
      have hn : ((n : ℕ) : ℕ∞ω) ≤ ∞ := by exact_mod_cast le_top
      rw [← norm_iteratedFDeriv_fderiv, hfd]
      refine (norm_iteratedFDeriv_smul_le hW hL x hn).trans ?_
      rw [Finset.sum_mul]
      apply Finset.sum_le_sum
      intro i hi
      have hi' : i ≤ n := by
        rw [Finset.mem_range] at hi
        omega
      have h1 := hC i hi' x
      have h2 := hK' (n - i) (by omega) x
      calc (n.choose i : ℝ) * ‖iteratedFDeriv ℝ i (fun y => Real.exp (m * F y)) x‖ *
            ‖iteratedFDeriv ℝ (n - i) (fderiv ℝ (fun y => m * F y)) x‖
          ≤ (n.choose i : ℝ) * (C * Real.exp (m * F x)) * K := by gcongr
        _ = (n.choose i : ℝ) * C * K * Real.exp (m * F x) := by ring
    have hS : 0 ≤ ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * C * K :=
      Finset.sum_nonneg fun i _ => mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hC0) hK0
    refine ⟨max C (∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * C * K),
      le_max_of_le_left hC0, fun j hj x => ?_⟩
    rcases Nat.lt_or_ge j (n + 1) with hlt | hge
    · exact (hC j (by omega) x).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (hWpos x))
    · have hj' : j = n + 1 := by omega
      subst hj'
      exact (hnew x).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (hWpos x))

end Helpers

public theorem auxPathSmExp : Parisi.auxPathSmExpStatement := by
  unfold Parisi.auxPathSmExpStatement
  intro E _ _ F m hF
  unfold Parisi.auxPathSmBounded at hF
  obtain ⟨hF0, hF1⟩ := hF
  unfold Parisi.auxPathSmRelative
  refine ⟨contDiff_exp_mul hF0 m, fun x => Real.exp_pos _, fun n => ?_⟩
  obtain ⟨C, hC0, hC⟩ := exp_iteratedFDeriv_bound hF0 hF1 m n
  exact ⟨C, hC0, fun x => hC n le_rfl x⟩

end Parisi.AuxPath.Proofs
