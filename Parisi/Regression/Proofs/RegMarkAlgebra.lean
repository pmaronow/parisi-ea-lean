module
public import Parisi.Regression.Statements.Branch

namespace Parisi.Regression.Proofs

open Parisi Parisi.Local

variable {C : Radius}

private theorem centered_eq {n : ℕ} (p : Parameters) (s : RegSite C) (F : Test n)
    (τ : RegSample s.U) :
    regCenterTest p s F τ =
      ((readOff F (weighted (fun j : Outside s.i => s.D.K s.i j.val) τ) -
        fullMean p s.D.K s.i F : ℝ) : ℂ) := by
  unfold regCenterTest regSpinF regMu regR regK
  rw [Complex.ofReal_sub]

private theorem branch_false {n : ℕ} (p : Parameters) (s : RegSite C) (F : Test n)
    (g : Outside s.i → ℝ) (τ : RegSample s.U) :
    branchTerm p s.D.K s.i F 0 false g τ =
      ((readOff F (weighted (fun j : Outside s.i => s.D.K s.i j.val) τ) -
        fullMean p s.D.K s.i F : ℝ) : ℂ) := by
  simp [branchTerm, phase]

private theorem branch_true {n : ℕ} (p : Parameters) (s : RegSite C) (F : Test n) (ω : ℝ)
    (g : Outside s.i → ℝ) (τ : RegSample s.U) :
    branchTerm p s.D.K s.i F ω true g τ =
      ((readOff F (weighted (fun j : Outside s.i => s.D.K s.i j.val) τ) -
        fullMean p s.D.K s.i F : ℝ) : ℂ) * phase ω (incident p s.D.K s.i g (τ 0)) *
      (((∑ j ∈ Finset.Ico 1 n, Real.exp (-2 * incident p s.D.K s.i g (τ j))) -
        (n : ℝ) * Real.exp (-2 * incident p s.D.K s.i g (τ n)) : ℝ) : ℂ) := rfl

private theorem regWord_mul_const (n : ℕ) (w : ℂ) (M : ℕ → ℂ) :
    regWord n (fun a => w * M a) = w * regWord n M := by
  simp only [regWord, mul_sub, Finset.mul_sum]
  ring

private theorem regWord_ofReal (n : ℕ) (M : ℕ → ℝ) :
    regWord n (fun a => ((M a : ℝ) : ℂ)) =
      ((((∑ j ∈ Finset.Ico 1 n, M j) - (n : ℝ) * M n : ℝ)) : ℂ) := by
  unfold regWord
  rw [Complex.ofReal_sub, Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_natCast]

private theorem key_true {n : ℕ} (p : Parameters) (s : RegSite C) (F : Test n) (ω : ℝ)
    (g : Outside s.i → ℝ) (τ : RegSample s.U) :
    regCenterTest p s F τ *
      regWord n (fun a => regProduct ω a (fun j : s.U => Real.sqrt (regV p s j) * g j) τ) =
      branchTerm p s.D.K s.i F ω true g τ := by
  have hp : ∀ a : ℕ, regProduct ω a (fun j : s.U => Real.sqrt (regV p s j) * g j) τ =
      phase ω (incident p s.D.K s.i g (τ 0)) *
        ((Real.exp (-2 * incident p s.D.K s.i g (τ a)) : ℝ) : ℂ) :=
    fun a => rfl
  rw [branch_true, centered_eq]
  simp only [hp]
  rw [regWord_mul_const, regWord_ofReal]
  ring

private theorem regMarkAlgebra_aux : Parisi.RegMarkAlgebraStatement := by
  intro p C s n F ω l z g τ
  cases l with
  | false =>
    show regCenterTest p s F τ * 1 = branchTerm p s.D.K s.i F 0 false g τ
    rw [branch_false, centered_eq, mul_one]
  | true =>
    show regCenterTest p s F τ *
        regWord n (fun a => regProduct ω a (fun j : s.U => Real.sqrt (regV p s j) * g j) τ) =
      branchTerm p s.D.K s.i F ω true g τ
    exact key_true p s F ω g τ

public theorem RegMarkAlgebra : Parisi.RegMarkAlgebraStatement := by
  exact regMarkAlgebra_aux

end Parisi.Regression.Proofs
