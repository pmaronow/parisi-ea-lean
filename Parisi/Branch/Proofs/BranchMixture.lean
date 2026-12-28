module
public import Parisi.Branch.Statements.Moment

namespace Parisi.Branch.Proofs

open MeasureTheory

private lemma major_eq {n : ℕ} (x : Parisi.Branch.Site n) (a : x.A) :
    x.major a = fun g => 1 + ∑ τ, Parisi.Branch.bw (x.U a) τ * Real.exp (-4 * x.Y g τ) :=
  rfl

private lemma incident_term {n : ℕ} (x : Parisi.Branch.Site n) (hI : x.incidentMoments)
    (τ : x.X) :
    Integrable (fun g => Real.exp (-4 * x.Y g τ)) x.μG ∧
      (∫ g, Real.exp (-4 * x.Y g τ) ∂x.μG) = Real.exp (8 * x.fieldVar) :=
  hI τ

private lemma sum_integrable {n : ℕ} (x : Parisi.Branch.Site n) (hI : x.incidentMoments)
    (w : x.X → ℝ) :
    Integrable (fun g => ∑ τ, w τ * Real.exp (-4 * x.Y g τ)) x.μG :=
  integrable_finsetSum Finset.univ (fun τ _ => (incident_term x hI τ).1.const_mul (w τ))

private lemma integral_sum {n : ℕ} (x : Parisi.Branch.Site n) (hI : x.incidentMoments)
    (w : x.X → ℝ) :
    (∫ g, ∑ τ, w τ * Real.exp (-4 * x.Y g τ) ∂x.μG) =
      ∑ τ, w τ * Real.exp (8 * x.fieldVar) := by
  rw [integral_finsetSum Finset.univ (fun τ _ => (incident_term x hI τ).1.const_mul (w τ))]
  refine Finset.sum_congr rfl (fun τ _ => ?_)
  rw [integral_const_mul, (incident_term x hI τ).2]

public theorem BranchMixture : Parisi.BranchMixtureStatement := by
  intro n x hI a hw
  obtain ⟨_, hw1⟩ := hw
  have hint := sum_integrable x hI (Parisi.Branch.bw (x.U a))
  have hcst : Integrable (fun _ : x.G => (1 : ℝ)) x.μG := integrable_const 1
  have hsum : (∑ τ, Parisi.Branch.bw (x.U a) τ * Real.exp (8 * x.fieldVar)) =
      Real.exp (8 * x.fieldVar) := by
    rw [← Finset.sum_mul, hw1, one_mul]
  have hle : x.fieldVar ≤ x.d.p.t * x.d.C.val :=
    mul_le_mul_of_nonneg_left (x.rows x.i) x.d.p.ht.le
  have h8 : 8 * x.fieldVar ≤ 8 * x.d.p.t * x.d.C.val := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hle (by norm_num)
  have hexp : Real.exp (8 * x.fieldVar) ≤ Real.exp (8 * x.d.p.t * x.d.C.val) :=
    Real.exp_le_exp.mpr h8
  have hmaj_int : Integrable (x.major a) x.μG := by
    rw [major_eq x a]
    exact hcst.add hint
  have hval : (∫ g, x.major a g ∂x.μG) = 1 + Real.exp (8 * x.fieldVar) := by
    show (∫ g, (1 + ∑ τ, Parisi.Branch.bw (x.U a) τ * Real.exp (-4 * x.Y g τ)) ∂x.μG) = _
    rw [integral_add hcst hint, integral_sum x hI, hsum, integral_const]
    simp
  refine ⟨hmaj_int, ?_⟩
  rw [hval]
  show 1 + Real.exp (8 * x.fieldVar) ≤ 1 + Real.exp (8 * x.d.p.t * x.d.C.val)
  linarith

end Parisi.Branch.Proofs
