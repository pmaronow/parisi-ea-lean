module
public import Parisi.Concentration.Statements.Density

open Parisi.Local

namespace Parisi.Concentration.Proofs

private lemma coord_sq_deriv {I : Type} (x w : I → ℝ) (t : ℝ) (i : I) :
    HasDerivAt (fun s : ℝ => (x i + s * w i) * (x i + s * w i) / 2)
      ((x i + t * w i) * w i) t := by
  have h1 : HasDerivAt (fun s : ℝ => x i + s * w i) (w i) t := by
    simpa using ((hasDerivAt_id t).mul_const (w i)).const_add (x i)
  have h2 := (h1.mul h1).div_const 2
  convert h2 using 1
  ring

private lemma sum_sq_deriv {I : Type} [Fintype I] (x w : I → ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => ∑ i, (x i + s * w i) * (x i + s * w i) / 2)
      (∑ i, (x i + t * w i) * w i) t :=
  HasDerivAt.fun_sum fun i _ => coord_sq_deriv x w t i

private lemma coord_lin_deriv {I : Type} (x w : I → ℝ) (t : ℝ) (i : I) :
    HasDerivAt (fun s : ℝ => (x i + s * w i) * w i) (w i * w i) t := by
  have h1 : HasDerivAt (fun s : ℝ => x i + s * w i) (w i) t := by
    simpa using ((hasDerivAt_id t).mul_const (w i)).const_add (x i)
  exact h1.mul_const (w i)

private lemma sum_lin_deriv {I : Type} [Fintype I] (x w : I → ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => ∑ i, (x i + s * w i) * w i) (∑ i, w i * w i) t :=
  HasDerivAt.fun_sum fun i _ => coord_lin_deriv x w t i

public theorem ConcSquareDeriv : Parisi.ConcSquareDerivStatement := by
  intro I inst x w t
  have hf : (fun s : ℝ => sqNorm (x + s • w) / 2) =
      fun s : ℝ => ∑ i, (x i + s * w i) * (x i + s * w i) / 2 := by
    funext s
    unfold sqNorm
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hg : (fun s : ℝ => lin (x + s • w) w) =
      fun s : ℝ => ∑ i, (x i + s * w i) * w i := by
    funext s
    unfold lin
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have hl : lin (x + t • w) w = ∑ i, (x i + t * w i) * w i := by
    unfold lin
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have hsq : sqNorm w = ∑ i, w i * w i := by
    unfold sqNorm
    exact Finset.sum_congr rfl fun i _ => sq (w i)
  constructor
  · rw [hf, hl]
    exact sum_sq_deriv x w t
  · rw [hg, hsq]
    exact sum_lin_deriv x w t

end Parisi.Concentration.Proofs
