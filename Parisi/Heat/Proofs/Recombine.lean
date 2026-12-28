module
public import Parisi.Heat.Statements.Scalar
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.ContDiff.Deriv

namespace Parisi.Heat.Proofs

open Parisi.Heat MeasureTheory Set

private lemma deriv_sub_fun (g b : ℝ → ℝ) (hg : ContDiff ℝ 2 g) (hb : ContDiff ℝ 2 b) :
    deriv (g - b) = fun x => deriv g x - deriv b x := by
  funext x
  have hgd : DifferentiableAt ℝ g x := (hg.differentiable (by norm_num)) x
  have hbd : DifferentiableAt ℝ b x := (hb.differentiable (by norm_num)) x
  show deriv (fun y => g y - b y) x = deriv g x - deriv b x
  exact deriv_sub hgd hbd

private lemma deriv_deriv_sub_pt (g b : ℝ → ℝ) (hg : ContDiff ℝ 2 g) (hb : ContDiff ℝ 2 b)
    (x : ℝ) :
    deriv (deriv (g - b)) x = deriv (deriv g) x - deriv (deriv b) x := by
  rw [deriv_sub_fun g b hg hb]
  have h1 : DifferentiableAt ℝ (deriv g) x := (hg.differentiable_deriv_two) x
  have h2 : DifferentiableAt ℝ (deriv b) x := (hb.differentiable_deriv_two) x
  exact deriv_sub h1 h2

private lemma amp_split (g b : ℝ → ℝ) (t : ℝ)
    (hb : Integrable (fun z => b (t * z)) standard)
    (hr : Integrable (fun z => (g - b) (t * z)) standard) :
    amp g t = amp b t + amp (g - b) t := by
  unfold amp
  rw [← integral_add hb hr]
  congr 1
  funext z
  simp only [Pi.sub_apply]
  ring

private lemma amp_deriv_deriv_split (g b : ℝ → ℝ) (hg : ContDiff ℝ 2 g) (hb : ContDiff ℝ 2 b)
    (t : ℝ)
    (h1 : Integrable (fun z => deriv (deriv b) (t * z)) standard)
    (h2 : Integrable (fun z => deriv (deriv (g - b)) (t * z)) standard) :
    amp (deriv (deriv g)) t = amp (deriv (deriv b)) t + amp (deriv (deriv (g - b))) t := by
  unfold amp
  rw [← integral_add h1 h2]
  congr 1
  funext z
  rw [deriv_deriv_sub_pt g b hg hb (t * z)]
  ring

public theorem Recombine : Parisi.Heat.RecombineStatement := by
  intro g b hg hb hbI hrI u hvb hvr
  unfold Parisi.Heat.varDeriv at hvb hvr ⊢
  have hfun : (fun a => amp g (Real.sqrt a))
      = (fun a => amp b (Real.sqrt a) + amp (g - b) (Real.sqrt a)) := by
    funext a
    exact amp_split g b (Real.sqrt a) (hbI _).1 (hrI _).1
  have hrate : amp (deriv (deriv g)) (Real.sqrt u) / 2
      = amp (deriv (deriv b)) (Real.sqrt u) / 2
        + amp (deriv (deriv (g - b))) (Real.sqrt u) / 2 := by
    rw [amp_deriv_deriv_split g b hg hb (Real.sqrt u) (hbI _).2 (hrI _).2, add_div]
  rw [hfun, hrate]
  exact hvb.add hvr

end Parisi.Heat.Proofs
