module
public import Parisi.Regression.Statements.Approximation

open MeasureTheory
namespace Parisi.Regression.Proofs
open Parisi Parisi.Local Parisi.Contracts

private lemma expMap_measurable_sign : Measurable Parisi.sign := measurable_of_finite _

private lemma expMap_measurable_ofReal {X : Type} [MeasurableSpace X] {f : X → ℝ}
    (hf : Measurable f) : Measurable (fun x => (f x : ℂ)) :=
  Complex.measurable_ofReal.comp hf

private lemma expMap_measurable_feature_coord (V : Type) [Fintype V] (j : Features V) :
    Measurable (fun σ : Spin V => feature σ j) :=
  measurable_of_finite _

private lemma expMap_measurable_weighted {V : Type} [Fintype V] (w : V → ℝ) (i j : ℕ) :
    Measurable (fun τ : ℕ → Spin V => weighted w τ i j) := by
  unfold weighted u
  refine Finset.measurable_sum Finset.univ (fun v _ => measurable_const.mul ?_)
  exact (expMap_measurable_sign.comp ((measurable_pi_apply v).comp (measurable_pi_apply i))).mul
    (expMap_measurable_sign.comp ((measurable_pi_apply v).comp (measurable_pi_apply j)))

private lemma expMap_measurable_regM {C : Radius} (p : Parameters) (s : RegSite C) (a : ℕ) :
    Measurable (fun x : RegObs s.U => regM p s a x) := by
  have hF : Measurable (fun y : RegObs s.U => feature (y.2 a)) :=
    Measurable.of_eval (fun j : Features s.U =>
      (expMap_measurable_feature_coord s.U j).comp ((measurable_pi_apply a).comp measurable_snd))
  have hG : Measurable (fun y : RegObs s.U => gaugeNoise (y.2 a) y.1) :=
    Measurable.of_eval (fun j : Features s.U =>
      ((measurable_pi_apply j).comp hF).mul ((measurable_pi_apply j).comp measurable_fst))
  unfold regM lin
  exact Finset.measurable_sum Finset.univ
    (fun i _ => measurable_const.mul ((measurable_pi_apply i).comp hG))

private lemma expMap_measurable_regCov {C : Radius} (p : Parameters) (s : RegSite C) (a : ℕ) :
    Measurable (fun x : RegObs s.U => regCov p s x.2 0 a) :=
  (expMap_measurable_weighted (fun j => regSD p s j ^ 2) 0 a).comp measurable_snd

private lemma expMap_measurable_regR {C : Radius} (s : RegSite C) (a : ℕ) :
    Measurable (fun x : RegObs s.U => regR s x.2 0 a) :=
  (expMap_measurable_weighted (regK s) 0 a).comp measurable_snd

private lemma expMap_measurable_regZ {C : Radius} (p : Parameters) (s : RegSite C)
    (ω : ℝ) (a : ℕ) :
    Measurable (fun x : RegObs s.U => regZ p s ω a x) := by
  have h0 : Measurable (fun x : RegObs s.U => regM p s 0 x) := expMap_measurable_regM p s 0
  have ha : Measurable (fun x : RegObs s.U => regM p s a x) := expMap_measurable_regM p s a
  have hc : Measurable (fun x : RegObs s.U => regCov p s x.2 0 a) :=
    expMap_measurable_regCov p s a
  have e1 : Measurable (fun x : RegObs s.U => ((ω * regM p s 0 x : ℝ) : ℂ) * Complex.I) :=
    (expMap_measurable_ofReal (measurable_const.mul h0)).mul measurable_const
  have e2 : Measurable (fun x : RegObs s.U => ((2 * regM p s a x : ℝ) : ℂ)) :=
    expMap_measurable_ofReal (measurable_const.mul ha)
  have e3 : Measurable (fun _ : RegObs s.U => ((regH ω * regDiag p s : ℝ) : ℂ)) :=
    measurable_const
  have e4 : Measurable (fun x : RegObs s.U =>
      ((-2 * ω * regCov p s x.2 0 a : ℝ) : ℂ) * Complex.I) :=
    (expMap_measurable_ofReal (measurable_const.mul hc)).mul measurable_const
  exact ((e1.sub e2).add e3).add e4

private lemma expMap_measurable_regTarget {C : Radius} (p : Parameters) (s : RegSite C)
    (ω : ℝ) (a : ℕ) :
    Measurable (fun x : RegObs s.U => regTarget p s ω a x) := by
  have hR := expMap_measurable_regR s a
  exact measurable_const.add
    ((expMap_measurable_ofReal (measurable_const.mul hR)).mul measurable_const)

private lemma expMap_measurable_fourier {C : Radius} (p : Parameters) (s : RegSite C)
    (ω : ℝ) (a : ℕ) :
    Measurable (fun x : RegObs s.U => fourier p ω (regR s x.2 0 a)) := by
  have hR := expMap_measurable_regR s a
  have h : Measurable (fun x : RegObs s.U =>
      ((-2 * ω * p.t * regR s x.2 0 a : ℝ) : ℂ) * Complex.I) :=
    (expMap_measurable_ofReal (measurable_const.mul hR)).mul measurable_const
  exact Complex.continuous_exp.measurable.comp h

private lemma expMap_measurable_diff {C : Radius} (p : Parameters) (s : RegSite C)
    (ω : ℝ) (a : ℕ) : Measurable (regDiff p s ω a) := by
  have h : Measurable (fun x : RegObs s.U => regZ p s ω a x - regTarget p s ω a x) :=
    (expMap_measurable_regZ p s ω a).sub (expMap_measurable_regTarget p s ω a)
  exact h.norm

private lemma expMap_measurable_size {C : Radius} (p : Parameters) (s : RegSite C)
    (ω : ℝ) (a : ℕ) : Measurable (regSize p s ω a) := by
  have hz : Measurable (fun x : RegObs s.U => (regZ p s ω a x).re) :=
    Complex.continuous_re.measurable.comp (expMap_measurable_regZ p s ω a)
  have ht : Measurable (fun x : RegObs s.U => (regTarget p s ω a x).re) :=
    Complex.continuous_re.measurable.comp (expMap_measurable_regTarget p s ω a)
  exact (Real.continuous_exp.measurable.comp hz).add
    (Real.continuous_exp.measurable.comp ht)

private lemma expMap_measurable_point {C : Radius} (p : Parameters) (s : RegSite C)
    (ω : ℝ) (a : ℕ) : Measurable (regPoint p s ω a) := by
  have h : Measurable (fun x : RegObs s.U =>
      Complex.exp (regZ p s ω a x) - regFactor p s ω * fourier p ω (regR s x.2 0 a)) :=
    (Complex.continuous_exp.measurable.comp (expMap_measurable_regZ p s ω a)).sub
      (measurable_const.mul (expMap_measurable_fourier p s ω a))
  exact h

public theorem RegExponentMaps : Parisi.RegExponentMapsStatement := by
  unfold Parisi.RegExponentMapsStatement
  intro p C s ω a
  exact ⟨expMap_measurable_diff p s ω a, expMap_measurable_size p s ω a,
    expMap_measurable_point p s ω a⟩

end Parisi.Regression.Proofs
