module
public import Parisi.PinLikelihood.Statements.Change

@[expose] public section
noncomputable section
open MeasureTheory
namespace Parisi.PinLikelihood.Proofs

variable {d : Parisi.Dim} {L : Parisi.Side}

private lemma plShift_measurable (p : Parisi.Parameters) (B : Finset (Parisi.Torus d L))
    (y : Parisi.Torus d L) :
    Measurable fun z : Parisi.Noise (Parisi.Torus d L) => Parisi.plShift p B y z := by
  unfold Parisi.plShift Parisi.Local.lin
  exact Finset.measurable_sum _ fun i _ => (measurable_pi_apply i).const_mul _

private lemma tiltField_measurable (p : Parisi.Parameters) (B : Finset (Parisi.Torus d L))
    (y : Parisi.Torus d L) :
    Measurable fun z : Parisi.Noise (Parisi.Torus d L) => Parisi.Spatial.tiltField p B y z := by
  unfold Parisi.Spatial.tiltField
  refine Finset.measurable_sum _ fun e _ => ?_
  split_ifs
  · exact (measurable_pi_apply _).const_mul _
  · exact measurable_const

private lemma plA_measurable (p : Parisi.Parameters) (B : Finset (Parisi.Torus d L)) :
    Measurable (Parisi.plA p B) := by
  refine measurable_pi_iff.mpr fun c => ?_
  rcases c with y | e
  · show Measurable fun z : Parisi.Noise (Parisi.Torus d L) =>
      Parisi.plSlope p.γ (Parisi.plV p B y) * z (Sum.inl y) +
        Parisi.plShift p B y z / Real.sqrt (p.γ + Parisi.plV p B y)
    exact ((measurable_pi_apply (Sum.inl y)).const_mul (Parisi.plSlope p.γ (Parisi.plV p B y))).add
      ((plShift_measurable p B y).div_const (Real.sqrt (p.γ + Parisi.plV p B y)))
  · show Measurable fun z : Parisi.Noise (Parisi.Torus d L) => z (Sum.inr e)
    exact measurable_pi_apply (Sum.inr e)

private lemma likelihood_factor_measurable (p : Parisi.Parameters)
    (B : Finset (Parisi.Torus d L)) (y : Parisi.Torus d L) :
    Measurable fun z : Parisi.Noise (Parisi.Torus d L) =>
      Real.sqrt (p.γ / (p.γ + Parisi.Spatial.tiltVar p B y)) *
        Real.exp ((Real.sqrt p.γ * z (Sum.inl y)) ^ 2 / (2 * p.γ) -
          (Real.sqrt p.γ * z (Sum.inl y) + Parisi.Spatial.tiltField p B y z) ^ 2 /
            (2 * (p.γ + Parisi.Spatial.tiltVar p B y))) := by
  have h1 : Measurable fun z : Parisi.Noise (Parisi.Torus d L) =>
      Real.sqrt p.γ * z (Sum.inl y) := (measurable_pi_apply (Sum.inl y)).const_mul _
  have hT := tiltField_measurable p B y
  have hA : Measurable fun z : Parisi.Noise (Parisi.Torus d L) =>
      (Real.sqrt p.γ * z (Sum.inl y)) ^ 2 / (2 * p.γ) :=
    (h1.pow_const 2).div_const _
  have hB : Measurable fun z : Parisi.Noise (Parisi.Torus d L) =>
      (Real.sqrt p.γ * z (Sum.inl y) + Parisi.Spatial.tiltField p B y z) ^ 2 /
        (2 * (p.γ + Parisi.Spatial.tiltVar p B y)) :=
    ((h1.add hT).pow_const 2).div_const _
  exact (hA.sub hB).exp.const_mul _

private lemma likelihood_measurable (p : Parisi.Parameters) (B : Finset (Parisi.Torus d L)) :
    Measurable (Parisi.Spatial.likelihood p B) := by
  unfold Parisi.Spatial.likelihood
  exact Finset.measurable_prod _ fun y _ => likelihood_factor_measurable p B y

private lemma likelihood_nonneg (p : Parisi.Parameters) (B : Finset (Parisi.Torus d L))
    (z : Parisi.Noise (Parisi.Torus d L)) : 0 ≤ Parisi.Spatial.likelihood p B z := by
  unfold Parisi.Spatial.likelihood
  exact Finset.prod_nonneg fun y _ => mul_nonneg (Real.sqrt_nonneg _) (Real.exp_pos _).le

public theorem plRegular : Parisi.plRegularStatement := by
  unfold Parisi.plRegularStatement
  intro p d L B
  exact ⟨plA_measurable p B, likelihood_measurable p B, fun z => likelihood_nonneg p B z⟩

end Parisi.PinLikelihood.Proofs
