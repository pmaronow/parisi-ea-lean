module
public import Parisi.PinCoefficients.Statements.Basic

namespace Parisi.PinCoefficients.Proofs

open MeasureTheory

variable {d : Parisi.Dim} {L : Parisi.Side}

private theorem measurable_guard {α : Type*} [MeasurableSpace α] {P : Prop} {inst : Decidable P}
    {f : α → ℝ} (hf : Measurable f) :
    Measurable (fun z => if P then f z else 0) := by
  by_cases h : P
  · have e : (fun z => if P then f z else 0) = f := funext fun z => by simp [h]
    rw [e]
    exact hf
  · have e : (fun z => if P then f z else 0) = fun _ => (0 : ℝ) :=
      funext fun z => by simp [h]
    rw [e]
    exact measurable_const

private theorem tiltVar_nonneg (p : Parisi.Parameters) (B : Finset (Parisi.Torus d L))
    (y : Parisi.Torus d L) : 0 ≤ Parisi.Spatial.tiltVar p B y := by
  unfold Parisi.Spatial.tiltVar
  refine Finset.sum_nonneg fun x _ => mul_nonneg p.ht.le ?_
  unfold Parisi.torusK
  split_ifs <;> positivity

private theorem factor_pos (p : Parisi.Parameters) (B : Finset (Parisi.Torus d L))
    (y : Parisi.Torus d L) (z : Parisi.Noise (Parisi.Torus d L)) :
    0 < Real.sqrt (p.γ / (p.γ + Parisi.Spatial.tiltVar p B y)) *
      Real.exp ((Real.sqrt p.γ * z (.inl y)) ^ 2 / (2 * p.γ) -
        (Real.sqrt p.γ * z (.inl y) + Parisi.Spatial.tiltField p B y z) ^ 2 /
          (2 * (p.γ + Parisi.Spatial.tiltVar p B y))) := by
  have hv := tiltVar_nonneg p B y
  apply mul_pos
  · apply Real.sqrt_pos.mpr
    apply div_pos p.hγ
    linarith [p.hγ]
  · exact Real.exp_pos _

private theorem measurable_tiltField (p : Parisi.Parameters) (B : Finset (Parisi.Torus d L))
    (y : Parisi.Torus d L) :
    Measurable fun z : Parisi.Noise (Parisi.Torus d L) => Parisi.Spatial.tiltField p B y z := by
  unfold Parisi.Spatial.tiltField
  refine Finset.measurable_sum _ fun e _ => ?_
  have hz : Measurable fun z : Parisi.Noise (Parisi.Torus d L) => z (.inr e) :=
    measurable_pi_apply _
  exact measurable_guard (hz.const_mul _)

private theorem likelihood_measurable (p : Parisi.Parameters) (B : Finset (Parisi.Torus d L)) :
    Measurable (Parisi.Spatial.likelihood p B) := by
  unfold Parisi.Spatial.likelihood
  refine Finset.measurable_prod _ fun y _ => ?_
  dsimp only
  have hz : Measurable fun z : Parisi.Noise (Parisi.Torus d L) => z (.inl y) :=
    measurable_pi_apply _
  have hh : Measurable fun z : Parisi.Noise (Parisi.Torus d L) =>
      Real.sqrt p.γ * z (.inl y) := hz.const_mul _
  have hT := measurable_tiltField p B y
  exact measurable_const.mul
    ((((hh.pow_const 2).div_const _).sub
      (((hh.add hT).pow_const 2).div_const _)).exp)

public theorem PCLikelihood : Parisi.PCLikelihoodStatement := by
  unfold Parisi.PCLikelihoodStatement
  intro p d L B
  refine ⟨likelihood_measurable p B, fun z => ?_⟩
  unfold Parisi.Spatial.likelihood
  exact Finset.prod_pos fun y _ => factor_pos p B y z

end Parisi.PinCoefficients.Proofs
