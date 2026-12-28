module
public import Parisi.Gauge.Statements.Action

open MeasureTheory ProbabilityTheory

namespace Parisi.Gauge.Proofs

open Parisi

variable {I : Type}

private lemma gaugeParity_mul_self (a : I → ℝ) (j : I) :
    gaugeParity a j * gaugeParity a j = 1 := by
  unfold gaugeParity
  split_ifs <;> norm_num

private lemma gaugeParity_eq_one_or (a : I → ℝ) (j : I) :
    gaugeParity a j = 1 ∨ gaugeParity a j = -1 := by
  unfold gaugeParity
  split_ifs
  · exact Or.inr rfl
  · exact Or.inl rfl

private lemma gaugeReflect_involutive (a : I → ℝ) :
    Function.Involutive (gaugeReflect a) := by
  intro z
  funext j
  show gaugeParity a j * (gaugeParity a j * z j) = z j
  rw [← mul_assoc, gaugeParity_mul_self, one_mul]

private lemma gaugeReflect_measurable [Fintype I] (a : I → ℝ) :
    Measurable (gaugeReflect a) :=
  measurable_pi_iff.mpr fun j => by
    show Measurable fun z : I → ℝ => gaugeParity a j * z j
    exact (measurable_pi_apply j).const_mul _

private noncomputable def gaugeEquiv [Fintype I] (a : I → ℝ) : (I → ℝ) ≃ᵐ (I → ℝ) where
  toFun := gaugeReflect a
  invFun := gaugeReflect a
  left_inv := gaugeReflect_involutive a
  right_inv := gaugeReflect_involutive a
  measurable_toFun := gaugeReflect_measurable a
  measurable_invFun := gaugeReflect_measurable a

private lemma iid_toMeasure_eq_pi (J : Type) [Fintype J] :
    (iid J).toMeasure = Measure.pi fun _ : J => gaussianReal 0 1 := by
  show Measure.infinitePi (fun _ : J => gaussianReal 0 1) = _
  rw [Measure.infinitePi_eq_pi]

private lemma gauss_factor_measurePreserving (c : ℝ) (hc : c = 1 ∨ c = -1) :
    MeasurePreserving (fun x : ℝ => c * x) (gaussianReal 0 1) (gaussianReal 0 1) := by
  rcases hc with h | h
  · subst h
    simp only [one_mul]
    exact MeasurePreserving.id _
  · subst h
    refine ⟨by fun_prop, ?_⟩
    have hf : (fun x : ℝ => (-1 : ℝ) * x) = fun x => -x := by
      funext x
      ring
    rw [hf, gaussianReal_map_neg, neg_zero]

private lemma gauss_reflect_measurePreserving [Fintype I] (a : I → ℝ) :
    MeasurePreserving (gaugeReflect a)
      (Measure.pi fun _ : I => gaussianReal 0 1) (Measure.pi fun _ : I => gaussianReal 0 1) := by
  have h : MeasurePreserving (fun (z : I → ℝ) (j : I) => gaugeParity a j * z j)
      (Measure.pi fun _ : I => gaussianReal 0 1) (Measure.pi fun _ : I => gaussianReal 0 1) :=
    measurePreserving_pi (f := fun j t => gaugeParity a j * t) _ _
      (fun j => gauss_factor_measurePreserving (gaugeParity a j) (gaugeParity_eq_one_or a j))
  exact h

private lemma volume_factor_measurePreserving (c : ℝ) (hc : c = 1 ∨ c = -1) :
    MeasurePreserving (fun x : ℝ => c * x) volume volume := by
  rcases hc with h | h
  · subst h
    simp only [one_mul]
    exact MeasurePreserving.id _
  · subst h
    have hf : (fun x : ℝ => (-1 : ℝ) * x) = fun x => -x := by
      funext x
      ring
    rw [hf]
    exact Measure.measurePreserving_neg volume

private lemma volume_reflect_measurePreserving [Fintype I] (a : I → ℝ) :
    MeasurePreserving (gaugeReflect a) (volume : Measure (I → ℝ)) volume := by
  have h : MeasurePreserving (fun (z : I → ℝ) (j : I) => gaugeParity a j * z j)
      (volume : Measure (I → ℝ)) volume :=
    volume_preserving_pi (f := fun j t => gaugeParity a j * t)
      (fun j => volume_factor_measurePreserving (gaugeParity a j) (gaugeParity_eq_one_or a j))
  exact h

public theorem GaugeReflection : Parisi.GaugeReflectionStatement := by
  intro I _ a
  refine ⟨gaugeReflect_involutive a, ?_, ?_, volume_reflect_measurePreserving a⟩
  · exact (gaugeEquiv a).measurableEmbedding
  · rw [iid_toMeasure_eq_pi I]
    exact gauss_reflect_measurePreserving a

end Parisi.Gauge.Proofs
