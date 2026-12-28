module
public import Parisi.SwapRemainder.Statements.Law

namespace Parisi.SwapRemainder.Proofs

open MeasureTheory

private lemma injective_pair (a a' : ℕ) (h : a ≠ a') :
    Function.Injective ![a, a'] := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all

private lemma integral_sample_map {X : Type} [MeasurableSpace X] (G : Parisi.Law X) {n : ℕ}
    (e : Fin n → ℕ) (F : (Fin n → X) → ℝ) (hF : Measurable F) :
    ∫ σ, F (Parisi.sampleAt σ e) ∂(Parisi.replicas G).toMeasure =
      ∫ x, F x ∂((Parisi.replicas G).map (fun σ => Parisi.sampleAt σ e)).toMeasure := by
  rw [ProbabilityMeasure.toMeasure_map]
  exact (integral_map (Measurable.of_eval (fun i => measurable_pi_apply (e i))).aemeasurable
    hF.aestronglyMeasurable).symm

private lemma integral_sample_eq {X : Type} [MeasurableSpace X] (G : Parisi.Law X)
    (hpi : ∀ e : Fin 2 → ℕ, Function.Injective e →
      ((Parisi.replicas G).map (fun σ => Parisi.sampleAt σ e)).toMeasure =
        Measure.pi (fun _ : Fin 2 => G.toMeasure))
    (F : (Fin 2 → X) → ℝ) (hF : Measurable F) (e : Fin 2 → ℕ) (he : Function.Injective e) :
    ∫ σ, F (Parisi.sampleAt σ e) ∂(Parisi.replicas G).toMeasure =
      ∫ x, F x ∂(Measure.pi fun _ : Fin 2 => G.toMeasure) := by
  rw [integral_sample_map G e F hF, hpi e he]

public theorem SRFixedPair : Parisi.SRFixedPairStatement := by
  unfold Parisi.SRFixedPairStatement Parisi.sRPair
  intro hR d L G a a' hne f
  unfold Parisi.Contracts.ReplicasStatement at hR
  have hpi : ∀ e : Fin 2 → ℕ, Function.Injective e →
      ((Parisi.replicas G).map (fun σ => Parisi.sampleAt σ e)).toMeasure =
        Measure.pi (fun _ : Fin 2 => G.toMeasure) :=
    (hR.1 (Parisi.Spin (Parisi.Torus d L))).2 G 2
  have hF : Measurable (fun x : Fin 2 → Parisi.Spin (Parisi.Torus d L) => f (x 0) (x 1)) :=
    measurable_of_finite _
  have h1 := integral_sample_eq G hpi (fun x => f (x 0) (x 1)) hF ![a, a']
    (injective_pair a a' hne)
  have h2 := integral_sample_eq G hpi (fun x => f (x 0) (x 1)) hF ![0, 1]
    (injective_pair 0 1 (by norm_num))
  exact h1.trans h2.symm

end Parisi.SwapRemainder.Proofs
