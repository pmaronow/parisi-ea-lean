module
public import Parisi.AuxPath.Statements.Aggregate
import Mathlib.Probability.Kernel.MeasurableIntegral
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.MeasurableSpace.Basic

namespace Parisi.AuxPath.Proofs

open MeasureTheory ProbabilityTheory

private lemma auxRI_abs_sign (s : Bool) : |Parisi.sign s| = 1 := by
  cases s <;> simp [Parisi.sign]

private lemma auxRI_measurable_coord {V : Type} (i : ℕ) (x : V) :
    Measurable (fun σ : ℕ → Parisi.Spin V => Parisi.sign (σ i x)) :=
  (measurable_of_countable Parisi.sign).comp
    ((measurable_pi_apply x).comp (measurable_pi_apply i))

private lemma auxRI_measurable_pair {V : Type} (x y : V) :
    Measurable (fun σ : ℕ → Parisi.Spin V => Parisi.u σ 0 1 x * Parisi.u σ 0 1 y) := by
  unfold Parisi.u
  exact ((auxRI_measurable_coord 0 x).mul (auxRI_measurable_coord 1 x)).mul
    ((auxRI_measurable_coord 0 y).mul (auxRI_measurable_coord 1 y))

private lemma auxRI_abs_pair_le {V : Type} (σ : ℕ → Parisi.Spin V) (x y : V) :
    |Parisi.u σ 0 1 x * Parisi.u σ 0 1 y| ≤ 1 := by
  simp [Parisi.u, abs_mul, auxRI_abs_sign]

private lemma auxRI_integrable_pair {V : Type} (μ : Parisi.Law (ℕ → Parisi.Spin V)) (x y : V) :
    Integrable (fun σ : ℕ → Parisi.Spin V => Parisi.u σ 0 1 x * Parisi.u σ 0 1 y)
      μ.toMeasure :=
  Integrable.mono' (integrable_const (1 : ℝ)) (auxRI_measurable_pair x y).aestronglyMeasurable
    (ae_of_all _ fun σ => by
      rw [Real.norm_eq_abs]
      exact auxRI_abs_pair_le σ x y)

private lemma auxRI_measurable_integral {Ω X : Type} [MeasurableSpace Ω] [MeasurableSpace X]
    (μ : Ω → Parisi.Law X) (hμ : Measurable μ) {F : X → ℝ} (hF : Measurable F) :
    Measurable (fun ω => ∫ x, F x ∂(μ ω).toMeasure) := by
  let κ : Kernel Ω X := ⟨fun ω => (μ ω).toMeasure, measurable_subtype_coe.comp hμ⟩
  exact (StronglyMeasurable.integral_kernel (κ := κ) hF.stronglyMeasurable).measurable

private lemma auxRI_abs_integral_le {V : Type} (μ : Parisi.Law (ℕ → Parisi.Spin V)) (x y : V) :
    |∫ σ, Parisi.u σ 0 1 x * Parisi.u σ 0 1 y ∂μ.toMeasure| ≤ 1 := by
  have h := norm_integral_le_of_norm_le_const (μ := μ.toMeasure) (C := 1)
    (f := fun σ : ℕ → Parisi.Spin V => Parisi.u σ 0 1 x * Parisi.u σ 0 1 y)
    (ae_of_all _ fun σ => by
      rw [Real.norm_eq_abs]
      exact auxRI_abs_pair_le σ x y)
  simpa [Real.norm_eq_abs] using h

public theorem auxPathReplicaInt : Parisi.auxPathReplicaIntStatement := by
  unfold Parisi.auxPathReplicaIntStatement
  intro ha hr p d L x y G
  obtain ⟨-, -, -, -, -, hK, -, -⟩ := ha p d L
  obtain ⟨hR, -, -, -, -, -⟩ := hr
  have hG : Measurable (fun e => G e) :=
    (hK (Parisi.torusK d L) (Parisi.Spatial.amp d L Parisi.Spatial.System.auxiliary ∅) ∅).1
  have hRep : Measurable (fun e => Parisi.replicas (G e)) :=
    (hR (Parisi.Spin (Parisi.Torus d L))).1.comp hG
  have hamb : IsProbabilityMeasure (Parisi.Spatial.ambient d L) := by
    unfold Parisi.Spatial.ambient Parisi.Spatial.treeLaw Parisi.Cascade.markedLaw
    infer_instance
  refine ⟨fun e => auxRI_integrable_pair (Parisi.replicas (G e)) x y, ?_⟩
  have hm := auxRI_measurable_integral (fun e => Parisi.replicas (G e)) hRep
    (F := fun σ : ℕ → Parisi.Spin (Parisi.Torus d L) => Parisi.u σ 0 1 x * Parisi.u σ 0 1 y)
    (auxRI_measurable_pair x y)
  exact Integrable.mono' (integrable_const (1 : ℝ)) hm.aestronglyMeasurable
    (ae_of_all _ fun e => by
      rw [Real.norm_eq_abs]
      exact auxRI_abs_integral_le (Parisi.replicas (G e)) x y)

end Parisi.AuxPath.Proofs
