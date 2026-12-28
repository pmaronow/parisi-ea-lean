module
public import Parisi.PoissonArrival.Statements.Cloud

namespace Parisi.PoissonArrival.Proofs

open MeasureTheory ProbabilityTheory Parisi.Cascade OAI.IsingPerceptron

private noncomputable def cpFactor (a : ℝ) (n : ℕ) : Measure (ℕ × (ℕ → ℝ)) :=
  (poissonMeasure (cell a n).mass).prod
    (Measure.infinitePi fun _ : ℕ => (cell a n).normalize.toMeasure)

private instance cpFactor_isProb (a : ℝ) (n : ℕ) : IsProbabilityMeasure (cpFactor a n) := by
  unfold cpFactor
  infer_instance

private theorem cpArrivals (a : ℝ) :
    (arrivals a).toMeasure = Measure.infinitePi (cpFactor a) :=
  rfl

private theorem cpFirst (a : ℝ) :
    (arrivals a).toMeasure = labeledPoissonLaw (cell a) := by
  rw [cpArrivals]
  rfl

private theorem cpCount (a : ℝ) (n : ℕ) :
    MeasurePreserving (fun e : Parisi.Cascade.Cloud => (e n).1) (arrivals a).toMeasure
      (poissonMeasure (cell a n).mass) := by
  rw [cpArrivals]
  exact measurePreserving_fst.comp (measurePreserving_eval_infinitePi (cpFactor a) n)

private theorem cpZeroAe (a : ℝ) (n : ℕ) :
    ∀ᵐ e ∂(arrivals a).toMeasure, (cell a n).mass = 0 → (e n).1 = 0 := by
  by_cases h : (cell a n).mass = 0
  · have hp := cpCount a n
    rw [h] at hp
    have hone : poissonMeasure (0 : NNReal) {0} = 1 := by
      rw [poissonMeasure_singleton]
      simp
    have hs : ∀ᵐ x ∂(poissonMeasure (0 : NNReal)), x ∈ ({0} : Set ℕ) :=
      (mem_ae_iff_prob_eq_one (measurableSet_singleton 0)).mpr hone
    exact (hp.quasiMeasurePreserving.ae hs).mono fun e he _ => Set.mem_singleton_iff.mp he
  · exact ae_of_all _ fun e hz => absurd hz h

public theorem CellProduct : Parisi.PoissonArrival.CellProductStatement := by
  unfold CellProductStatement
  intro a
  exact ⟨cpFirst a, fun n => cpCount a n, ae_all_iff.mpr (cpZeroAe a)⟩

end Parisi.PoissonArrival.Proofs
