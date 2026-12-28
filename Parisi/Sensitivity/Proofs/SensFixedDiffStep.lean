module
public import Parisi.Sensitivity.Statements.Path

namespace Parisi.Sensitivity.Proofs

open MeasureTheory Filter Set Topology
open Parisi.Local

public theorem SensFixedDiffStep : Parisi.SensFixedDiffStepStatement := by
  intro hPD hMom hLin hAvg hCov V _ _ a d L f hf s

  have hLd : Parisi.SensTest (Real.sqrt (sqNorm d)) (lin d) := hLin V d

  have hAv : ∀ r : ℝ, Integrable (fun z => Parisi.sensAvg (Parisi.sensLine a d r) f z)
      (Parisi.sensNoise V) :=
    fun r => (hAvg V (Parisi.sensLine a d r) L f hf).2.1

  have hCv : Integrable (fun z => Parisi.sensCov (Parisi.sensLine a d s) f (lin d) z)
      (Parisi.sensNoise V) :=
    (hCov V (Parisi.sensLine a d s) L (Real.sqrt (sqNorm d)) f (lin d) hf hLd).2.1

  have hbd : ∀ z : Parisi.Noise V, ∀ r ∈ (Set.univ : Set ℝ),
      ‖Parisi.sensCov (Parisi.sensLine a d r) f (lin d) z‖ ≤
        2 * L * Real.sqrt (sqNorm d) * sqNorm z := by
    intro z r _
    rw [Real.norm_eq_abs]
    exact (hCov V (Parisi.sensLine a d r) L (Real.sqrt (sqNorm d)) f (lin d) hf hLd).2.2 z

  have hint : Integrable (fun z : Parisi.Noise V => 2 * L * Real.sqrt (sqNorm d) * sqNorm z)
      (Parisi.sensNoise V) :=
    (hMom (Features V)).2.const_mul _

  have hdiff : ∀ z : Parisi.Noise V, ∀ r ∈ (Set.univ : Set ℝ),
      HasDerivAt (fun r' => Parisi.sensAvg (Parisi.sensLine a d r') f z)
        (Parisi.sensCov (Parisi.sensLine a d r) f (lin d) z) r :=
    fun z r _ => hPD V a d z f r
  unfold Parisi.sensObs Parisi.sensECov
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := Parisi.sensNoise V)
    (F := fun r z => Parisi.sensAvg (Parisi.sensLine a d r) f z)
    (F' := fun r z => Parisi.sensCov (Parisi.sensLine a d r) f (lin d) z)
    (x₀ := s) (bound := fun z => 2 * L * Real.sqrt (sqNorm d) * sqNorm z)
    (s := Set.univ) Filter.univ_mem
    (Filter.Eventually.of_forall fun r => (hAv r).aestronglyMeasurable)
    (hAv s)
    hCv.aestronglyMeasurable
    (Filter.Eventually.of_forall fun z r hr => hbd z r hr)
    hint
    (Filter.Eventually.of_forall fun z => hdiff z)
  exact key.2

end Parisi.Sensitivity.Proofs
