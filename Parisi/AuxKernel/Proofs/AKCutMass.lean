module
public import Parisi.AuxKernel.Statements.Cuts

namespace Parisi.AuxKernel.Proofs

open MeasureTheory Filter Set Topology
open scoped ENNReal
open Parisi Parisi.Cascade

private lemma akBox_ennreal_tendsto (r : ℕ) (w : Law (Branches r))
    (hm : Monotone (akBox r)) (hu : (⋃ n, akBox r n) = univ) :
    Tendsto (fun n => w.toMeasure (akBox r n)) atTop (𝓝 1) := by
  have h := tendsto_measure_iUnion_atTop (μ := w.toMeasure) hm
  rw [hu, measure_univ] at h
  exact h

private lemma akBox_real_tendsto (r : ℕ) (w : Law (Branches r))
    (hm : Monotone (akBox r)) (hu : (⋃ n, akBox r n) = univ) :
    Tendsto (fun n => w.toMeasure.real (akBox r n)) atTop (𝓝 1) := by
  have h := (ENNReal.tendsto_toReal ENNReal.one_ne_top).comp
    (akBox_ennreal_tendsto r w hm hu)
  rw [ENNReal.toReal_one] at h
  exact h

public theorem AKCutMass : Parisi.AKCutMassStatement := by
  intro r w hm hu
  have hE := akBox_ennreal_tendsto r w hm hu
  exact ⟨akBox_real_tendsto r w hm hu, hE.eventually_ne one_ne_zero⟩

end Parisi.AuxKernel.Proofs
