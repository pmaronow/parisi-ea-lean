module
public import Parisi.Gauge.Statements.Curvature
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

open scoped ContDiff

namespace Parisi.Gauge.Proofs
open Local

variable {V : Type} [Fintype V] [DecidableEq V]

private theorem partition_contDiff (a : Noise V) :
    ContDiff ℝ ∞ (fun z : Noise V => partition (amplitudeEnergy a z)) := by
  unfold partition amplitudeEnergy
  fun_prop

private theorem logPartition_contDiff (a : Noise V) (hpos : ∀ z, 0 < partition (amplitudeEnergy a z)) :
    ContDiff ℝ ∞ (gaugeLogPartition a) :=
  (partition_contDiff a).log (fun z => (hpos z).ne')

private theorem background_contDiff (a : Noise V) (t : Option (Spin V)) :
    ContDiff ℝ ∞ (gaugeBackground a t) := by
  cases t with
  | none =>
    show ContDiff ℝ ∞ (fun z : Noise V =>
      SpinGlass.gaussianQuadratic z - amplitudeEnergy a z (allPlus V))
    unfold SpinGlass.gaussianQuadratic amplitudeEnergy
    fun_prop
  | some τ =>
    show ContDiff ℝ ∞ (fun z : Noise V =>
      SpinGlass.gaussianQuadratic z - amplitudeEnergy a z (allPlus V) - amplitudeEnergy a z τ)
    unfold SpinGlass.gaussianQuadratic amplitudeEnergy
    fun_prop

private theorem potential_contDiff (a : Noise V) (hlog : ContDiff ℝ ∞ (gaugeLogPartition a))
    (t : Option (Spin V)) : ContDiff ℝ ∞ (gaugePotential a t) := by
  unfold gaugePotential
  exact (background_contDiff a t).add (contDiff_const.mul hlog)

public theorem GaugeSmooth : Parisi.GaugeSmoothStatement := by
  intro V _ _ a reg
  have hpos : ∀ z, 0 < partition (amplitudeEnergy a z) := reg.1
  have hlog : ContDiff ℝ ∞ (gaugeLogPartition a) := logPartition_contDiff a hpos
  exact ⟨hlog.of_le (by simp), fun t => potential_contDiff a hlog t⟩

end Parisi.Gauge.Proofs
