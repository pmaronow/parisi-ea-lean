module
public import Parisi.Bands.Statements.Threshold

namespace Parisi.Bands.Proofs

open MeasureTheory Filter Topology

public theorem BandsFullLimit : Parisi.BandsFullLimitStatement := by
  intro Q E hmono hmeas hae
  have hU : MeasurableSet (⋃ n, E n) := MeasurableSet.iUnion hmeas
  have h0 : Q.toMeasure {G | ¬ G ∈ ⋃ n, E n} = 0 := ae_iff.mp hae
  have hmass : Q.toMeasure (⋃ n, E n) = 1 :=
    (prob_compl_eq_zero_iff hU).mp h0
  have ht : Tendsto (Q.toMeasure ∘ E) atTop (𝓝 (Q.toMeasure (⋃ n, E n))) :=
    tendsto_measure_iUnion_atTop hmono
  rw [hmass] at ht
  have h2 := (ENNReal.tendsto_toReal ENNReal.one_ne_top).comp ht
  simpa [measureReal_def, Function.comp_def, ENNReal.toReal_one] using h2

end Parisi.Bands.Proofs
