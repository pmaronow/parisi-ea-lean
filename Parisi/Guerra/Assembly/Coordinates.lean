module
public import Parisi.Guerra.Statements.Coordinates

public section
open MeasureTheory
namespace Parisi

theorem guerraJointLaw_of_split_scale (hs : GuerraSplitNoiseStatement)
    (hc : GuerraScaleFieldsStatement) : GuerraJointLawStatement := by
  intro p V _ _
  exact ((hc p V).prod (MeasurePreserving.id (iid (Edge V)).toMeasure)).comp (hs V)

theorem guerraEnergy_of_edgeEntry (he : GuerraEdgeEntryStatement) :
    GuerraEnergyStatement := by
  intro p V _ _ z
  funext σ
  unfold profileEnergy amplitudeEnergy
  rw [Fintype.sum_sum_type, add_comm]
  simp only [amplitudes, feature, Sum.elim_inl, Sum.elim_inr, he V, div_eq_mul_inv,
    guerraEnergy, guerraDecode, guerraScale, guerraSplit]

end Parisi
