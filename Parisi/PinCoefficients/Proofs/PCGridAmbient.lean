module
public import Parisi.PinCoefficients.Statements.Translate

namespace Parisi.PinCoefficients.Proofs

open MeasureTheory ProbabilityTheory Parisi.Spatial

private lemma treeLaw_isFiniteMeasure (d : Parisi.Dim) (L : Parisi.Side) :
    IsFiniteMeasure (treeLaw d L) := by
  unfold treeLaw Parisi.Cascade.markedLaw
  infer_instance

private lemma move_eq_prodMap (d : Parisi.Dim) (L : Parisi.Side) (a : Parisi.Noise (Parisi.Torus d L)) :
    Parisi.PC.move a = Prod.map (fun z : Parisi.Noise (Parisi.Torus d L) => z + a) id := rfl

public theorem PCGridAmbient : Parisi.PCGridAmbientStatement := by
  unfold Parisi.PCGridAmbientStatement
  intro d L a h
  dsimp only [Parisi.PC.noiseShift] at h
  obtain ⟨hadd, hden, hmap⟩ := h
  have hfin : IsFiniteMeasure (treeLaw d L) := treeLaw_isFiniteMeasure d L
  have hdensE : Measurable (fun e : Env d L => Parisi.PC.density a e.1) :=
    hden.comp measurable_fst
  have hmoveM : Measurable (Parisi.PC.move a) := by
    rw [move_eq_prodMap]
    exact Measurable.prodMap hadd measurable_id
  have hdensμ : Measurable (fun z : Parisi.Noise (Parisi.Torus d L) =>
      ENNReal.ofReal (Parisi.PC.density a z)) :=
    hden.ennreal_ofReal
  unfold Parisi.PC.envShift
  refine ⟨hmoveM, hdensE, ?_⟩
  unfold ambient
  rw [move_eq_prodMap, ← Measure.map_prod_map ((iid (Features (Torus d L))).toMeasure)
    (treeLaw d L) hadd measurable_id, Measure.map_id, hmap,
    prod_withDensity_left (ν := treeLaw d L) hdensμ]

end Parisi.PinCoefficients.Proofs
