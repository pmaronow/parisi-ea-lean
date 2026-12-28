module
public import Parisi.AuxPath.Statements.IPIndex

namespace Parisi.AuxPath.Proofs

open MeasureTheory ProbabilityTheory OAI.IsingPerceptron
open scoped ENNReal
open Parisi.Spatial Parisi.AuxPath.IP

private lemma toNoise_measurable (d : Dim) (L : Side) :
    Measurable (toNoise (d := d) (L := L)) := by
  unfold toNoise
  exact (measurable_labeledNoiseJoin (Vec d L) (depth d)).comp
    (measurable_fst.prodMk
      ((measurable_markForestOfCoords (Vec d L) (depth d)).comp measurable_snd))

private lemma toNoise_map (d : Dim) (L : Side) :
    (coordLaw d L).map (toNoise (d := d) (L := L)) = noiseLaw d L :=
  labeledNoiseCoordinates_law (Vec d L) (depth d) (ipExponent d)
    (fun _ => iid (Torus d L))

private lemma noise_total_ae (d : Dim) (L : Side) (hL : CascadeExponents (depth d) (ipExponent d)) :
    ∀ᵐ T ∂(noiseLaw d L),
      0 < noiseTreeTotal (Vec d L) (depth d) T ∧ noiseTreeTotal (Vec d L) (depth d) T < ∞ := by
  have hmap : (noiseLaw d L).map (noiseTreeForget (Vec d L) (depth d)) =
      rawCascadeLaw (depth d) (ipExponent d) :=
    noiseCascadeLaw_forget (Vec d L) (depth d) (ipExponent d) (fun _ => iid (Torus d L))
  have hraw := (rawCascade_total_moments (depth d) (ipExponent d) hL).1
  apply ae_of_ae_map (p := fun T : RawTree (depth d) =>
      0 < rawTreeTotal (depth d) T ∧ rawTreeTotal (depth d) T < ∞)
    (measurable_noiseTreeForget (Vec d L) (depth d)).aemeasurable
  rw [hmap]
  exact hraw

public theorem auxPathIPNoiseJoin : Parisi.auxPathIPNoiseJoinStatement := by
  unfold Parisi.auxPathIPNoiseJoinStatement
  intro d L hL
  have hmp : MeasurePreserving (toNoise (d := d) (L := L)) (coordLaw d L) (noiseLaw d L) :=
    ⟨toNoise_measurable d L, toNoise_map d L⟩
  refine ⟨hmp, ?_⟩
  have hgood : ∀ᵐ ν ∂(noiseLaw d L), GoodNoiseTree (Vec d L) (depth d) ν :=
    noiseCascade_good (Vec d L) (depth d) (ipExponent d) hL (fun _ => iid (Torus d L))
  have hG := hmp.quasiMeasurePreserving.ae hgood
  have hT := hmp.quasiMeasurePreserving.ae (noise_total_ae d L hL)
  filter_upwards [hG, hT] with p hp hpT
  exact labeledLeafLaw_noiseMap (Vec d L) (depth d) p.1
    (markForestOfCoords (Vec d L) (depth d) p.2) hp hpT

end Parisi.AuxPath.Proofs
