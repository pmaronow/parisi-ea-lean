module
public import Parisi.AuxPath.Statements.IPIndex

namespace Parisi.AuxPath.Proofs

open MeasureTheory ProbabilityTheory Parisi Spatial Parisi.AuxPath.IP OAI.IsingPerceptron

private lemma measurable_noiseZ_uncurry (d : Dim) (L : Side) :
    Measurable (Function.uncurry (noiseZ (d := d) (L := L))) := by
  show Measurable (fun q : NoiseEnv d L × NoisePath d L => noiseLeafMark (depth d) q.2)
  exact measurable_pi_iff.mpr fun i => (measurable_noiseLeafMark (depth d) i).comp measurable_snd

private lemma measurable_noiseLeafMark_depth (d : Dim) (L : Side) :
    Measurable (fun v : NoisePath d L => noiseLeafMark (depth d) v) :=
  measurable_pi_iff.mpr fun i => measurable_noiseLeafMark (depth d) i

private lemma noiseLaw_prob (d : Dim) (L : Side) : IsProbabilityMeasure (noiseLaw d L) := by
  unfold noiseLaw
  infer_instance

private lemma noiseK_prob (d : Dim) (L : Side) (p : NoiseEnv d L) :
    IsProbabilityMeasure (noiseK p) := by
  unfold noiseK
  infer_instance

private lemma measurable_noiseK (d : Dim) (L : Side) : Measurable (noiseK (d := d) (L := L)) :=
  (noiseLeafKernel (Vec d L) (depth d)).measurable

private lemma noiseZ_toNoisePath (d : Dim) (L : Side) (p : Coord d L) (v : LabeledLeaf (depth d)) :
    noiseZ (toNoise p) (toNoisePath p v) = coordZ p v := by
  funext i
  exact noiseLeafMark_labeled (depth d) p.1 p.2 v i

private lemma mark_map_toNoisePath (d : Dim) (L : Side) (p : Coord d L) :
    ((coordK p).map (toNoisePath p)).map (noiseZ (toNoise p)) = (coordK p).map (coordZ p) := by
  have hf : Measurable (toNoisePath p) := measurable_of_countable (toNoisePath p)
  have hg : Measurable (noiseZ (toNoise p)) := measurable_noiseLeafMark_depth d L
  rw [Measure.map_map hg hf]
  congr 1
  funext v
  exact noiseZ_toNoisePath d L p v

public theorem auxPathIPNoiseMatch : Parisi.auxPathIPNoiseMatchStatement := by
  intro d L hcoord hmp hae
  unfold matched at hcoord ⊢
  obtain ⟨_, _, _, _, Γ, instΓ, R, f, G, hf, hg, hid⟩ := hcoord
  refine ⟨noiseLaw_prob d L, noiseK_prob d L, measurable_noiseK d L,
    measurable_noiseZ_uncurry d L, Γ, instΓ, R, f, toNoise ∘ G, hf, hmp.comp hg, ?_⟩
  have h1 : ∀ᵐ w ∂R, (coordK (G w)).map (toNoisePath (G w)) = noiseK (toNoise (G w)) :=
    hg.quasiMeasurePreserving.ae hae
  filter_upwards [hid, h1] with w hw h1w
  refine hw.trans ?_
  change (coordK (G w)).map (coordZ (G w)) = (noiseK (toNoise (G w))).map (noiseZ (toNoise (G w)))
  rw [← h1w, mark_map_toNoisePath]

end Parisi.AuxPath.Proofs
