module
public import Parisi.AuxPath.Statements.IPMark

namespace Parisi.AuxPath.Proofs

open MeasureTheory ProbabilityTheory OAI.IsingPerceptron
open Parisi Parisi.Spatial Parisi.AuxPath.IP

private lemma coordLaw_isProbability (d : Dim) (L : Side) :
    IsProbabilityMeasure (coordLaw d L) := by
  unfold coordLaw
  infer_instance

private lemma noiseLaw_isProbability (d : Dim) (L : Side) :
    IsProbabilityMeasure (noiseLaw d L) := by
  unfold noiseLaw
  infer_instance

private lemma toNoisePath_uncurry_measurable (d : Dim) (L : Side) :
    Measurable (Function.uncurry (fun (p : Coord d L) (v : LabeledLeaf (depth d)) =>
      toNoisePath p v)) := by
  apply measurable_from_prod_countable_left
  intro v
  exact (measurable_labeledNoiseLeaf (Vec d L) (depth d) v).comp (by fun_prop)

private lemma coordZ_eq_noiseLeafMark (d : Dim) (L : Side) (H : Energy d L) (s : ℝ)
    (F : TestFn d L) (p : Coord d L) (a : LabeledLeaf (depth d)) :
    terminalTest H s F (coordZ p a) =
      terminalTest H s F (noiseLeafMark (depth d) (toNoisePath p a)) := by
  have h : coordZ p a = noiseLeafMark (depth d) (toNoisePath p a) := by
    funext i
    exact (noiseLeafMark_labeled (depth d) p.1 p.2 a i).symm
  rw [h]

public theorem auxPathIPDonorMark : Parisi.auxPathIPDonorMarkStatement := by
  unfold Parisi.auxPathIPDonorMarkStatement
  intro hp ht d L H s F hF hb hm
  unfold normalizedMult at hm
  obtain ⟨hc, hu, hpos, hmass⟩ := hm
  unfold Parisi.auxPathIPTestStatement at ht
  obtain ⟨-, -, -, hTm, hTb, -⟩ := ht d L H s F hF
  have := coordLaw_isProbability d L
  have := noiseLaw_isProbability d L
  have hrep := labeled_weighted_marked_replica_law (A := Vec d L) (S := Vec d L)
    (depth d) (ipExponent d) hb (fun _ => iid (Torus d L)) hc hu hpos hmass 0
  have hk : Measurable (fun p : Coord d L =>
      normalizeMass ((coordK p).withDensity (leftWeight H s p))) :=
    measurable_labeledWeightedLeafLaw (depth d) hc hu 0
  have hl : Measurable (fun q : NoiseEnv d L =>
      normalizeMass ((noiseK q).withDensity (rightWeight H s q))) :=
    measurable_noiseTiltedLeafLaw (depth d) hc hu 0
  have hg : Measurable (fun v : NoisePath d L => terminalTest H s F (noiseLeafMark (depth d) v)) :=
    hTm.comp (Measurable.of_eval (measurable_noiseLeafMark (depth d)))
  have hkey := hp (Coord d L) (LabeledLeaf (depth d)) (NoiseEnv d L) (NoisePath d L)
    (coordLaw d L) (noiseLaw d L)
    (fun p => normalizeMass ((coordK p).withDensity (leftWeight H s p)))
    (fun q => normalizeMass ((noiseK q).withDensity (rightWeight H s q)))
    hk hl (fun p v => toNoisePath p v) (toNoisePath_uncurry_measurable d L) hrep
    (fun v => terminalTest H s F (noiseLeafMark (depth d) v)) hg (fun v => hTb _)
  unfold Parisi.AuxPath.IP.retained
  refine Eq.trans ?_ hkey
  congr 1
  funext p
  congr 1
  funext a
  exact coordZ_eq_noiseLeafMark d L H s F p a

end Parisi.AuxPath.Proofs
