module
public import Parisi.AuxLevel.Statements.Regularity
public import Mathlib.Analysis.Calculus.FDeriv.Measurable

namespace Parisi.AuxLevel.Proofs

open Parisi Parisi.Spatial

private lemma alPair_continuous_noisePart (d : Dim) (L : Side) :
    Continuous (fun z : Inputs d L → ℝ => noisePart z) := by
  unfold noisePart
  exact continuous_pi fun i => continuous_apply (Sum.inl i)

private lemma alPair_continuous_profileEnergy (p : Parameters) (d : Dim) (L : Side)
    (σ : Spin (Torus d L)) :
    Continuous (fun ω : Noise (Torus d L) => profileEnergy p (torusK d L) ω σ) := by
  unfold profileEnergy amplitudeEnergy
  fun_prop

private lemma alPair_continuous_pathAt (d : Dim) (L : Side) (k : ℕ) :
    Continuous (fun z : Inputs d L → ℝ => pathAt (pathPart z) k) := by
  unfold pathAt pathPart
  refine continuous_pi fun x => ?_
  refine continuous_const.mul ?_
  refine continuous_finsetSum _ fun i _ => ?_
  split_ifs
  · exact continuous_apply (Sum.inr (i, x))
  · exact continuous_const

private lemma alPair_continuous_family (p : Parameters) (d : Dim) (L : Side)
    (hc : alContinuous d L) (k : ℕ) (i j : Torus d L) :
    Continuous (fun q : ALInput d L × ℝ =>
      backward (fun σ => profileEnergy p (torusK d L) (noisePart q.1) σ +
        q.2 * Parisi.sign (σ i) * Parisi.sign (σ j)) 1 (depth d - k)
        (pathAt (pathPart q.1) k)) := by
  have hn : depth d - k ≤ depth d := Nat.sub_le _ _
  have hH : Continuous (fun q : ALInput d L × ℝ =>
      (fun σ : Spin (Torus d L) => profileEnergy p (torusK d L) (noisePart q.1) σ +
        q.2 * Parisi.sign (σ i) * Parisi.sign (σ j))) := by
    refine continuous_pi fun σ => ?_
    have h1 : Continuous (fun q : ALInput d L × ℝ =>
        profileEnergy p (torusK d L) (noisePart q.1) σ) :=
      (alPair_continuous_profileEnergy p d L σ).comp
        ((alPair_continuous_noisePart d L).comp continuous_fst)
    exact h1.add ((continuous_snd.mul continuous_const).mul continuous_const)
  have hX : Continuous (fun q : ALInput d L × ℝ => pathAt (pathPart q.1) k) :=
    (alPair_continuous_pathAt d L k).comp continuous_fst
  exact (hc (depth d - k) hn).comp (hH.prodMk hX)

public theorem ALPairMeas : Parisi.ALPairMeasStatement := by
  intro p d L hc k _hk i j
  have hF := alPair_continuous_family p d L hc k i j
  have hmeas : Measurable (fun q : ALInput d L × ℝ =>
      deriv (fun h : ℝ => backward (fun σ => profileEnergy p (torusK d L) (noisePart q.1) σ +
        h * Parisi.sign (σ i) * Parisi.sign (σ j)) 1 (depth d - k)
        (pathAt (pathPart q.1) k)) q.2) :=
    measurable_deriv_with_param (𝕜 := ℝ)
      (f := fun (z : ALInput d L) (h : ℝ) =>
        backward (fun σ => profileEnergy p (torusK d L) (noisePart z) σ +
          h * Parisi.sign (σ i) * Parisi.sign (σ j)) 1 (depth d - k)
          (pathAt (pathPart z) k))
      hF
  have hz : Measurable (fun z : ALInput d L => (z, (0 : ℝ))) :=
    measurable_id.prodMk measurable_const
  have key := hmeas.comp hz
  show Measurable (fun z : ALInput d L => deriv (fun h : ℝ =>
    backward (fun σ => profileEnergy p (torusK d L) (noisePart z) σ +
      h * Parisi.sign (σ i) * Parisi.sign (σ j)) 1 (depth d - k)
      (pathAt (pathPart z) k)) 0)
  exact key

end Parisi.AuxLevel.Proofs
