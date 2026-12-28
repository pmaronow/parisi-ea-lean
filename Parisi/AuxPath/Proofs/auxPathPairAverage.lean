module
public import Parisi.AuxPath.Statements.Aggregate

namespace Parisi.AuxPath.Proofs

open MeasureTheory Parisi Parisi.Spatial Parisi.AuxPath

private lemma auxPP_abs_sign (s : Bool) : |sign s| = 1 := by
  cases s <;> simp [sign]

private lemma auxPP_abs_pair {d : Dim} {L : Side} (x y : Torus d L) (σ : Cube d L) :
    |pair x y σ| ≤ 1 := by
  simp [pair, site, abs_mul, auxPP_abs_sign]

private lemma auxPP_abs_mul_le_one {a b : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) :
    |a * b| ≤ 1 := by
  rw [abs_mul]
  nlinarith [abs_nonneg a, abs_nonneg b]

private lemma auxPP_testOK {d : Dim} {L : Side}
    (G : Noise (Torus d L) → Spatial.Path d L → ℝ) (B : Cube d L → ℝ)
    (hG : Measurable (Function.uncurry G))
    (hGb : ∀ (ω : Noise (Torus d L)) (w : Spatial.Path d L), |G ω w| ≤ 1)
    (hB : ∀ σ : Cube d L, |B σ| ≤ 1) :
    testOK (d := d) (L := L) (fun ω w σ => G ω w * B σ) 1 := by
  refine ⟨zero_le_one, ?_, fun ω w σ => auxPP_abs_mul_le_one (hGb ω w) (hB σ)⟩
  have h1 : Measurable (fun q : Noise (Torus d L) × Spatial.Path d L × Cube d L =>
      Function.uncurry G (q.1, q.2.1)) :=
    hG.comp (measurable_fst.prodMk measurable_snd.fst)
  have h2 : Measurable (fun q : Noise (Torus d L) × Spatial.Path d L × Cube d L =>
      B q.2.2) :=
    (measurable_of_countable B).comp measurable_snd.snd
  exact h1.mul h2

private lemma auxPP_noise {d : Dim} {L : Side} :
    Measurable (fun z : Inputs d L → ℝ => noisePart z) :=
  Measurable.of_eval (fun i => measurable_pi_apply (Sum.inl i))

private lemma auxPP_path {d : Dim} {L : Side} :
    Measurable (fun z : Inputs d L → ℝ => pathPart z) :=
  Measurable.of_eval (fun i =>
    Measurable.of_eval (fun x => measurable_pi_apply (Sum.inr (i, x))))

private lemma auxPP_pathComp {d : Dim} {L : Side}
    (G : Noise (Torus d L) → Spatial.Path d L → ℝ)
    (hG : Measurable (Function.uncurry G)) :
    Measurable (fun z : Inputs d L → ℝ => G (noisePart z) (pathPart z)) :=
  hG.comp (auxPP_noise.prodMk auxPP_path)

public theorem auxPathPairAverage : Parisi.auxPathPairAverageStatement := by
  unfold Parisi.auxPathPairAverageStatement
  intro hAvg hJoint p d L hAn hCtrl hIDs x y k hk
  obtain ⟨hm, hb⟩ := hJoint p d L hCtrl (pair x y) (fun σ => auxPP_abs_pair x y σ) k hk
  have hTest := auxPP_testOK
    (fun ω w => prefixMean (profileEnergy p (torusK d L) ω) (pair x y) k w)
    (pair x y) hm hb (fun σ => auxPP_abs_pair x y σ)
  have hAv := (hAvg p d L hAn 1).2 _ 1 hTest

  have hIns : inserted p x y k = fun z σ =>
      prefixMean (profileEnergy p (torusK d L) (noisePart z)) (pair x y) k (pathPart z)
        * pair x y σ := by
    funext z σ
    unfold inserted
    rw [(hIDs k hk z).2.1 x y]
  have hmZ := auxPP_pathComp
    (fun ω w => prefixMean (profileEnergy p (torusK d L) ω) (pair x y) k w) hm
  unfold pairAverage
  dsimp only
  rw [hIns]
  refine ⟨⟨fun σ => hmZ.mul_const (pair x y σ), 1, fun z σ => ?_⟩, ?_, ?_⟩
  · exact auxPP_abs_mul_le_one (hb (noisePart z) (pathPart z)) (auxPP_abs_pair x y σ)
  · exact hAv.1
  · exact hAv.2

end Parisi.AuxPath.Proofs
