module
public import Parisi.SingleTransfer.Statements.Basic

namespace Parisi.SingleTransfer.Proofs

open MeasureTheory Parisi.Spatial

private lemma leafMean_div_const (p : Parameters) (s c : ℝ) {d : Dim} {L : Side}
    (F : Noise (Torus d L) → Path d L → Spin (Torus d L) → ℝ) :
    leafMean p s (fun w z σ => F w z σ / c) = leafMean p s F / c := by
  unfold leafMean
  rw [← integral_div]
  congr 1
  funext env
  simp only [← mul_div_assoc, ← Finset.sum_div, integral_div]
  ring

private lemma pathMean_div_const (p : Parameters) (s c : ℝ) {d : Dim} {L : Side}
    (F : (Inputs d L → ℝ) → Spin (Torus d L) → ℝ) :
    pathMean p s (fun z σ => F z σ / c) = pathMean p s F / c := by
  unfold pathMean
  rw [← integral_div]
  congr 1
  funext z
  simp only [← mul_div_assoc, ← Finset.sum_div]

public theorem StBoundedPath : Parisi.StBoundedPathStatement := by
  intro p d L hp s hs F hF hbd
  obtain ⟨B, hB⟩ := hbd
  obtain ⟨c, hc, hcB⟩ : ∃ c : ℝ, 0 < c ∧ B ≤ c :=
    ⟨1 + |B|, by positivity, by linarith [le_abs_self B]⟩
  have hcne : c ≠ 0 := hc.ne'
  have hmeas : Measurable
      (fun w : Noise (Torus d L) × Path d L × Spin (Torus d L) => F w.1 w.2.1 w.2.2 / c) :=
    hF.div_const c
  have hbound : ∀ (w : Noise (Torus d L)) (z : Path d L) (σ : Spin (Torus d L)),
      |F w z σ / c| ≤ 1 := by
    intro w z σ
    rw [abs_div, abs_of_pos hc, div_le_one hc]
    have h1 := hB w z σ
    linarith
  have hkey : leafMean p s (fun w z σ => F w z σ / c) =
      pathMean p s (fun z σ => F (noisePart z) (pathPart z) σ / c) :=
    (hp.1 s hs).1 (fun w z σ => F w z σ / c) hmeas hbound
  have hA : leafMean p s (fun w z σ => F w z σ / c) = leafMean p s F / c :=
    leafMean_div_const p s c F
  have hP : pathMean p s (fun z σ => F (noisePart z) (pathPart z) σ / c) =
      pathMean p s (fun z σ => F (noisePart z) (pathPart z) σ) / c :=
    pathMean_div_const p s c (fun z σ => F (noisePart z) (pathPart z) σ)
  rw [hA, hP] at hkey
  exact (div_left_inj' hcne).mp hkey

end Parisi.SingleTransfer.Proofs
