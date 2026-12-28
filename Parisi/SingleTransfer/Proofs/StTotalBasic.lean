module
public import Parisi.SingleTransfer.Statements.Orbit

namespace Parisi.SingleTransfer.Proofs

open Parisi Parisi.ST Parisi.Local

variable {d : Dim} {L : Side}

private theorem shiftW_gaugeNoise
    (hf : ∀ (a : Torus d L) (σ : X d L) (i : Col d L),
      feature (shiftX a σ) i = feature σ (shiftCol a i))
    (a : Torus d L) (τ : X d L) (w : W d L) :
    shiftW a (gaugeNoise τ w) = gaugeNoise (shiftX a τ) (shiftW a w) := by
  funext i
  simp only [shiftW, gaugeNoise, Function.comp_apply]
  rw [hf a τ i]

private theorem shiftX_spinProduct (a : Torus d L) (τ σ : X d L) :
    shiftX a (spinProduct τ σ) = spinProduct (shiftX a τ) (shiftX a σ) :=
  rfl

private theorem measurable_shiftW (a : Torus d L) :
    Measurable (shiftW a : W d L → W d L) :=
  Measurable.of_eval fun i => measurable_pi_apply (shiftCol a i)

private theorem abs_sum_le_card (g : Torus d L → ℝ) (B : ℝ) (hg : ∀ a, |g a| ≤ B) :
    |∑ a, g a| ≤ (Fintype.card (Torus d L) : ℝ) * B := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ a, |g a| ≤ ∑ _a : Torus d L, B := Finset.sum_le_sum fun a _ => hg a
    _ = (Fintype.card (Torus d L) : ℝ) * B := by simp

private theorem total_bdd {f : Obs d L} (hb : Bdd f) : Bdd (total f) := by
  unfold Bdd at hb ⊢
  obtain ⟨B, hB⟩ := hb
  refine ⟨(Fintype.card (Torus d L) : ℝ) * B, fun w σ => ?_⟩
  exact abs_sum_le_card (fun a => translated f a w σ) B fun a => hB (shiftW a w) (shiftX a σ)

private theorem total_gauge
    (hf : ∀ (a : Torus d L) (σ : X d L) (i : Col d L),
      feature (shiftX a σ) i = feature σ (shiftCol a i))
    {f : Obs d L} (hg : GaugeInv f) : GaugeInv (total f) := by
  unfold GaugeInv at hg ⊢
  intro τ w σ
  simp only [total, translated]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [shiftW_gaugeNoise hf a τ w, shiftX_spinProduct]
  exact hg (shiftX a τ) (shiftW a w) (shiftX a σ)

private theorem totalB_noisyBound
    (hf : ∀ (a : Torus d L) (σ : X d L) (i : Col d L),
      feature (shiftX a σ) i = feature σ (shiftCol a i))
    (Z : Finset (Col d L)) {b : W d L → ℝ} (hb : NoisyBound b) :
    NoisyBound (totalB Z b) := by
  unfold NoisyBound at hb ⊢
  obtain ⟨hbm, ⟨B, hB⟩, hgb⟩ := hb
  refine ⟨?_, ⟨(Z.card : ℝ) * ((Fintype.card (Torus d L) : ℝ) * B), fun w => ?_⟩, ?_⟩
  · unfold totalB
    exact (Finset.measurable_sum _ fun a _ => hbm.comp (measurable_shiftW a)).const_mul _
  · unfold totalB
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg Z.card : (0 : ℝ) ≤ Z.card)]
    exact mul_le_mul_of_nonneg_left
      (abs_sum_le_card (fun a => b (shiftW a w)) B fun a => hB _) (Nat.cast_nonneg _)
  · intro τ w
    have hsum : ∑ a : Torus d L, b (shiftW a (gaugeNoise τ w)) =
        ∑ a : Torus d L, b (shiftW a w) :=
      Finset.sum_congr rfl fun a _ => by
        rw [shiftW_gaugeNoise hf a τ w]
        exact hgb (shiftX a τ) (shiftW a w)
    unfold totalB
    rw [hsum]

public theorem StTotalBasic : Parisi.StTotalBasicStatement := by
  unfold Parisi.StTotalBasicStatement
  intro d L Z f b hf hbdd hg hb
  exact ⟨total_bdd hbdd, total_gauge hf hg, totalB_noisyBound hf Z hb⟩

end Parisi.SingleTransfer.Proofs
