module
public import Parisi.ComparisonRecursion.Statements.Orders

namespace Parisi.ComparisonRecursion.Proofs

open Parisi.Spatial

private lemma applyChain_conv_zero {d : Dim} {L : Side} (s : Torus d L) (f : Field d L)
    (σ : Config d L) :
    applyChain [Factor.conv s] f σ 0 = ∑ y, convolve s false 0 y * f σ y := by
  simp [applyChain, matrix, act, mul, identity, factorValue]

private lemma convolve_shift {d : Dim} {L : Side} (hT : Parisi.CRTranslationStatement)
    (hG : Parisi.Contracts.GeometryStatement) (s b y : Torus d L) :
    convolve s false b y = convolve s false 0 (y - b) := by
  have h := hT hG d L s 0 (y - b) b
  rw [zero_add, sub_add_cancel] at h
  exact h

private lemma sum_shift {d : Dim} {L : Side} (K φ : Torus d L → ℝ) (b : Torus d L) :
    ∑ y, K y * φ (y + b) = ∑ y, K (y - b) * φ y := by
  have h := Equiv.sum_comp (Equiv.addRight b) (fun y => K (y - b) * φ y)
  simpa using h

public theorem CRConv : Parisi.CRConvStatement := by
  unfold Parisi.CRConvStatement
  intro hT hG d L s b a a' ψ hψ σ
  rw [applyChain_conv_zero]
  have hsh : ∀ y : Torus d L, convolve s false b y = convolve s false 0 (y - b) :=
    fun y => convolve_shift hT hG s b y
  have key : ∑ y, convolve s false 0 y * phiDiff s a a' σ (y + b) =
      ∑ y, convolve s false 0 (y - b) * phiDiff s a a' σ y :=
    sum_shift (fun y => convolve s false 0 y) (phiDiff s a a' σ) b
  simp only [hψ, act, hsh]
  rw [Finset.mul_sum, ← key]
  exact Finset.sum_congr rfl fun y _ => by ring

end Parisi.ComparisonRecursion.Proofs
