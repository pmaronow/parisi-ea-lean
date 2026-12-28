module
public import Parisi.PinCoefficients.Statements.Integration

namespace Parisi.PinCoefficients.Proofs

open MeasureTheory Spatial
open scoped Classical
open Parisi.PC

private theorem cap_split (p : Parameters) (d : Dim) (L : Side) (B : Finset (Torus d L))
    (G : Env d L → ℝ) (k : ℕ) (hW : Parisi.PCFieldWordStatement)
    (hF : Parisi.PCFieldIntegralStatement) (hG : regular p B G)
    (hint : Integrable G (ambient d L)) (hnn : ∀ e, 0 ≤ G e) :
    Integrable (fun e => G e * capH p B k e) (ambient d L) ∧
      (∫ e, G e * capH p B k e ∂ambient d L) ≤
        (2:ℝ) ^ B.card * Real.exp (2 * p.γ * (k:ℝ)^2 * B.card) * ∫ e, G e ∂ambient d L := by
  have hterm : ∀ A : Finset (Torus d L),
      Integrable (fun e => G e * (∏ x : B, if x.val ∈ A then field p B e x else 1) ^ k)
        (ambient d L) ∧
      (∫ e, G e * (∏ x : B, if x.val ∈ A then field p B e x else 1) ^ k ∂ambient d L) ≤
        (∫ e, G e ∂ambient d L) * Real.exp (2 * p.γ * (k:ℝ)^2 * B.card) :=
    fun A => hW hF p d L B G hG hint hnn k A
  have hfun : (fun e => G e * capH p B k e) =
      fun e => ∑ A ∈ B.powerset, G e * (∏ x : B, if x.val ∈ A then field p B e x else 1) ^ k := by
    funext e
    unfold capH
    rw [Finset.mul_sum]
  rw [hfun]
  have hint' : ∀ A ∈ B.powerset,
      Integrable (fun e => G e * (∏ x : B, if x.val ∈ A then field p B e x else 1) ^ k)
        (ambient d L) :=
    fun A _ => (hterm A).1
  refine ⟨integrable_finsetSum _ hint', ?_⟩
  rw [MeasureTheory.integral_finsetSum _ hint']
  have hsum : ∑ A ∈ B.powerset,
      (∫ e, G e * (∏ x : B, if x.val ∈ A then field p B e x else 1) ^ k ∂ambient d L) ≤
      ∑ A ∈ B.powerset, (∫ e, G e ∂ambient d L) * Real.exp (2 * p.γ * (k:ℝ)^2 * B.card) :=
    Finset.sum_le_sum fun A _ => (hterm A).2
  have hc : ∑ A ∈ B.powerset, (∫ e, G e ∂ambient d L) * Real.exp (2 * p.γ * (k:ℝ)^2 * B.card) =
      (2:ℝ) ^ B.card * Real.exp (2 * p.γ * (k:ℝ)^2 * B.card) * ∫ e, G e ∂ambient d L := by
    rw [Finset.sum_const, Finset.card_powerset, nsmul_eq_mul]
    push_cast
    ring
  exact hsum.trans_eq hc

public theorem PCSumField : Parisi.PCSumFieldStatement := by
  intro hW hF hM hreg p d L B W hWok i k _hk
  obtain ⟨hGint, hGbound⟩ := hM p d L B W hWok i k _hk
  obtain ⟨hGreg, hGnn⟩ := hreg p d L B W hWok i k
  obtain ⟨hcap, hle⟩ :=
    cap_split p d L B (major p i B W k) k hW hF hGreg hGint hGnn
  show Integrable (fun e => major p i B W k e * capH p B k e) (ambient d L) ∧
      (∫ e, major p i B W k e * capH p B k e ∂ambient d L) ≤
        fourth W * capCost p B.card k
  refine ⟨hcap, ?_⟩
  have hpos : (0:ℝ) ≤ (2:ℝ) ^ B.card * Real.exp (2 * p.γ * (k:ℝ)^2 * B.card) := by
    positivity
  calc (∫ e, major p i B W k e * capH p B k e ∂ambient d L)
      ≤ (2:ℝ) ^ B.card * Real.exp (2 * p.γ * (k:ℝ)^2 * B.card) *
          ∫ e, major p i B W k e ∂ambient d L := hle
    _ ≤ (2:ℝ) ^ B.card * Real.exp (2 * p.γ * (k:ℝ)^2 * B.card) *
          (fourth W * sumCost p B.card k) := mul_le_mul_of_nonneg_left hGbound hpos
    _ = fourth W * capCost p B.card k := by
          unfold capCost
          ring

end Parisi.PinCoefficients.Proofs
