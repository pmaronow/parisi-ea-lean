module
public import Parisi.PinCoefficients.Statements.Integration

namespace Parisi.PinCoefficients.Proofs

open MeasureTheory
open scoped Classical
open Parisi Parisi.Spatial Parisi.PC

private lemma major_eq_sum {d : Dim} {L : Side} (p : Parameters) (i : System)
    (B : Finset (Torus d L)) (W : Noise (Torus d L) → ℝ) (k : ℕ) (e : Env d L) :
    major p i B W k e = ∑ A ∈ B.powerset,
      likelihood p B e.1 * |W e.1| * |numerator p i B (fun _ => 1) e A| ^ k := by
  unfold major capN
  rw [Finset.mul_sum]

public theorem PCSumMajor : Parisi.PCSumMajorStatement := by
  unfold Parisi.PCSumMajorStatement Parisi.PCMajorStatement
  intro hword p d L B W hW i k hk

  have hA : ∀ A ∈ B.powerset,
      Integrable (fun e : Env d L =>
        likelihood p B e.1 * |W e.1| * |numerator p i B (fun _ => 1) e A| ^ k)
        (ambient d L) ∧
      (∫ e, likelihood p B e.1 * |W e.1| * |numerator p i B (fun _ => 1) e A| ^ k
          ∂ambient d L) ≤ fourth W * Real.exp (4 * p.t * (k:ℝ)^2 * B.card) := by
    intro A hAm
    exact hword p d L B W hW i k hk A (Finset.mem_powerset.mp hAm)
  have hfun : major p i B W k = fun e => ∑ A ∈ B.powerset,
      likelihood p B e.1 * |W e.1| * |numerator p i B (fun _ => 1) e A| ^ k :=
    funext (major_eq_sum p i B W k)
  have hint : Integrable (fun e : Env d L => ∑ A ∈ B.powerset,
      likelihood p B e.1 * |W e.1| * |numerator p i B (fun _ => 1) e A| ^ k)
      (ambient d L) :=
    integrable_finsetSum B.powerset (fun A hAm => (hA A hAm).1)
  have hsum : (∫ e, major p i B W k e ∂ambient d L) = ∑ A ∈ B.powerset,
      ∫ e, likelihood p B e.1 * |W e.1| * |numerator p i B (fun _ => 1) e A| ^ k
        ∂ambient d L := by
    rw [hfun]
    exact integral_finsetSum B.powerset (fun A hAm => (hA A hAm).1)
  have hle : ∑ A ∈ B.powerset,
      (∫ e, likelihood p B e.1 * |W e.1| * |numerator p i B (fun _ => 1) e A| ^ k
        ∂ambient d L) ≤ ∑ _A ∈ B.powerset,
          fourth W * Real.exp (4 * p.t * (k:ℝ)^2 * B.card) :=
    Finset.sum_le_sum fun A hAm => (hA A hAm).2
  rw [Finset.sum_const, Finset.card_powerset, nsmul_eq_mul] at hle
  refine ⟨?_, ?_⟩
  · rw [hfun]
    exact hint
  · rw [hsum]
    refine le_trans hle (le_of_eq ?_)
    unfold sumCost
    push_cast
    ring

end Parisi.PinCoefficients.Proofs
