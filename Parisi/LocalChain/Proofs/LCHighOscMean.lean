module
public import Parisi.LocalChain.Statements.High

namespace Parisi.LocalChain.Proofs

open MeasureTheory
open Parisi Parisi.Spatial

private theorem expect_change_le {d : Dim} {L : Side} (p : Parameters) (i : System)
    (μ : Measure (Config d L)) (hμ : LCHighLaw p i μ) (F : Field d L) (n : ℕ) (B : ℝ)
    (hF : ∀ t x, First n (lcHighChange F t x))
    (hB : ∀ t x σ, lcHighChange F t x σ ≤ B) (t x : Torus d L) :
    expect p i ∅ (lcHighChange F t x) ≤ B := by
  unfold LCHighLaw at hμ
  obtain ⟨hprob, hmom⟩ := hμ
  have : IsProbabilityMeasure μ := hprob
  obtain ⟨hint, _, hexp⟩ := hmom n (lcHighChange F t x) (hF t x)
  rw [hexp]
  have hconst : Integrable (fun _ : Config d L => B) μ := integrable_const B
  calc ∫ σ, lcHighChange F t x σ ∂μ ≤ ∫ _σ, B ∂μ :=
        integral_mono hint hconst (fun σ => hB t x σ)
    _ = B := by rw [integral_const, probReal_univ, one_smul]

private theorem torus_card_pos (d : Dim) (L : Side) :
    (0 : ℝ) < (Fintype.card (Torus d L) : ℝ) := by
  exact_mod_cast Fintype.card_pos_iff.mpr ⟨0⟩

private theorem mean_change_le {d : Dim} {L : Side} (p : Parameters) (i : System)
    (μ : Measure (Config d L)) (hμ : LCHighLaw p i μ) (F : Field d L) (n : ℕ) (B : ℝ)
    (hF : ∀ t x, First n (lcHighChange F t x))
    (hB : ∀ t x σ, lcHighChange F t x σ ≤ B) (t : Torus d L) :
    mean (fun x => expect p i ∅ (lcHighChange F t x)) ≤ B := by
  have hc := torus_card_pos d L
  have hsum : ∑ x, expect p i ∅ (lcHighChange F t x) ≤ ∑ _x : Torus d L, B :=
    Finset.sum_le_sum (fun x _ => expect_change_le p i μ hμ F n B hF hB t x)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
  unfold mean
  rw [div_le_iff₀ hc]
  exact hsum.trans_eq (mul_comm _ _)

public theorem LCHighOscMean : Parisi.LCHighOscMeanStatement := by
  intro d L p i μ hμ F n B hF hB
  unfold osc
  apply Finset.sup'_le
  intro t _
  exact mean_change_le p i μ hμ F n B hF hB t

end Parisi.LocalChain.Proofs

public theorem Parisi.LCHighOscMean : Parisi.LCHighOscMeanStatement :=
  Parisi.LocalChain.Proofs.LCHighOscMean
