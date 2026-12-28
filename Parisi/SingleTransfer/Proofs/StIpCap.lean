module
public import Parisi.SingleTransfer.Statements.Interpolation

namespace Parisi.SingleTransfer.Proofs

open MeasureTheory

private lemma integrable_mul_min {α : Type} [MeasurableSpace α] {μ : Measure α}
    {w q : α → ℝ} (n : ℝ) (hw : ∀ x, 0 ≤ w x)
    (hwq : Integrable (fun x => w x * q x) μ) (hw1 : Integrable w μ) :
    Integrable (fun x => w x * min (q x) n) μ := by
  refine (hwq.inf (hw1.mul_const n)).congr (Filter.Eventually.of_forall fun x => ?_)
  exact (mul_min_of_nonneg (q x) n (hw x)).symm

public theorem StIpCap : Parisi.StIpCapStatement := by
  unfold Parisi.StIpCapStatement
  intro p d L s hbt F m A hF hint hmean n
  obtain ⟨hw, hT⟩ := hbt
  have hcapM : Measurable (Parisi.ST.Ip.cap F m n) :=
    ((hF.sub_const m).pow_const 2).min measurable_const
  have hcapB : Parisi.ST.Ip.bounded (Parisi.ST.Ip.cap F m n) := by
    refine ⟨(n : ℝ), fun x => ?_⟩
    have h0 : 0 ≤ min ((F x - m) ^ 2) (n : ℝ) := le_min (sq_nonneg _) (Nat.cast_nonneg n)
    show |min ((F x - m) ^ 2) (n : ℝ)| ≤ (n : ℝ)
    rw [abs_le]
    exact ⟨by linarith, min_le_right _ _⟩
  obtain ⟨hTint, heq⟩ := hT (Parisi.ST.Ip.cap F m n) hcapM hcapB
  refine ⟨hTint, ?_⟩
  rw [heq]
  unfold Parisi.Spatial.pathMean at hmean ⊢
  refine le_trans (integral_mono ?_ ?_ (fun z => ?_)) hmean
  · refine integrable_finsetSum Finset.univ fun σ _ => ?_
    exact integrable_mul_min (w := fun z => Real.exp (Parisi.Spatial.pathLog p s z σ))
      (q := fun z => (Parisi.ST.Ip.readPath F z σ - m) ^ 2) (n : ℝ)
      (fun z => Real.exp_nonneg _) (hint σ) (hw σ)
  · exact integrable_finsetSum Finset.univ fun σ _ => hint σ
  · exact Finset.sum_le_sum fun σ _ =>
      mul_le_mul_of_nonneg_left (min_le_left _ _) (Real.exp_nonneg _)

end Parisi.SingleTransfer.Proofs
