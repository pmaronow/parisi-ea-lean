module
public import Parisi.GuerraFinite.Statements.Marks

namespace Parisi.GuerraFinite.Proofs

open MeasureTheory

private theorem gfPay_continuous {V : Type} [Fintype V] {r : ℕ} (v : Fin r → ℝ)
    (f : ℝ → ℝ) (x : V → ℝ) (hf : LipschitzWith 1 f) :
    Continuous (Parisi.gfPay v f x) := by
  have hc : Continuous f := hf.continuous
  unfold Parisi.gfPay Parisi.gfWalk
  apply continuous_finsetSum
  intro i _
  apply hc.comp
  apply continuous_const.add
  apply continuous_finsetSum
  intro j _
  exact continuous_const.mul ((continuous_apply i).comp (continuous_apply j))

private theorem continuous_scaled_abs_sum {V : Type} [Fintype V] (c : ℝ) :
    Continuous (fun y : V → ℝ => c * ∑ k, |y k|) :=
  continuous_const.mul (continuous_finsetSum _ fun k _ => continuous_abs.comp (continuous_apply k))

private theorem exp_scaled_abs_sum_le_envelope {V : Type} [Fintype V] (C : ℝ) (hC : 0 ≤ C)
    (y : V → ℝ) :
    Real.exp (C * ∑ k, |y k|) ≤ Parisi.Local.envelope C y := by
  unfold Parisi.Local.envelope
  apply Real.exp_le_exp.mpr
  have hS : 0 ≤ ∑ k, |y k| := Finset.sum_nonneg fun k _ => abs_nonneg _
  exact mul_le_mul_of_nonneg_left (by linarith) hC

private theorem gfPay_abs_le {V : Type} [Fintype V] {r : ℕ} (v : Fin r → ℝ)
    (f : ℝ → ℝ) (x : V → ℝ) (hf : LipschitzWith 1 f) (y : Fin r → V → ℝ) :
    |Parisi.gfPay v f x y| ≤
      (∑ i, |f (x i)|) + ∑ j, Real.sqrt (v j) * ∑ k, |y j k| := by
  unfold Parisi.gfPay
  have step1 : ∀ i, |f (x i + Parisi.gfWalk v y i)| ≤
      |f (x i)| + ∑ j, Real.sqrt (v j) * |y j i| := by
    intro i
    have hw : |Parisi.gfWalk v y i| ≤ ∑ j, Real.sqrt (v j) * |y j i| := by
      unfold Parisi.gfWalk
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      apply Finset.sum_le_sum
      intro j _
      rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    have hl : |f (x i + Parisi.gfWalk v y i) - f (x i)| ≤ |Parisi.gfWalk v y i| := by
      have h0 := hf.dist_le_mul (x i + Parisi.gfWalk v y i) (x i)
      simpa [Real.dist_eq] using h0
    have htri := abs_sub_abs_le_abs_sub (f (x i + Parisi.gfWalk v y i)) (f (x i))
    linarith
  calc |∑ i, f (x i + Parisi.gfWalk v y i)|
      ≤ ∑ i, |f (x i + Parisi.gfWalk v y i)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, (|f (x i)| + ∑ j, Real.sqrt (v j) * |y j i|) :=
        Finset.sum_le_sum fun i _ => step1 i
    _ = (∑ i, |f (x i)|) + ∑ i, ∑ j, Real.sqrt (v j) * |y j i| := by
        rw [Finset.sum_add_distrib]
    _ = (∑ i, |f (x i)|) + ∑ j, ∑ i, Real.sqrt (v j) * |y j i| := by
        rw [Finset.sum_comm]
    _ = (∑ i, |f (x i)|) + ∑ j, Real.sqrt (v j) * ∑ k, |y j k| := by
        congr 1
        apply Finset.sum_congr rfl
        intro j _
        rw [Finset.mul_sum]

public theorem GFPayEnvelope : Parisi.GFPayEnvelopeStatement := by
  unfold Parisi.GFPayEnvelopeStatement
  intro hg V _ r v f x hf
  unfold Parisi.Contracts.GaussianStatement at hg
  obtain ⟨-, hEnvAll, -⟩ := hg
  have hEnv : ∀ C : ℝ, Integrable (Parisi.Local.envelope (I := V) C)
      (Parisi.iid V).toMeasure := fun C => hEnvAll V C
  unfold Parisi.Cascade.MarkEnvelope
  refine ⟨(gfPay_continuous v f x hf).measurable, ∑ i, |f (x i)|,
    fun j y => Real.sqrt (v j) * ∑ k, |y k|, fun j => ⟨?_, ?_, ?_⟩, ?_⟩
  · exact (continuous_scaled_abs_sum (Real.sqrt (v j))).measurable
  · intro y
    exact mul_nonneg (Real.sqrt_nonneg _) (Finset.sum_nonneg fun k _ => abs_nonneg _)
  · have hC : 0 ≤ Real.sqrt (v j) := Real.sqrt_nonneg _
    refine Integrable.mono' (hEnv (Real.sqrt (v j)))
      (Real.continuous_exp.comp (continuous_scaled_abs_sum (Real.sqrt (v j)))).aestronglyMeasurable
      (ae_of_all _ fun y => ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact exp_scaled_abs_sum_le_envelope _ hC y
  · exact gfPay_abs_le v f x hf

end Parisi.GuerraFinite.Proofs
