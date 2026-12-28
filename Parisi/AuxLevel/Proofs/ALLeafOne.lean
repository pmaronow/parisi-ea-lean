module
public import Parisi.AuxLevel.Statements.Scale

namespace Parisi.AuxLevel.Proofs

open MeasureTheory Parisi Parisi.Spatial Parisi.Cascade

private lemma leaf_partition_pos (p : Parameters) (d : Dim) (L : Side) (env : Env d L)
    (h : ∀ σ : Spin (Torus d L),
      Integrable (fun α => Real.exp (twist (fun _ => (1 : ℝ)) (leafField env.2 α) σ))
        env.2.1.toMeasure ∧ 0 < extra (fun _ => (1 : ℝ)) env.2 σ) :
    0 < ∫ α, partition (leafExponent p 1 env α) ∂env.2.1.toMeasure := by
  have hfn : ∀ σ : Spin (Torus d L),
      (fun α => Real.exp (leafExponent p 1 env α σ)) = fun α =>
        Real.exp (profileEnergy p (torusK d L) env.1 σ) *
          Real.exp (twist (fun _ => (1 : ℝ)) (leafField env.2 α) σ) := by
    intro σ
    funext α
    unfold leafExponent
    rw [Real.exp_add]
  have hint : ∀ σ : Spin (Torus d L),
      Integrable (fun α => Real.exp (leafExponent p 1 env α σ)) env.2.1.toMeasure := by
    intro σ
    rw [hfn σ]
    exact (h σ).1.const_mul _
  have hkey : ∀ σ : Spin (Torus d L),
      ∫ α, Real.exp (leafExponent p 1 env α σ) ∂env.2.1.toMeasure =
        Real.exp (profileEnergy p (torusK d L) env.1 σ) *
          extra (fun _ => (1 : ℝ)) env.2 σ := by
    intro σ
    rw [hfn σ, integral_const_mul]
    rfl
  have hsum : ∫ α, partition (leafExponent p 1 env α) ∂env.2.1.toMeasure =
      ∑ σ, ∫ α, Real.exp (leafExponent p 1 env α σ) ∂env.2.1.toMeasure := by
    simp only [partition]
    exact integral_finsetSum _ fun σ _ => hint σ
  rw [hsum]
  exact Finset.sum_pos
    (fun σ _ => by
      rw [hkey σ]
      exact mul_pos (Real.exp_pos _) (h σ).2)
    Finset.univ_nonempty

public theorem ALLeafOne : Parisi.ALLeafOneStatement := by
  unfold Parisi.ALLeafOneStatement
  intro p d L hA
  obtain ⟨-, -, -, -, h5, -, -, -⟩ := hA
  have hyp := h5 (fun _ => (1 : ℝ))
  have : IsProbabilityMeasure (treeLaw d L) := by
    unfold treeLaw markedLaw
    infer_instance
  have : IsProbabilityMeasure (ambient d L) := by
    unfold ambient
    infer_instance
  have hq : Measure.QuasiMeasurePreserving (Prod.snd : Env d L → Tree d L)
      (ambient d L) (treeLaw d L) := by
    unfold ambient
    exact Measure.quasiMeasurePreserving_snd
  have hgood := hq.ae hyp
  have hpos : ∀ᵐ env ∂ambient d L,
      0 < ∫ α, partition (leafExponent p 1 env α) ∂env.2.1.toMeasure := by
    filter_upwards [hgood] with env henv
    exact leaf_partition_pos p d L env henv
  have hae : (fun env : Env d L =>
      (∫ α, ∑ σ, Real.exp (leafExponent p 1 env α σ) * (1 : ℝ) ∂env.2.1.toMeasure) /
        (∫ α, partition (leafExponent p 1 env α) ∂env.2.1.toMeasure)) =ᵐ[ambient d L]
      fun _ => (1 : ℝ) := by
    filter_upwards [hpos] with env henv
    show (∫ α, ∑ σ, Real.exp (leafExponent p 1 env α σ) * (1 : ℝ) ∂env.2.1.toMeasure) /
        (∫ α, partition (leafExponent p 1 env α) ∂env.2.1.toMeasure) = 1
    have hN : (∫ α, ∑ σ, Real.exp (leafExponent p 1 env α σ) * (1 : ℝ) ∂env.2.1.toMeasure) =
        ∫ α, partition (leafExponent p 1 env α) ∂env.2.1.toMeasure := by
      simp only [partition, mul_one]
    rw [hN, div_self henv.ne']
  unfold leafMean
  exact (integral_congr_ae hae).trans (by simp)

end Parisi.AuxLevel.Proofs
