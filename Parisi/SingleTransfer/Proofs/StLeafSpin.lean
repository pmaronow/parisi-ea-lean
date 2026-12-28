module
public import Parisi.SingleTransfer.Statements.Endpoints

namespace Parisi.SingleTransfer.Proofs

open MeasureTheory Parisi Parisi.Spatial Parisi.ST

private theorem stLeaf_integral (p : Parameters) (s : ℝ) {d : Dim} {L : Side}
    (env : Env d L) (c : Spin (Torus d L) → ℝ)
    (h : ∀ σ, Integrable (fun α => Real.exp (twist (fun _ => s) (leafField env.2 α) σ))
      env.2.1.toMeasure) :
    ∫ α, ∑ σ, Real.exp (leafExponent p s env α σ) * c σ ∂env.2.1.toMeasure =
      ∑ σ, Real.exp (profileEnergy p (torusK d L) env.1 σ) * c σ *
        extra (fun _ => s) env.2 σ := by
  have hpt : ∀ α, ∑ σ, Real.exp (leafExponent p s env α σ) * c σ =
      ∑ σ, (Real.exp (profileEnergy p (torusK d L) env.1 σ) * c σ) *
        Real.exp (twist (fun _ => s) (leafField env.2 α) σ) := by
    intro α
    refine Finset.sum_congr rfl fun σ _ => ?_
    unfold leafExponent
    rw [Real.exp_add]
    ring
  simp_rw [hpt]
  rw [integral_finsetSum]
  · refine Finset.sum_congr rfl fun σ _ => ?_
    rw [integral_const_mul]
    rfl
  · intro σ _
    exact (h σ).const_mul _

private theorem stLeaf_wt (p : Parameters) (s : ℝ) {d : Dim} {L : Side}
    (env : Env d L) (hpos : ∀ σ, 0 < extra (fun _ => s) env.2 σ)
    (σ : Spin (Torus d L)) :
    wt p s env σ = Real.exp (profileEnergy p (torusK d L) env.1 σ) * extra (fun _ => s) env.2 σ /
      ∑ τ, Real.exp (profileEnergy p (torusK d L) env.1 τ) * extra (fun _ => s) env.2 τ := by
  have hH : ∀ τ, Real.exp ((auxSpin p (torusK d L) (fun _ => s)).hamiltonian env τ) =
      Real.exp (profileEnergy p (torusK d L) env.1 τ) * extra (fun _ => s) env.2 τ := by
    intro τ
    show Real.exp (profileEnergy p (torusK d L) env.1 τ +
      Real.log (extra (fun _ => s) env.2 τ)) = _
    rw [Real.exp_add, Real.exp_log (hpos τ)]
  show Real.exp ((auxSpin p (torusK d L) (fun _ => s)).hamiltonian env σ) /
      partition ((auxSpin p (torusK d L) (fun _ => s)).hamiltonian env) = _
  unfold partition
  simp only [hH]

private theorem stLeaf_pointwise (p : Parameters) (s : ℝ) {d : Dim} {L : Side}
    (f : Obs d L) (env : Env d L)
    (hE : ∀ σ, Integrable (fun α => Real.exp (twist (fun _ => s) (leafField env.2 α) σ))
      env.2.1.toMeasure)
    (hpos : ∀ σ, 0 < extra (fun _ => s) env.2 σ) :
    (∫ α, ∑ σ, Real.exp (leafExponent p s env α σ) * f env.1 σ ∂env.2.1.toMeasure) /
      (∫ α, partition (leafExponent p s env α) ∂env.2.1.toMeasure) =
    ∑ σ, wt p s env σ * f env.1 σ := by
  have hden : ∫ α, partition (leafExponent p s env α) ∂env.2.1.toMeasure =
      ∑ σ, Real.exp (profileEnergy p (torusK d L) env.1 σ) * extra (fun _ => s) env.2 σ := by
    have h1 := stLeaf_integral p s env (fun _ => 1) hE
    simp only [mul_one] at h1
    exact h1
  have hnum : ∫ α, ∑ σ, Real.exp (leafExponent p s env α σ) * f env.1 σ
      ∂env.2.1.toMeasure =
      ∑ σ, Real.exp (profileEnergy p (torusK d L) env.1 σ) * f env.1 σ *
        extra (fun _ => s) env.2 σ :=
    stLeaf_integral p s env (fun σ => f env.1 σ) hE
  rw [hnum, hden, Finset.sum_div]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [stLeaf_wt p s env hpos σ]
  ring

public theorem StLeafSpin : Parisi.StLeafSpinStatement := by
  intro p d L hA s f _ _
  have hgood : ∀ᵐ τ ∂treeLaw d L, ∀ σ,
      Integrable (fun α => Real.exp (twist (fun _ => s) (leafField τ α) σ)) τ.1.toMeasure ∧
        0 < extra (fun _ => s) τ σ :=
    hA.2.2.2.2.1 (fun _ => s)
  have : IsProbabilityMeasure (treeLaw d L) := by
    unfold treeLaw Parisi.Cascade.markedLaw
    infer_instance
  have hsnd : Measure.QuasiMeasurePreserving Prod.snd (ambient d L) (treeLaw d L) := by
    unfold ambient
    exact Measure.quasiMeasurePreserving_snd
  have hae : ∀ᵐ env ∂ambient d L, ∀ σ,
      Integrable (fun α => Real.exp (twist (fun _ => s) (leafField env.2 α) σ))
        env.2.1.toMeasure ∧
        0 < extra (fun _ => s) env.2 σ :=
    hsnd.ae hgood
  unfold leafMean avg
  refine integral_congr_ae ?_
  filter_upwards [hae] with env henv
  exact stLeaf_pointwise p s f env (fun σ => (henv σ).1) (fun σ => (henv σ).2)

end Parisi.SingleTransfer.Proofs
