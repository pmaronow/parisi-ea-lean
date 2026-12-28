module
public import Parisi.AuxPath.Statements.Sampling

namespace Parisi.AuxPath.Proofs

open MeasureTheory

private lemma ratio_le_one_of_dominated {X : Type} [MeasurableSpace X] (μ : Measure X)
    (D N : X → ℝ) (hN : ∀ x, |N x| ≤ D x) (hD : Integrable D μ)
    (hpos : 0 < ∫ x, D x ∂μ) (hmeas : AEStronglyMeasurable N μ) :
    Integrable N μ ∧ |(∫ x, N x ∂μ) / (∫ x, D x ∂μ)| ≤ 1 := by
  have hNi : Integrable N μ :=
    Integrable.mono' hD hmeas
      (ae_of_all μ fun x => by
        rw [Real.norm_eq_abs]
        exact hN x)
  refine ⟨hNi, ?_⟩
  have h1 : |∫ x, N x ∂μ| ≤ ∫ x, |N x| ∂μ := abs_integral_le_integral_abs
  have h2 : ∫ x, |N x| ∂μ ≤ ∫ x, D x ∂μ :=
    integral_mono hNi.abs hD (fun x => hN x)
  rw [abs_div, abs_of_pos hpos]
  exact (div_le_one hpos).mpr (h1.trans h2)

public theorem auxPathSampUnit : Parisi.auxPathSampUnitStatement := by
  intro d L H s F hF τ hint hpos

  have hD : ∀ α : Parisi.Spatial.Leaves d,
      Parisi.AuxPath.sampPart H s F 0 τ α
        = ∑ σ, Real.exp (H σ + Parisi.Spatial.twist (fun _ => s)
            (Parisi.Spatial.leafField τ α) σ) := by
    intro α
    simp [Parisi.AuxPath.sampPart, Parisi.partition]
  have hb : ∀ w σ, |F w σ| ≤ 1 := hF.2.2
  have hbound : ∀ α : Parisi.Spatial.Leaves d,
      |∑ σ, Real.exp (H σ + Parisi.Spatial.twist (fun _ => s)
          (Parisi.Spatial.leafField τ α) σ) *
        F (Parisi.Cascade.pathMarks α τ.2) σ|
        ≤ ∑ σ, Real.exp (H σ + Parisi.Spatial.twist (fun _ => s)
          (Parisi.Spatial.leafField τ α) σ) := by
    intro α
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    apply Finset.sum_le_sum
    intro σ _
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_of_le_one_right (Real.exp_pos _).le (hb _ σ)
  have hint' : Integrable (fun α : Parisi.Spatial.Leaves d =>
      ∑ σ, Real.exp (H σ + Parisi.Spatial.twist (fun _ => s)
        (Parisi.Spatial.leafField τ α) σ)) τ.1.toMeasure := by
    have e : Parisi.AuxPath.sampPart H s F 0 τ = fun α => ∑ σ, Real.exp (H σ +
        Parisi.Spatial.twist (fun _ => s) (Parisi.Spatial.leafField τ α) σ) :=
      funext hD
    rw [e] at hint
    exact hint
  have hpos' : 0 < ∫ α : Parisi.Spatial.Leaves d, ∑ σ, Real.exp (H σ +
      Parisi.Spatial.twist (fun _ => s) (Parisi.Spatial.leafField τ α) σ) ∂τ.1.toMeasure := by
    simp only [hD] at hpos
    exact hpos
  have hmeas : AEStronglyMeasurable (fun α : Parisi.Spatial.Leaves d =>
      ∑ σ, Real.exp (H σ + Parisi.Spatial.twist (fun _ => s)
        (Parisi.Spatial.leafField τ α) σ) *
        F (Parisi.Cascade.pathMarks α τ.2) σ) τ.1.toMeasure :=
    (measurable_of_countable _).aestronglyMeasurable
  have key := ratio_le_one_of_dominated τ.1.toMeasure
    (fun α : Parisi.Spatial.Leaves d => ∑ σ, Real.exp (H σ + Parisi.Spatial.twist (fun _ => s)
        (Parisi.Spatial.leafField τ α) σ))
    (fun α : Parisi.Spatial.Leaves d => ∑ σ, Real.exp (H σ + Parisi.Spatial.twist (fun _ => s)
        (Parisi.Spatial.leafField τ α) σ) * F (Parisi.Cascade.pathMarks α τ.2) σ)
    hbound hint' hpos' hmeas
  exact ⟨key.1, key.2⟩

end Parisi.AuxPath.Proofs
