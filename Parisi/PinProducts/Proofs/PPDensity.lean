module
public import Parisi.PinProducts.Statements.Likelihood

namespace Parisi.PinProducts.Proofs

open MeasureTheory

private lemma treeLaw_isProb (d : Parisi.Dim) (L : Parisi.Side) :
    IsProbabilityMeasure (Parisi.Spatial.treeLaw d L) := by
  unfold Parisi.Spatial.treeLaw Parisi.Cascade.markedLaw
  infer_instance

private lemma ambient_isProb (d : Parisi.Dim) (L : Parisi.Side) :
    IsProbabilityMeasure (Parisi.Spatial.ambient d L) := by
  have := treeLaw_isProb d L
  unfold Parisi.Spatial.ambient
  infer_instance

private lemma measurable_tiltField (p : Parisi.Parameters) (d : Parisi.Dim) (L : Parisi.Side)
    (B : Finset (Parisi.Torus d L)) (y : Parisi.Torus d L) :
    Measurable (Parisi.Spatial.tiltField p B y) := by
  unfold Parisi.Spatial.tiltField
  refine Finset.measurable_sum _ fun e _ => ?_
  by_cases h : Sum.inr e ∈ Parisi.Spatial.incident B ∧ y ∈ e.val
  · simp only [h, and_self, ↓reduceIte]
    exact (measurable_pi_apply (Sum.inr e)).const_mul _
  · simp only [h, ↓reduceIte]
    exact measurable_const

private lemma measurable_likelihood (p : Parisi.Parameters) (d : Parisi.Dim) (L : Parisi.Side)
    (B : Finset (Parisi.Torus d L)) :
    Measurable (Parisi.Spatial.likelihood p B) := by
  unfold Parisi.Spatial.likelihood
  refine Finset.measurable_prod _ fun y _ => ?_
  have hT := measurable_tiltField p d L B y
  have hh : Measurable fun z : Parisi.Noise (Parisi.Torus d L) => Real.sqrt p.γ * z (Sum.inl y) :=
    (measurable_pi_apply (Sum.inl y)).const_mul _
  fun_prop

private lemma likelihood_nonneg (p : Parisi.Parameters) (d : Parisi.Dim) (L : Parisi.Side)
    (B : Finset (Parisi.Torus d L)) (z : Parisi.Noise (Parisi.Torus d L)) :
    0 ≤ Parisi.Spatial.likelihood p B z := by
  unfold Parisi.Spatial.likelihood
  exact Finset.prod_nonneg fun y _ => mul_nonneg (Real.sqrt_nonneg _) (Real.exp_pos _).le

public theorem PPDensity : Parisi.PPDensityStatement := by
  intro p d L B hB
  have := ambient_isProb d L
  refine ⟨inferInstance, ?_⟩
  dsimp only
  obtain ⟨-, -, hC⟩ := hB
  have hC0 := hC Parisi.Spatial.System.original (fun _ => 1) (fun _ => 1) measurable_const
    (fun _ => by simp)
    (by unfold Parisi.Spatial.incidentWeight; exact ⟨measurable_const, fun _ _ _ => rfl⟩)
    (fun _ => by simp)
  have hC' : ∫ e, Parisi.Spatial.likelihood p B e.1 ∂(Parisi.Spatial.ambient d L) = 1 := by
    simpa using hC0
  have hint : Integrable (fun e : Parisi.Spatial.Env d L => Parisi.Spatial.likelihood p B e.1)
      (Parisi.Spatial.ambient d L) := by
    by_contra hn
    have h0 : ∫ e, Parisi.Spatial.likelihood p B e.1 ∂(Parisi.Spatial.ambient d L) = 0 :=
      integral_undef hn
    rw [hC'] at h0
    exact one_ne_zero h0
  refine ⟨?_, fun e => likelihood_nonneg p d L B e.1, hint⟩
  exact (measurable_likelihood p d L B).comp measurable_fst

end Parisi.PinProducts.Proofs
