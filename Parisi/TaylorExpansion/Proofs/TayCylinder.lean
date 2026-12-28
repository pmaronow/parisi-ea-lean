module
public import Parisi.TaylorExpansion.Statements.Expectation

namespace Parisi.TaylorExpansion.Proofs

open MeasureTheory Parisi Parisi.Spatial

private lemma measurable_restrict_range {S : Type} [MeasurableSpace S] (n : ℕ) :
    Measurable ((Finset.range n).restrict : (ℕ → S) → ((Finset.range n) → S)) :=
  measurable_pi_iff.mpr fun _ => measurable_pi_apply _

private lemma first_factor {S : Type} (top : S) (n : ℕ) (U : (ℕ → S) → ℝ)
    (hU : ∀ σ τ : ℕ → S, (∀ i < n, σ i = τ i) → U σ = U τ) :
    ∃ f : ((Finset.range n) → S) → ℝ, ∀ σ, U σ = f ((Finset.range n).restrict σ) := by
  classical
  refine ⟨fun τ => U (fun i => if h : i < n then τ ⟨i, Finset.mem_range.mpr h⟩ else top),
    fun σ => ?_⟩
  refine hU σ _ (fun i hi => ?_)
  simp [hi, Finset.restrict]

private lemma integral_replicas_restrict {S : Type} [MeasurableSpace S]
    [MeasurableSingletonClass S] [Fintype S] (μ : Measure S) [IsProbabilityMeasure μ]
    (s : Finset ℕ) (f : (s → S) → ℝ) :
    ∫ σ, f (s.restrict σ) ∂(Measure.infinitePi fun _ : ℕ => μ) =
      ∑ τ : s → S, (∏ i : s, (μ {τ i}).toReal) * f τ := by
  have hmeas : Measurable (s.restrict : (ℕ → S) → (s → S)) :=
    measurable_pi_iff.mpr fun i => measurable_pi_apply _
  have hf : Measurable f := measurable_of_finite f
  have h1 : ∫ σ, f (s.restrict σ) ∂(Measure.infinitePi fun _ : ℕ => μ) =
      ∫ τ, f τ ∂((Measure.infinitePi fun _ : ℕ => μ).map s.restrict) :=
    (integral_map hmeas.aemeasurable hf.aestronglyMeasurable).symm
  have h2 : ∫ τ, f τ ∂(Measure.pi fun i : s => μ) =
      ∑ τ : s → S, (Measure.pi fun i : s => μ).real {τ} • f τ :=
    integral_fintype Integrable.of_finite
  rw [h1, Measure.infinitePi_map_restrict, h2]
  refine Finset.sum_congr rfl fun τ _ => ?_
  simp [Measure.real, Measure.pi_singleton, ENNReal.toReal_prod, smul_eq_mul, mul_comm]

private lemma measurable_mass {S : Type} [MeasurableSpace S] [MeasurableSingletonClass S]
    {Ω : Type} [MeasurableSpace Ω] (G : Ω → ProbabilityMeasure S)
    (hG : Measurable G) (x : S) :
    Measurable fun ω => ((G ω).toMeasure {x}).toReal :=
  ((Measure.measurable_coe (measurableSet_singleton x)).comp
    (measurable_subtype_coe.comp hG)).ennreal_toReal

public theorem TayCylinder : Parisi.TayCylinderStatement := by
  intro d L n U hU
  obtain ⟨f, hf⟩ := first_factor (fun _ => true : Spin (Torus d L)) n U hU
  have hfun : U = fun σ => f ((Finset.range n).restrict σ) := funext hf
  have hmeas : Measurable U := by
    rw [hfun]
    exact (measurable_of_finite f).comp (measurable_restrict_range n)
  have hbdd : ∃ c : ℝ, ∀ σ, |U σ| ≤ c := by
    refine ⟨∑ τ, |f τ|, fun σ => ?_⟩
    rw [hf σ]
    exact Finset.single_le_sum (f := fun τ => |f τ|) (fun τ _ => abs_nonneg _)
      (Finset.mem_univ _)
  refine ⟨hmeas, hbdd, fun G hG => ?_⟩
  have key : ∀ ω, tayInner G U ω =
      ∑ τ : ((Finset.range n) → Spin (Torus d L)),
        (∏ i : (Finset.range n), ((G ω).toMeasure {τ i}).toReal) * f τ := by
    intro ω
    unfold tayInner
    rw [hfun]
    exact integral_replicas_restrict (G ω).toMeasure (Finset.range n) f
  have e : tayInner G U = fun ω =>
      ∑ τ : ((Finset.range n) → Spin (Torus d L)),
        (∏ i : (Finset.range n), ((G ω).toMeasure {τ i}).toReal) * f τ :=
    funext key
  rw [e]
  refine Finset.measurable_sum _ fun τ _ => ?_
  exact (Finset.measurable_prod _ fun i _ => measurable_mass G hG (τ i)).mul_const _

end Parisi.TaylorExpansion.Proofs
