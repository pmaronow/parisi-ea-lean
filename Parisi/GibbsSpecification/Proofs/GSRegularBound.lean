module
public import Parisi.GibbsSpecification.Statements.Continuity

namespace Parisi.GibbsSpecification.Proofs

open MeasureTheory Set

private theorem restricted_integral_mem_unit {X : Type} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] (f : X → ℝ) (D : Set X)
    (hf : Integrable f μ) (h0 : ∀ x, 0 ≤ f x) (h1 : ∀ x, f x ≤ 1) :
    0 ≤ ∫ x in D, f x ∂μ ∧ ∫ x in D, f x ∂μ ≤ 1 := by
  refine ⟨integral_nonneg fun x => h0 x, ?_⟩
  have hR : Integrable f (μ.restrict D) := hf.integrableOn
  have hc : Integrable (fun _ : X => (1 : ℝ)) (μ.restrict D) := integrable_const 1
  calc ∫ x in D, f x ∂μ ≤ ∫ x in D, (1 : ℝ) ∂μ := integral_mono hR hc h1
    _ = (μ.restrict D).real univ := by rw [integral_const]; simp
    _ = μ.real D := measureReal_restrict_apply_univ D
    _ ≤ 1 := measureReal_le_one

private theorem specification_measurable_of_continuous (p : Parameters) (d : Dim)
    (A : Finset (Lattice d)) (s : Spin A) (ω : Disorder d (Lattice d))
    (hcont : Continuous (fun q : Disorder d (Lattice d) × Spin (Lattice d) =>
      specification p q.1 A q.2 s)) :
    Measurable (fun σ => specification p ω A σ s) :=
  (hcont.comp (continuous_const.prodMk continuous_id)).measurable

private theorem specification_integrable {X : Type} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] (f : X → ℝ) (hmeas : Measurable f)
    (hI : ∀ x, 0 ≤ f x ∧ f x ≤ 1) : Integrable f μ := by
  refine (integrable_const (1 : ℝ)).mono' hmeas.aestronglyMeasurable
    (ae_of_all _ fun x => ?_)
  rw [Real.norm_eq_abs, abs_le]
  constructor <;> linarith [hI x]

public theorem GSRegularBound : Parisi.GSRegularBoundStatement := by
  intro hE hW p d A s ω G
  obtain ⟨hcont, hbd⟩ := hW hE p d A s
  have hI : ∀ σ, 0 ≤ specification p ω A σ s ∧ specification p ω A σ s ≤ 1 :=
    fun σ => hbd ω σ
  have hmeas : Measurable (fun σ => specification p ω A σ s) :=
    specification_measurable_of_continuous p d A s ω hcont
  have hint : Integrable (fun σ => specification p ω A σ s) G.toMeasure :=
    specification_integrable G.toMeasure _ hmeas hI
  refine ⟨hmeas, hint, fun D => ?_⟩
  show |G.toMeasure.real (cylinder A s ∩ D) -
      ∫ σ in D, specification p ω A σ s ∂G.toMeasure| ≤ 1
  obtain ⟨hnn, hle⟩ := restricted_integral_mem_unit G.toMeasure
    (fun σ => specification p ω A σ s) D hint (fun σ => (hI σ).1) (fun σ => (hI σ).2)
  have hj0 : 0 ≤ G.toMeasure.real (cylinder A s ∩ D) := measureReal_nonneg
  have hj1 : G.toMeasure.real (cylinder A s ∩ D) ≤ 1 := measureReal_le_one
  rw [abs_le]
  constructor <;> linarith

end Parisi.GibbsSpecification.Proofs
