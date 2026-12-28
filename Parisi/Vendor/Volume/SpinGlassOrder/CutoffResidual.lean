-- Modified for this formalization. See THIRD_PARTY_NOTICES.md.
module

public import Parisi.Vendor.Volume.SpinGlassOrder.CutoffSpecification

@[expose] public section

namespace SpinGlass

open Filter MeasureTheory Set
open scoped BigOperators Classical Topology

noncomputable section

def cutoffExpectation {d : ℕ} (Λ : Finset (Lattice d)) (R : ℕ) (f : Config (Lattice d) → ℝ)
    (ω : Disorder (Lattice d)) (ζ : Config (Lattice d)) : ℝ :=
  ∫ σ, f σ ∂(gibbsUpdate Λ (cutoffDisorder latticeRadius R ω) ζ : Measure (Config (Lattice d)))

private theorem continuous_gibbsExpectation_of_exponent {V : Type} {P : Type*}
    [TopologicalSpace P] [MeasurableSingletonClass (Config V)]
    (Λ : Finset V) (ζ : Config V) (f : Config V → ℝ) (ω : P → Disorder V)
    (h : ∀ s : Config Λ, Continuous (fun p => localExponent Λ (ω p) (resample Λ s ζ))) :
    Continuous (fun p => ∫ σ, f σ ∂(gibbsUpdate Λ (ω p) ζ : Measure (Config V))) := by
  let weight (s : Config Λ) (p : P) : ℝ := Real.exp (localExponent Λ (ω p) (resample Λ s ζ))
  have hWeight (s : Config Λ) : Continuous (weight s) := Real.continuous_exp.comp (h s)
  have hNonzero (p : P) : (∑ s, weight s p) ≠ 0 :=
    (Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty).ne'
  have hFormula (p : P) :
      (∫ σ, f σ ∂(gibbsUpdate Λ (ω p) ζ : Measure (Config V))) =
        (∑ s, weight s p * f (resample Λ s ζ)) / ∑ s, weight s p :=
    gibbsUpdate_integral Λ (ω p) ζ f
  simp only [hFormula]
  exact (continuous_finsetSum _ (fun s _ => (hWeight s).mul_const _)).div
    (continuous_finsetSum _ (fun s _ => hWeight s)) hNonzero

private theorem continuous_cutoffExpectation_disorder {d : ℕ} (Λ : Finset (Lattice d))
    (R : ℕ) (f : Config (Lattice d) → ℝ) (ζ : Config (Lattice d)) :
    Continuous (fun ω => cutoffExpectation Λ R f ω ζ) :=
  continuous_gibbsExpectation_of_exponent Λ ζ f (cutoffDisorder latticeRadius R)
    (fun _ => (localExponent_latticeCutoff_continuous Λ R).comp
      (continuous_id.prodMk continuous_const))

private theorem cutoffExpectation_congr {d : ℕ} (Λ W : Finset (Lattice d)) (R : ℕ)
    (f : Config (Lattice d) → ℝ) (hf : ∀ σ τ, (∀ x ∈ W, σ x = τ x) → f σ = f τ)
    (ω : Disorder (Lattice d)) (ζ η : Config (Lattice d))
    (h : ∀ x ∈ latticeCutoffSites Λ R ∪ W, ζ x = η x) :
    cutoffExpectation Λ R f ω ζ = cutoffExpectation Λ R f ω η := by
  have hResample (s : Config Λ) (x : Lattice d) (hx : x ∈ latticeCutoffSites Λ R ∪ W) :
      resample Λ s ζ x = resample Λ s η x := by
    by_cases hxΛ : x ∈ Λ <;> simp [resample, hxΛ, h x hx]
  have hEnergy (s : Config Λ) :
      localExponent Λ (cutoffDisorder latticeRadius R ω) (resample Λ s ζ) =
        localExponent Λ (cutoffDisorder latticeRadius R ω) (resample Λ s η) :=
    localExponent_latticeCutoff_congr Λ R ω (fun x hx =>
      hResample s x (Finset.mem_union_left _ hx))
  have hTest (s : Config Λ) : f (resample Λ s ζ) = f (resample Λ s η) :=
    hf _ _ (fun x hx => hResample s x (Finset.mem_union_right _ hx))
  exact integral_gibbsUpdate_eq_of_equiv (Equiv.refl (Config Λ)) hEnergy hTest

theorem cutoffExpectation_measurable_exterior {d : ℕ} (Λ W : Finset (Lattice d)) (R : ℕ)
    (f : Config (Lattice d) → ℝ) (hf : ∀ σ τ, (∀ x ∈ W, σ x = τ x) → f σ = f τ)
    (ω : Disorder (Lattice d)) : Measurable (cutoffExpectation Λ R f ω) := by
  let S := latticeCutoffSites Λ R ∪ W
  let onRestriction (s : Config S) := cutoffExpectation Λ R f ω (resample S s (fun _ => false))
  have hEq : cutoffExpectation Λ R f ω = onRestriction ∘ S.restrict := by
    funext ζ
    exact cutoffExpectation_congr Λ W R f hf ω ζ _ (fun x hx => by
      simp [S, resample, hx, Finset.restrict])
  rw [hEq]
  exact Measurable.of_discrete.comp S.measurable_restrict

private theorem continuous_cylinder_atom {d : ℕ} (S : Finset (Lattice d)) (s : Config S) :
    Continuous (fun Γ : State (Lattice d) => (Γ : Measure (Config (Lattice d))).real
      (S.restrict ⁻¹' {s})) := by
  let restrict : Config (Lattice d) → Config S := S.restrict
  have hRestrict : Continuous restrict := S.continuous_restrict
  have hs : IsClopen ({s} : Set (Config S)) := ⟨isClosed_singleton, isOpen_discrete _⟩
  have hClopen := hs.preimage hRestrict
  rw [continuous_iff_continuousAt]
  intro Γ
  have ht := ProbabilityMeasure.tendsto_measure_of_isClopen_of_tendsto (μ := Γ) tendsto_id hClopen
  exact (NNReal.continuous_coe.tendsto _).comp ht

private theorem continuous_cylinder_integral {d : ℕ} (S : Finset (Lattice d))
    (g : Disorder (Lattice d) → Config (Lattice d) → ℝ)
    (hCyl : ∀ ω ζ η, (∀ x ∈ S, ζ x = η x) → g ω ζ = g ω η)
    (hCont : ∀ ζ, Continuous (fun ω => g ω ζ)) :
    Continuous (fun p : DisorderState d =>
      ∫ ζ, g p.1 ζ ∂(p.2 : Measure (Config (Lattice d)))) := by
  let extSpin (s : Config S) : Config (Lattice d) := resample S s (fun _ => false)
  let atom (s : Config S) : Set (Config (Lattice d)) := S.restrict ⁻¹' {s}
  have hAtomM (s : Config S) : MeasurableSet (atom s) :=
    S.measurable_restrict (measurableSet_singleton s)
  have hEval (p : DisorderState d) :
      (∫ ζ, g p.1 ζ ∂(p.2 : Measure (Config (Lattice d)))) =
        ∑ s : Config S, (p.2 : Measure (Config (Lattice d))).real (atom s) *
          g p.1 (extSpin s) := by
    have hDecompose : g p.1 = fun ζ => ∑ s : Config S,
        (atom s).indicator (fun _ => g p.1 (extSpin s)) ζ := by
      funext ζ
      rw [Finset.sum_eq_single_of_mem (S.restrict ζ) (Finset.mem_univ _)]
      · rw [Set.indicator_of_mem (by simp [atom])]
        exact hCyl p.1 ζ _ (fun x hx => by simp [extSpin, resample, hx, Finset.restrict])
      · intro s _ hs
        simp [atom, Ne.symm hs]
    have hInt (s : Config S) : Integrable ((atom s).indicator (fun _ => g p.1 (extSpin s)))
        (p.2 : Measure (Config (Lattice d))) :=
      (integrable_const _).indicator (hAtomM s)
    conv_lhs => rw [hDecompose]
    rw [integral_finsetSum _ (fun s _ => hInt s)]
    apply Finset.sum_congr rfl
    intro s _
    rw [integral_indicator_const _ (hAtomM s), smul_eq_mul]
  simp only [hEval]
  exact continuous_finsetSum _ fun s _ =>
    ((continuous_cylinder_atom S s).comp continuous_snd).mul ((hCont (extSpin s)).comp continuous_fst)

def cutoffResidual {d : ℕ} (Λ : Finset (Lattice d)) (R : ℕ) (f : Config (Lattice d) → ℝ)
    (p : DisorderState d) : ℝ :=
  |(∫ ζ, f ζ ∂(p.2 : Measure (Config (Lattice d)))) -
    ∫ ζ, cutoffExpectation Λ R f p.1 ζ ∂(p.2 : Measure (Config (Lattice d)))|

theorem continuous_cutoffResidual {d : ℕ} (Λ W : Finset (Lattice d)) (R : ℕ)
    (f : Config (Lattice d) → ℝ) (hf : ∀ σ τ, (∀ x ∈ W, σ x = τ x) → f σ = f τ) :
    Continuous (cutoffResidual Λ R f) := by
  have hRaw := continuous_cylinder_integral W (fun _ => f) (fun _ => hf)
    (fun _ => continuous_const)
  have hUpdate := continuous_cylinder_integral (latticeCutoffSites Λ R ∪ W)
    (cutoffExpectation Λ R f) (cutoffExpectation_congr Λ W R f hf)
    (continuous_cutoffExpectation_disorder Λ R f)
  exact (hRaw.sub hUpdate).abs

private theorem abs_integral_le_of_probability {X : Type*} [MeasurableSpace X]
    (μ : ProbabilityMeasure X) {f : X → ℝ} {C : ℝ} (h : ∀ x, |f x| ≤ C) :
    |∫ x, f x ∂(μ : Measure X)| ≤ C := by
  simpa only [Real.norm_eq_abs, measureReal_def, measure_univ, ENNReal.toReal_one, mul_one] using
    (norm_integral_le_of_norm_le_const (μ := (μ : Measure X))
      (Eventually.of_forall (fun x => (Real.norm_eq_abs _).trans_le (h x))))

theorem cutoffResidual_le {d : ℕ} (Λ : Finset (Lattice d)) (R : ℕ)
    (f : Config (Lattice d) → ℝ) {C : ℝ} (hC : ∀ σ, |f σ| ≤ C)
    (p : DisorderState d) : cutoffResidual Λ R f p ≤ 2 * C := by
  have hCutoff (ζ : Config (Lattice d)) : |cutoffExpectation Λ R f p.1 ζ| ≤ C :=
    abs_integral_le_of_probability (gibbsUpdate Λ (cutoffDisorder latticeRadius R p.1) ζ) hC
  calc
    cutoffResidual Λ R f p ≤
        |∫ ζ, f ζ ∂(p.2 : Measure (Config (Lattice d)))| +
          |∫ ζ, cutoffExpectation Λ R f p.1 ζ ∂(p.2 : Measure (Config (Lattice d)))| :=
      abs_sub _ _
    _ ≤ C + C := add_le_add (abs_integral_le_of_probability p.2 hC)
      (abs_integral_le_of_probability p.2 hCutoff)
    _ = 2 * C := (two_mul C).symm

def cutoffResidualTest {d : ℕ} (Λ W : Finset (Lattice d)) (R : ℕ)
    (f : Config (Lattice d) → ℝ) (hf : ∀ σ τ, (∀ x ∈ W, σ x = τ x) → f σ = f τ)
    {C : ℝ} (hC : ∀ σ, |f σ| ≤ C) : BoundedContinuousFunction (DisorderState d) ℝ :=
  BoundedContinuousFunction.mkOfBound ⟨cutoffResidual Λ R f, continuous_cutoffResidual Λ W R f hf⟩
    (4 * C) (by
      intro x y
      change dist (cutoffResidual Λ R f x) (cutoffResidual Λ R f y) ≤ 4 * C
      rw [Real.dist_eq]
      apply abs_le.mpr
      have hx := cutoffResidual_le Λ R f hC x
      have hy := cutoffResidual_le Λ R f hC y
      have hx₀ : 0 ≤ cutoffResidual Λ R f x := abs_nonneg _
      have hy₀ : 0 ≤ cutoffResidual Λ R f y := abs_nonneg _
      constructor <;> linarith)

end

end SpinGlass
