-- Modified for this formalization. See THIRD_PARTY_NOTICES.md.
module

public import Parisi.Vendor.Volume.SpinGlassOrder.CutoffResidual
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

@[expose] public section

namespace SpinGlass

open Filter MeasureTheory Set
open scoped BigOperators Classical ENNReal Topology

noncomputable section

theorem tendsto_localExponent_latticeCutoff {d : ℕ} (Λ : Finset (Lattice d))
    (ω : Disorder (Lattice d)) (hω : HasSummableRows ω) (σ : Config (Lattice d)) :
    Tendsto (fun R => localExponent Λ (cutoffDisorder latticeRadius R ω) σ) atTop
      (𝓝 (localExponent Λ ω σ)) := by
  let term (e : Bond (Lattice d)) : ℝ :=
    if ∃ x ∈ Λ, x ∈ e.val then ω (.inl e) * spin σ e.val.out.1 * spin σ e.val.out.2 else 0
  let trunc (R : ℕ) (e : Bond (Lattice d)) : ℝ :=
    if bondRadius latticeRadius e ≤ R then term e else 0
  let fields : ℝ := ∑ x ∈ Λ, fieldValue ω x * spin σ x
  have hSum : Summable (fun e => |term e|) := by
    refine (localBondExponent_abs_summable Λ ω hω σ).congr fun e => ?_
    by_cases he : ∃ x ∈ Λ, x ∈ e.val <;> simp [term, he]
  have hTrunc (R : ℕ) :
      localExponent Λ (cutoffDisorder latticeRadius R ω) σ = (∑' e, trunc R e) + fields := by
    simp only [localExponent, cutoffDisorder, fieldValue, fields]
    congr 1
    apply tsum_congr
    intro e
    by_cases he : ∃ x ∈ Λ, x ∈ e.val <;>
      by_cases hr : bondRadius latticeRadius e ≤ R <;> simp [term, trunc, he, hr]
  have hFull : localExponent Λ ω σ = (∑' e, term e) + fields := by
    simp only [localExponent, fields]
    congr 1
    apply tsum_congr
    intro e
    by_cases he : ∃ x ∈ Λ, x ∈ e.val <;> simp [term, he]
  have hLim : Tendsto (fun R => ∑' e, trunc R e) atTop (𝓝 (∑' e, term e)) := by
    apply tendsto_tsum_of_dominated_convergence hSum
    · intro e
      apply tendsto_const_nhds.congr'
      exact (eventually_ge_atTop (bondRadius latticeRadius e)).mono fun _ hr => by simp [trunc, hr]
    · exact Eventually.of_forall fun R e => by
        by_cases hr : bondRadius latticeRadius e ≤ R <;> simp [trunc, hr, Real.norm_eq_abs]
  simpa only [hTrunc, hFull] using hLim.add (tendsto_const_nhds (x := fields))

private theorem tendsto_gibbsExpectation_of_exponent {V : Type}
    [MeasurableSingletonClass (Config V)] (Λ : Finset V) (ωs : ℕ → Disorder V)
    (ω : Disorder V) (ζ : Config V) (f : Config V → ℝ)
    (h : ∀ s : Config Λ, Tendsto (fun R => localExponent Λ (ωs R) (resample Λ s ζ)) atTop
      (𝓝 (localExponent Λ ω (resample Λ s ζ)))) :
    Tendsto (fun R => ∫ σ, f σ ∂(gibbsUpdate Λ (ωs R) ζ : Measure (Config V))) atTop
      (𝓝 (∫ σ, f σ ∂(gibbsUpdate Λ ω ζ : Measure (Config V)))) := by
  let e (R : ℕ) (s : Config Λ) := Real.exp (localExponent Λ (ωs R) (resample Λ s ζ))
  let e₀ (s : Config Λ) := Real.exp (localExponent Λ ω (resample Λ s ζ))
  have hWeight (s : Config Λ) : Tendsto (fun R => e R s) atTop (𝓝 (e₀ s)) :=
    Real.continuous_exp.continuousAt.tendsto.comp (h s)
  have hNum : Tendsto (fun R => ∑ s, e R s * f (resample Λ s ζ)) atTop
      (𝓝 (∑ s, e₀ s * f (resample Λ s ζ))) :=
    tendsto_finsetSum _ (fun s _ => (hWeight s).mul tendsto_const_nhds)
  have hDenom : Tendsto (fun R => ∑ s, e R s) atTop (𝓝 (∑ s, e₀ s)) :=
    tendsto_finsetSum _ (fun s _ => hWeight s)
  have hNonzero : (∑ s, e₀ s) ≠ 0 :=
    (Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty).ne'
  simp only [gibbsUpdate_integral]
  change Tendsto ((fun R => ∑ s, e R s * f (resample Λ s ζ)) / (fun R => ∑ s, e R s))
    atTop (𝓝 ((∑ s, e₀ s * f (resample Λ s ζ)) / ∑ s, e₀ s))
  exact hNum.div hDenom hNonzero

theorem tendsto_cutoffExpectation {d : ℕ} (Λ : Finset (Lattice d))
    (ω : Disorder (Lattice d)) (hω : HasSummableRows ω)
    (ζ : Config (Lattice d)) (f : Config (Lattice d) → ℝ) :
    Tendsto (fun R => cutoffExpectation Λ R f ω ζ) atTop
      (𝓝 (∫ σ, f σ ∂(gibbsUpdate Λ ω ζ : Measure (Config (Lattice d))))) :=
  tendsto_gibbsExpectation_of_exponent Λ (fun R => cutoffDisorder latticeRadius R ω)
    ω ζ f (fun s => tendsto_localExponent_latticeCutoff Λ ω hω (resample Λ s ζ))

def fullResidual {d : ℕ} (Λ : Finset (Lattice d)) (f : Config (Lattice d) → ℝ)
    (p : DisorderState d) : ℝ :=
  |(∫ ζ, f ζ ∂(p.2 : Measure (Config (Lattice d)))) -
    ∫ ζ, (∫ σ, f σ ∂(gibbsUpdate Λ p.1 ζ : Measure (Config (Lattice d))))
      ∂(p.2 : Measure (Config (Lattice d)))|

private theorem abs_integral_le_of_state {X : Type*} [MeasurableSpace X]
    (μ : ProbabilityMeasure X) (f : X → ℝ) {C : ℝ} (hf : ∀ x, |f x| ≤ C) :
    |∫ x, f x ∂(μ : Measure X)| ≤ C := by
  simpa only [Real.norm_eq_abs, measureReal_def, measure_univ, ENNReal.toReal_one, mul_one] using
    (norm_integral_le_of_norm_le_const (μ := (μ : Measure X))
      (Eventually.of_forall (fun x => (Real.norm_eq_abs _).trans_le (hf x))))

theorem tendsto_cutoffResidual {d : ℕ} (Λ W : Finset (Lattice d))
    (f : Config (Lattice d) → ℝ) (hf : ∀ σ τ, (∀ x ∈ W, σ x = τ x) → f σ = f τ)
    {C : ℝ} (hC : ∀ σ, |f σ| ≤ C) (p : DisorderState d) (hω : HasSummableRows p.1) :
    Tendsto (fun R => cutoffResidual Λ R f p) atTop (𝓝 (fullResidual Λ f p)) := by
  have hInner :
      Tendsto (fun R => ∫ ζ, cutoffExpectation Λ R f p.1 ζ ∂(p.2 : Measure (Config (Lattice d))))
        atTop (𝓝 (∫ ζ, (∫ σ, f σ ∂(gibbsUpdate Λ p.1 ζ : Measure (Config (Lattice d))))
          ∂(p.2 : Measure (Config (Lattice d))))) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => C) (fun R => ?_)
      (integrable_const _) (fun R => Eventually.of_forall fun ζ => ?_) ?_
    · exact (cutoffExpectation_measurable_exterior Λ W R f hf p.1).aestronglyMeasurable
    · rw [Real.norm_eq_abs]
      exact abs_integral_le_of_state (gibbsUpdate Λ (cutoffDisorder latticeRadius R p.1) ζ) f hC
    · exact Eventually.of_forall fun ζ => tendsto_cutoffExpectation Λ p.1 hω ζ f
  exact (tendsto_const_nhds.sub hInner).abs

theorem tendsto_integral_cutoffResidual {d : ℕ} (Λ W : Finset (Lattice d))
    (f : Config (Lattice d) → ℝ) (hf : ∀ σ τ, (∀ x ∈ W, σ x = τ x) → f σ = f τ)
    {C : ℝ} (hC : ∀ σ, |f σ| ≤ C) (L : JointLaw d)
    (hRows : ∀ᵐ p ∂(L : Measure (DisorderState d)), HasSummableRows p.1) :
    Tendsto (fun R => ∫ p, cutoffResidual Λ R f p ∂(L : Measure (DisorderState d)))
      atTop (𝓝 (∫ p, fullResidual Λ f p ∂(L : Measure (DisorderState d)))) := by
  refine tendsto_integral_of_dominated_convergence (fun _ => 2 * C) (fun R => ?_)
    (integrable_const _) (fun R => Eventually.of_forall fun p => ?_) ?_
  · exact (continuous_cutoffResidual Λ W R f hf).measurable.aestronglyMeasurable
  · rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ cutoffResidual Λ R f p from abs_nonneg _)]
    exact cutoffResidual_le Λ R f hC p
  · exact hRows.mono fun p hp => tendsto_cutoffResidual Λ W f hf hC p hp

end

end SpinGlass
