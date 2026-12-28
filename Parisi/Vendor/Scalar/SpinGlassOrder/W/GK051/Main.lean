-- Modified for this formalization. See THIRD_PARTY_NOTICES.md.
module

/- SPDX-License-Identifier: Apache-2.0 -/

public import Parisi.Vendor.Scalar.SpinGlassOrder.W.GK051.Linear
public import Parisi.Vendor.Scalar.SpinGlassOrder.BP.GK.Statements

@[expose] public section

set_option autoImplicit false

namespace SpinGlass.W.GK051

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Classical

noncomputable section

instance gridDisorderLaw_isProbabilityMeasure {V : Type} [Fintype V] (M : SpinGlass.Bond V → ℝ)
    (γ : ℝ) : IsProbabilityMeasure (SpinGlass.gridDisorderLaw M γ) := by
  unfold SpinGlass.gridDisorderLaw
  infer_instance

section Disorder

variable {V : Type} [Fintype V]

theorem disorder_integral_continuousOn
    (J : ℝ × ((SpinGlass.Bond V → ℝ) × (V → ℝ)) → ℝ)
    (hJ : ContinuousOn J (Ici 0 ×ˢ univ)) {M : ℝ}
    (hM : ∀ z ∈ Ici 0 ×ˢ univ, |J z| ≤ M) :
    ContinuousOn (fun v : SpinGlass.BP.GRID0.Variances V ↦
        ∫ ω : SpinGlass.Disorder V,
          J (v.2.1, (fun e ↦ ω (Sum.inl e)), fun i ↦ ω (Sum.inr i))
          ∂(SpinGlass.gridDisorderLaw v.1 v.2.2))
      {v | v.Feasible} := by

  let Φ : SpinGlass.BP.GRID0.Variances V → (SpinGlass.Bond V ⊕ V → ℝ) → ℝ := fun v g ↦
    J (v.2.1, (fun e ↦ Real.sqrt (v.1 e) * g (Sum.inl e)), fun x ↦ Real.sqrt v.2.2 * g (Sum.inr x))
  have hrep : ∀ v : SpinGlass.BP.GRID0.Variances V, v.Feasible →
      ∫ ω : SpinGlass.Disorder V,
          J (v.2.1, (fun e ↦ ω (Sum.inl e)), fun i ↦ ω (Sum.inr i))
          ∂(SpinGlass.gridDisorderLaw v.1 v.2.2) =
        ∫ g, Φ v g ∂(SpinGlass.standardGaussianVector (SpinGlass.Bond V ⊕ V)) := by
    intro v hv
    have hv' : (∀ e, 0 ≤ v.1 e) ∧ 0 ≤ v.2.1 ∧ 0 ≤ v.2.2 := hv
    let s : SpinGlass.Bond V ⊕ V → ℝ := Sum.elim v.1 (fun _ ↦ v.2.2)
    have hs : ∀ i, 0 ≤ s i := by
      intro i
      cases i with
      | inl e => exact hv'.1 e
      | inr x => exact hv'.2.2
    have hmp := SpinGlass.standardGaussianScale_preserving s hs
    have hmap : (SpinGlass.standardGaussianVector (SpinGlass.Bond V ⊕ V)).map
        (fun g i ↦ Real.sqrt (s i) * g i) = SpinGlass.gridDisorderLaw v.1 v.2.2 := hmp.map_eq
    have hcJ : Continuous (fun ω : SpinGlass.Disorder V ↦
        J (v.2.1, (fun e ↦ ω (Sum.inl e)), fun i ↦ ω (Sum.inr i))) :=
      hJ.comp_continuous (f := fun ω : SpinGlass.Disorder V ↦
          (v.2.1, (fun e ↦ ω (Sum.inl e)), fun i ↦ ω (Sum.inr i)))
        (by fun_prop) (fun ω ↦ ⟨hv'.2.1, mem_univ _⟩)
    rw [← hmap, integral_map hmp.measurable.aemeasurable hcJ.aestronglyMeasurable]
    rfl

  have hcont : ContinuousOn (fun v : SpinGlass.BP.GRID0.Variances V ↦
      ∫ g, Φ v g ∂(SpinGlass.standardGaussianVector (SpinGlass.Bond V ⊕ V)))
      {v | v.Feasible} := by
    refine continuousOn_of_dominated (bound := fun _ ↦ M) ?_ ?_ (integrable_const M) ?_
    · intro v hv
      have hv' : (∀ e, 0 ≤ v.1 e) ∧ 0 ≤ v.2.1 ∧ 0 ≤ v.2.2 := hv
      have hcg : Continuous (fun g : SpinGlass.Bond V ⊕ V → ℝ ↦ Φ v g) :=
        hJ.comp_continuous (f := fun g : SpinGlass.Bond V ⊕ V → ℝ ↦
            (v.2.1, (fun e ↦ Real.sqrt (v.1 e) * g (Sum.inl e)),
              fun x ↦ Real.sqrt v.2.2 * g (Sum.inr x)))
          (by fun_prop) (fun g ↦ ⟨hv'.2.1, mem_univ _⟩)
      exact hcg.aestronglyMeasurable
    · intro v hv
      refine Eventually.of_forall fun g ↦ ?_
      have hv' : (∀ e, 0 ≤ v.1 e) ∧ 0 ≤ v.2.1 ∧ 0 ≤ v.2.2 := hv
      rw [Real.norm_eq_abs]
      exact hM _ ⟨hv'.2.1, mem_univ _⟩
    · refine Eventually.of_forall fun g ↦ ?_
      have hcv : Continuous (fun v : SpinGlass.BP.GRID0.Variances V ↦
          (v.2.1, (fun e ↦ Real.sqrt (v.1 e) * g (Sum.inl e)),
            fun x ↦ Real.sqrt v.2.2 * g (Sum.inr x))) := by
        fun_prop
      refine ContinuousOn.comp hJ hcv.continuousOn ?_
      intro v hv
      have hv' : (∀ e, 0 ≤ v.1 e) ∧ 0 ≤ v.2.1 ∧ 0 ≤ v.2.2 := hv
      exact ⟨hv'.2.1, mem_univ _⟩
  exact hcont.congr fun v hv ↦ hrep v hv

theorem disorder_integrable (J : ℝ × ((SpinGlass.Bond V → ℝ) × (V → ℝ)) → ℝ)
    (hJ : ContinuousOn J (Ici 0 ×ˢ univ)) {M : ℝ} (hM : ∀ z ∈ Ici 0 ×ˢ univ, |J z| ≤ M)
    {c : ℝ} (hc : 0 ≤ c) (M0 : SpinGlass.Bond V → ℝ) (γ : ℝ) :
    Integrable (fun ω : SpinGlass.Disorder V ↦
        J (c, (fun e ↦ ω (Sum.inl e)), fun i ↦ ω (Sum.inr i)))
      (SpinGlass.gridDisorderLaw M0 γ) := by
  have hcJ : Continuous (fun ω : SpinGlass.Disorder V ↦
      J (c, (fun e ↦ ω (Sum.inl e)), fun i ↦ ω (Sum.inr i))) :=
    hJ.comp_continuous (f := fun ω : SpinGlass.Disorder V ↦
        (c, (fun e ↦ ω (Sum.inl e)), fun i ↦ ω (Sum.inr i)))
      (by fun_prop) (fun ω ↦ ⟨hc, mem_univ _⟩)
  refine Integrable.mono' (integrable_const M) hcJ.aestronglyMeasurable
    (Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs]
  exact hM _ ⟨hc, mem_univ _⟩

end Disorder

section Main

variable {V : Type} [Fintype V]

def replicaEarlier (p : SpinGlass.BP.GRID0.Trial V) (q : ℝ) : List ℝ :=
  p.levels.filter (fun r ↦ r < q) ++ [q]

def replicaTail (p : SpinGlass.BP.GRID0.Trial V) (q : ℝ) : List ℝ :=
  p.levels.filter (fun r ↦ q < r)

def replicaWeight (p : SpinGlass.BP.GRID0.Trial V) (q : ℝ) (σ : SpinGlass.Config V)
    (z : ℝ × ((SpinGlass.Bond V → ℝ) × (V → ℝ))) : ℝ :=
  SpinGlass.gridContinuationMean z.2.1 z.1 p.law (fun τ ↦ if τ = σ then 1 else 0)
    (q :: replicaTail p q) z.2.2

def replicaPairHistory (p : SpinGlass.BP.GRID0.Trial V) (q : ℝ)
    (k : SpinGlass.Config V × SpinGlass.Config V)
    (z : ℝ × ((SpinGlass.Bond V → ℝ) × (V → ℝ))) : ℝ :=
  SpinGlass.gridHistoryMean z.2.1 z.1 p.law (replicaTail p q)
    (fun y ↦ replicaWeight p q k.1 (z.1, z.2.1, y) * replicaWeight p q k.2 (z.1, z.2.1, y))
    (replicaEarlier p q) z.2.2

def replicaPairAverage (p : SpinGlass.BP.GRID0.Trial V) (q : ℝ)
    (k : SpinGlass.Config V × SpinGlass.Config V) (v : SpinGlass.BP.GRID0.Variances V) : ℝ :=
  ∫ ω : SpinGlass.Disorder V,
    replicaPairHistory p q k (v.2.1, (fun e ↦ ω (Sum.inl e)), fun i ↦ ω (Sum.inr i))
    ∂(SpinGlass.gridDisorderLaw v.1 v.2.2)

theorem replicaWeight_mem {p : SpinGlass.BP.GRID0.Trial V} {q : ℝ} {σ : SpinGlass.Config V}
    {z : ℝ × ((SpinGlass.Bond V → ℝ) × (V → ℝ))} (hP : SpinGlass.BP.GK.ContinuousContinuationProbabilities V p.law) :
    z ∈ Ici 0 ×ˢ univ → replicaWeight p q σ z ∈ Icc (0 : ℝ) 1 := fun hz ↦
  (hP (q :: replicaTail p q) σ).2 z hz

theorem replicaWeight_continuousOn {p : SpinGlass.BP.GRID0.Trial V} {q : ℝ} {σ : SpinGlass.Config V}
    (hP : SpinGlass.BP.GK.ContinuousContinuationProbabilities V p.law) :
    ContinuousOn (replicaWeight p q σ) (Ici 0 ×ˢ univ) :=
  (hP (q :: replicaTail p q) σ).1

theorem replicaPairAverage_continuousOn {p : SpinGlass.BP.GRID0.Trial V} {q : ℝ}
    (hH : SpinGlass.BP.GK.ContinuousHistoryMean V p.law)
    (hP : SpinGlass.BP.GK.ContinuousContinuationProbabilities V p.law)
    (k : SpinGlass.Config V × SpinGlass.Config V) :
    ContinuousOn (replicaPairAverage p q k) {v | v.Feasible} := by
  have hG : ContinuousOn (fun z : ℝ × ((SpinGlass.Bond V → ℝ) × (V → ℝ)) ↦
      replicaWeight p q k.1 z * replicaWeight p q k.2 z) (Ici 0 ×ˢ univ) :=
    (replicaWeight_continuousOn (σ := k.1) hP).mul (replicaWeight_continuousOn (σ := k.2) hP)
  have hbound : ∀ z ∈ Ici (0 : ℝ) ×ˢ univ,
      |replicaWeight p q k.1 z * replicaWeight p q k.2 z| ≤ 1 := by
    intro z hz
    have h1 := replicaWeight_mem (p := p) (q := q) (σ := k.1) hP hz
    have h2 := replicaWeight_mem (p := p) (q := q) (σ := k.2) hP hz
    rw [abs_of_nonneg (mul_nonneg h1.1 h2.1)]
    nlinarith [h1.1, h1.2, h2.1, h2.2]
  obtain ⟨hJc, hJb⟩ := hH (replicaTail p q) (replicaEarlier p q)
    (fun z ↦ replicaWeight p q k.1 z * replicaWeight p q k.2 z) hG 1 hbound
  exact disorder_integral_continuousOn (replicaPairHistory p q k) hJc
    (fun z hz ↦ hJb z hz)

theorem replicaAt_eq {p : SpinGlass.BP.GRID0.Trial V} {q : ℝ}
    (hH : SpinGlass.BP.GK.ContinuousHistoryMean V p.law)
    (hP : SpinGlass.BP.GK.ContinuousContinuationProbabilities V p.law)
    (f : SpinGlass.BP.GRID0.Variances V → SpinGlass.Config V → SpinGlass.Config V → ℝ)
    (v : SpinGlass.BP.GRID0.Variances V) (hv : v.Feasible) :
    ({ p with variances := v } : SpinGlass.BP.GRID0.Trial V).replicaAt q (f v) =
      ∑ k : SpinGlass.Config V × SpinGlass.Config V, f v k.1 k.2 * replicaPairAverage p q k v := by
  have hv' : (∀ e, 0 ≤ v.1 e) ∧ 0 ≤ v.2.1 ∧ 0 ≤ v.2.2 := hv
  have hc : 0 ≤ v.2.1 := hv'.2.1
  have hg : ∀ k ∈ (Finset.univ : Finset (SpinGlass.Config V × SpinGlass.Config V)),
      ContinuousOn (fun z : ℝ × ((SpinGlass.Bond V → ℝ) × (V → ℝ)) ↦
          replicaWeight p q k.1 z * replicaWeight p q k.2 z) (Ici 0 ×ˢ univ) ∧
        ∃ M : ℝ, ∀ z ∈ Ici (0 : ℝ) ×ˢ univ, |replicaWeight p q k.1 z * replicaWeight p q k.2 z| ≤ M := by
    intro k _
    refine ⟨(replicaWeight_continuousOn (σ := k.1) hP).mul
      (replicaWeight_continuousOn (σ := k.2) hP), 1, fun z hz ↦ ?_⟩
    have h1 := replicaWeight_mem (p := p) (q := q) (σ := k.1) hP hz
    have h2 := replicaWeight_mem (p := p) (q := q) (σ := k.2) hP hz
    rw [abs_of_nonneg (mul_nonneg h1.1 h2.1)]
    nlinarith [h1.1, h1.2, h2.1, h2.2]

  have hfun : ∀ (c : ℝ) (b : SpinGlass.Bond V → ℝ) (x : V → ℝ),
      (∑ σ : SpinGlass.Config V, ∑ τ : SpinGlass.Config V,
        replicaWeight p q σ (c, b, x) * replicaWeight p q τ (c, b, x) * f v σ τ) =
      ∑ k : SpinGlass.Config V × SpinGlass.Config V, f v k.1 k.2 *
        (replicaWeight p q k.1 (c, b, x) * replicaWeight p q k.2 (c, b, x)) := by
    intro c b x
    rw [Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun σ _ ↦ Finset.sum_congr rfl fun τ _ ↦ by ring
  have hω : ∀ ω : SpinGlass.Disorder V,
      SpinGlass.gridHistoryMean (fun e ↦ ω (Sum.inl e)) v.2.1 p.law (replicaTail p q)
        (fun x ↦ ∑ σ : SpinGlass.Config V, ∑ τ : SpinGlass.Config V,
          SpinGlass.gridContinuationMean (fun e ↦ ω (Sum.inl e)) v.2.1 p.law
              (fun ρ ↦ if ρ = σ then 1 else 0) (q :: replicaTail p q) x *
            SpinGlass.gridContinuationMean (fun e ↦ ω (Sum.inl e)) v.2.1 p.law
              (fun ρ ↦ if ρ = τ then 1 else 0) (q :: replicaTail p q) x * f v σ τ)
        (replicaEarlier p q) (fun i ↦ SpinGlass.fieldValue ω i) =
      ∑ k : SpinGlass.Config V × SpinGlass.Config V, f v k.1 k.2 *
        replicaPairHistory p q k (v.2.1, (fun e ↦ ω (Sum.inl e)), fun i ↦ ω (Sum.inr i)) := by
    intro ω
    have h1 := gridHistoryMean_linear hH hc (fun e ↦ ω (Sum.inl e)) (replicaTail p q)
      (Finset.univ : Finset (SpinGlass.Config V × SpinGlass.Config V))
      (fun k ↦ f v k.1 k.2)
      (fun k z ↦ replicaWeight p q k.1 z * replicaWeight p q k.2 z) hg
      (replicaEarlier p q) (fun i ↦ SpinGlass.fieldValue ω i)
    have hfun' : (fun x : V → ℝ ↦ ∑ σ : SpinGlass.Config V, ∑ τ : SpinGlass.Config V,
        SpinGlass.gridContinuationMean (fun e ↦ ω (Sum.inl e)) v.2.1 p.law
            (fun ρ ↦ if ρ = σ then 1 else 0) (q :: replicaTail p q) x *
          SpinGlass.gridContinuationMean (fun e ↦ ω (Sum.inl e)) v.2.1 p.law
            (fun ρ ↦ if ρ = τ then 1 else 0) (q :: replicaTail p q) x * f v σ τ) =
        fun x ↦ ∑ k : SpinGlass.Config V × SpinGlass.Config V, f v k.1 k.2 *
          (replicaWeight p q k.1 (v.2.1, (fun e ↦ ω (Sum.inl e)), x) *
            replicaWeight p q k.2 (v.2.1, (fun e ↦ ω (Sum.inl e)), x)) :=
      funext fun x ↦ hfun v.2.1 (fun e ↦ ω (Sum.inl e)) x
    rw [hfun']
    rw [h1]
    rfl
  have hint : ∀ k : SpinGlass.Config V × SpinGlass.Config V,
      Integrable (fun ω : SpinGlass.Disorder V ↦
        replicaPairHistory p q k (v.2.1, (fun e ↦ ω (Sum.inl e)), fun i ↦ ω (Sum.inr i)))
        (SpinGlass.gridDisorderLaw v.1 v.2.2) := by
    intro k
    obtain ⟨hJc, hJb⟩ := hH (replicaTail p q) (replicaEarlier p q)
      (fun z ↦ replicaWeight p q k.1 z * replicaWeight p q k.2 z)
      ((replicaWeight_continuousOn (σ := k.1) hP).mul (replicaWeight_continuousOn (σ := k.2) hP))
      1 (fun z hz ↦ by
        have h1 := replicaWeight_mem (p := p) (q := q) (σ := k.1) hP hz
        have h2 := replicaWeight_mem (p := p) (q := q) (σ := k.2) hP hz
        rw [abs_of_nonneg (mul_nonneg h1.1 h2.1)]
        nlinarith [h1.1, h1.2, h2.1, h2.2])
    exact disorder_integrable (replicaPairHistory p q k) hJc (fun z hz ↦ hJb z hz) hc v.1 v.2.2
  have hrep : ({ p with variances := v } : SpinGlass.BP.GRID0.Trial V).replicaAt q (f v) =
      ∫ ω : SpinGlass.Disorder V, ∑ k : SpinGlass.Config V × SpinGlass.Config V,
        f v k.1 k.2 * replicaPairHistory p q k (v.2.1, (fun e ↦ ω (Sum.inl e)), fun i ↦ ω (Sum.inr i))
        ∂(SpinGlass.gridDisorderLaw v.1 v.2.2) := by
    unfold SpinGlass.BP.GRID0.Trial.replicaAt SpinGlass.finiteGridReplicaMean
    exact integral_congr_ae (Eventually.of_forall hω)
  rw [hrep, integral_finsetSum _ (fun k _ ↦ (hint k).const_mul (f v k.1 k.2))]
  exact Finset.sum_congr rfl fun k _ ↦ integral_const_mul _ _

end Main

section Theorem

theorem main : SpinGlass.BP.GK.ReplicaVarianceContinuity := by
  intro V _ p _hp hH hP q _hq f hf
  have hsum : ContinuousOn (fun v : SpinGlass.BP.GRID0.Variances V ↦
      ∑ k : SpinGlass.Config V × SpinGlass.Config V, f v k.1 k.2 * replicaPairAverage p q k v)
      {v | v.Feasible} :=
    continuousOn_finsetSum Finset.univ fun k _ ↦
      (hf k.1 k.2).mul (replicaPairAverage_continuousOn hH hP k)
  exact hsum.congr fun v hv ↦ replicaAt_eq hH hP f v hv

end Theorem

end

end SpinGlass.W.GK051
