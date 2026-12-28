-- Modified for this formalization. See THIRD_PARTY_NOTICES.md.
module

/- SPDX-License-Identifier: Apache-2.0 -/

public import Parisi.Vendor.Scalar.SpinGlassOrder.BP.GK.Statements
public import Parisi.Vendor.Spin.SpinGlassOrder.Interpolation

@[expose] public section

set_option autoImplicit false

namespace SpinGlass.W.GK046

open Filter MeasureTheory Set Topology
open scoped Classical

noncomputable section

instance standardNormal_isProbabilityMeasure : IsProbabilityMeasure SpinGlass.standardNormal := by
  unfold SpinGlass.standardNormal
  infer_instance

instance standardGaussianVector_isProbabilityMeasure (V : Type) [Fintype V] :
    IsProbabilityMeasure (SpinGlass.standardGaussianVector V) := by
  unfold SpinGlass.standardGaussianVector
  infer_instance

abbrev Coef (V : Type) := SpinGlass.BP.GK.Coefficients V

abbrev varDomain (V : Type) [Fintype V] : Set (ℝ × Coef V) := Ici (0 : ℝ) ×ˢ univ

def gridU (V : Type) [Fintype V] (ν : SpinGlass.OrderParameter) (levels : List ℝ) :
    ℝ × Coef V → ℝ :=
  fun z ↦ SpinGlass.finiteGridValue z.2.1 z.1 ν levels z.2.2

theorem shift_norm_le {V : Type} [Fintype V] (s : ℝ) (x z : V → ℝ) :
    ‖(fun i ↦ x i + s * z i)‖ ≤ ‖x‖ + |s| * ‖z‖ := by
  have hfun : (fun i ↦ x i + s * z i) = x + s • z := by
    funext i
    simp [smul_eq_mul]
  rw [hfun]
  calc ‖x + s • z‖ ≤ ‖x‖ + ‖s • z‖ := norm_add_le _ _
    _ = ‖x‖ + |s| * ‖z‖ := by rw [norm_smul, Real.norm_eq_abs]

theorem heatBound {V : Type} [Fintype V] (d : ℝ) (Ψ : ℝ × Coef V → ℝ)
    (hΨb : ∀ R B : ℝ, 0 ≤ R → 0 ≤ B → ∃ A D : ℝ, 0 ≤ A ∧ 0 ≤ D ∧
      ∀ c ∈ Icc (0 : ℝ) R, ∀ b : Bond V → ℝ, ‖b‖ ≤ B → ∀ y : V → ℝ,
        |Ψ (c, (b, y))| ≤ D * Real.exp (A * ‖y‖))
    (R B X : ℝ) (hR : 0 ≤ R) (hB : 0 ≤ B) (_hX : 0 ≤ X) :
    ∃ A D : ℝ, 0 ≤ A ∧ 0 ≤ D ∧ ∀ c ∈ Icc (0 : ℝ) R, ∀ b : Bond V → ℝ, ‖b‖ ≤ B →
      ∀ x : V → ℝ, ‖x‖ ≤ X → ∀ z : V → ℝ,
        |Ψ (c, (b, fun i ↦ x i + Real.sqrt (c * d) * z i))| ≤ D * Real.exp (A * ‖z‖) := by
  obtain ⟨A₀, D₀, hA₀, hD₀, h⟩ := hΨb R B hR hB
  set S : ℝ := Real.sqrt (R * |d|) with hS
  refine ⟨A₀ * S, D₀ * Real.exp (A₀ * X), mul_nonneg hA₀ (Real.sqrt_nonneg _),
    mul_nonneg hD₀ (Real.exp_pos _).le, ?_⟩
  intro c hc b hb x hx z
  have hsq : Real.sqrt (c * d) ≤ S := by
    apply Real.sqrt_le_sqrt
    have h1 : c * d ≤ c * |d| := mul_le_mul_of_nonneg_left (le_abs_self d) hc.1
    have h2 : c * |d| ≤ R * |d| := mul_le_mul_of_nonneg_right hc.2 (abs_nonneg d)
    linarith
  have habs : |Real.sqrt (c * d)| ≤ S := by
    rw [abs_of_nonneg (Real.sqrt_nonneg _)]
    exact hsq
  have hy : ‖(fun i ↦ x i + Real.sqrt (c * d) * z i)‖ ≤ X + S * ‖z‖ := by
    have h1 := shift_norm_le (Real.sqrt (c * d)) x z
    have h2 : |Real.sqrt (c * d)| * ‖z‖ ≤ S * ‖z‖ :=
      mul_le_mul_of_nonneg_right habs (norm_nonneg z)
    linarith
  calc |Ψ (c, (b, fun i ↦ x i + Real.sqrt (c * d) * z i))|
      ≤ D₀ * Real.exp (A₀ * ‖(fun i ↦ x i + Real.sqrt (c * d) * z i)‖) := h c hc b hb _
    _ ≤ D₀ * Real.exp (A₀ * (X + S * ‖z‖)) := by
        apply mul_le_mul_of_nonneg_left _ hD₀
        apply Real.exp_le_exp.2
        exact mul_le_mul_of_nonneg_left hy hA₀
    _ = D₀ * Real.exp (A₀ * X) * Real.exp ((A₀ * S) * ‖z‖) := by
        rw [show A₀ * (X + S * ‖z‖) = A₀ * X + (A₀ * S) * ‖z‖ by ring, Real.exp_add]
        ring

theorem heatProps {V : Type} [Fintype V] (hG : SpinGlass.BP.GK.GaussianExponentialMoment)
    (d : ℝ) (Ψ : ℝ × Coef V → ℝ) (hΨc : ContinuousOn Ψ (varDomain V))
    (hΨb : ∀ R B : ℝ, 0 ≤ R → 0 ≤ B → ∃ A D : ℝ, 0 ≤ A ∧ 0 ≤ D ∧
      ∀ c ∈ Icc (0 : ℝ) R, ∀ b : Bond V → ℝ, ‖b‖ ≤ B → ∀ y : V → ℝ,
        |Ψ (c, (b, y))| ≤ D * Real.exp (A * ‖y‖)) :
    (∀ p ∈ varDomain V, Integrable
        (fun z : V → ℝ ↦ Ψ (p.1, (p.2.1, fun i ↦ p.2.2 i + Real.sqrt (p.1 * d) * z i)))
        (SpinGlass.standardGaussianVector V)) ∧
    ContinuousOn (fun p : ℝ × Coef V ↦ ∫ z, Ψ (p.1, (p.2.1, fun i ↦ p.2.2 i + Real.sqrt (p.1 * d) * z i))
      ∂SpinGlass.standardGaussianVector V) (varDomain V) := by
  have hcontz : ∀ p ∈ varDomain V, Continuous
      (fun z : V → ℝ ↦ Ψ (p.1, (p.2.1, fun i ↦ p.2.2 i + Real.sqrt (p.1 * d) * z i))) := by
    intro p hp
    have hmap : Continuous (fun z : V → ℝ ↦
        ((p.1, (p.2.1, fun i ↦ p.2.2 i + Real.sqrt (p.1 * d) * z i)) : ℝ × Coef V)) := by
      refine Continuous.prodMk continuous_const (Continuous.prodMk continuous_const ?_)
      exact continuous_pi fun i ↦ continuous_const.add (continuous_const.mul (continuous_apply i))
    exact hΨc.comp_continuous hmap (fun z ↦ ⟨hp.1, mem_univ _⟩)
  have hint : ∀ p ∈ varDomain V, Integrable
      (fun z : V → ℝ ↦ Ψ (p.1, (p.2.1, fun i ↦ p.2.2 i + Real.sqrt (p.1 * d) * z i)))
      (SpinGlass.standardGaussianVector V) := by
    intro p hp
    obtain ⟨A, D, hA, hD, hb⟩ := heatBound d Ψ hΨb p.1 ‖p.2.1‖ ‖p.2.2‖ hp.1 (norm_nonneg _)
      (norm_nonneg _)
    have hG' : Integrable (fun z : V → ℝ ↦ D * Real.exp (A * ‖z‖))
        (SpinGlass.standardGaussianVector V) := (hG V A).const_mul D
    refine Integrable.mono' hG' (hcontz p hp).aestronglyMeasurable (ae_of_all _ fun z ↦ ?_)
    rw [Real.norm_eq_abs]
    exact hb p.1 ⟨hp.1, le_rfl⟩ p.2.1 le_rfl p.2.2 le_rfl z
  refine ⟨hint, ?_⟩
  intro p0 hp0
  have hp0' : (0 : ℝ) ≤ p0.1 := hp0.1
  obtain ⟨A, D, hA, hD, hb⟩ := heatBound d Ψ hΨb (p0.1 + 1) (‖p0.2.1‖ + 1) (‖p0.2.2‖ + 1)
    (by linarith) (by positivity) (by positivity)
  have hev : ∀ᶠ p in 𝓝 p0, p.1 < p0.1 + 1 ∧ ‖p.2.1‖ < ‖p0.2.1‖ + 1 ∧ ‖p.2.2‖ < ‖p0.2.2‖ + 1 := by
    have h1 : ∀ᶠ p in 𝓝 p0, p.1 < p0.1 + 1 :=
      continuous_fst.continuousAt.eventually_lt continuousAt_const (by show p0.1 < p0.1 + 1; linarith)
    have h2 : ∀ᶠ p in 𝓝 p0, ‖p.2.1‖ < ‖p0.2.1‖ + 1 :=
      (continuous_norm.comp (continuous_fst.comp continuous_snd)).continuousAt.eventually_lt
        continuousAt_const (by show ‖p0.2.1‖ < ‖p0.2.1‖ + 1; linarith)
    have h3 : ∀ᶠ p in 𝓝 p0, ‖p.2.2‖ < ‖p0.2.2‖ + 1 :=
      (continuous_norm.comp (continuous_snd.comp continuous_snd)).continuousAt.eventually_lt
        continuousAt_const (by show ‖p0.2.2‖ < ‖p0.2.2‖ + 1; linarith)
    exact h1.and (h2.and h3)
  have hev' := hev.filter_mono (nhdsWithin_le_nhds (s := varDomain V))
  refine continuousWithinAt_of_dominated (bound := fun z : V → ℝ ↦ D * Real.exp (A * ‖z‖))
    ?_ ?_ ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with p hp
    exact (hcontz p hp).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin, hev'] with p hp hpb
    refine ae_of_all _ fun z ↦ ?_
    rw [Real.norm_eq_abs]
    exact hb p.1 ⟨hp.1, hpb.1.le⟩ p.2.1 hpb.2.1.le p.2.2 hpb.2.2.le z
  · exact (hG V A).const_mul D
  · refine ae_of_all _ fun z ↦ ?_
    have hmem : ((p0.1, (p0.2.1, fun i ↦ p0.2.2 i + Real.sqrt (p0.1 * d) * z i)) :
        ℝ × Coef V) ∈ varDomain V := ⟨hp0.1, mem_univ _⟩
    have hf : ContinuousWithinAt
        (fun p : ℝ × Coef V ↦ (p.1, (p.2.1, fun i ↦ p.2.2 i + Real.sqrt (p.1 * d) * z i)))
        (varDomain V) p0 := by
      refine Continuous.continuousWithinAt ?_
      refine Continuous.prodMk continuous_fst (Continuous.prodMk (continuous_fst.comp continuous_snd) ?_)
      exact continuous_pi fun i ↦ ((continuous_apply i).comp (continuous_snd.comp continuous_snd)).add
        ((Real.continuous_sqrt.comp (continuous_fst.mul continuous_const)).mul continuous_const)
    exact ContinuousWithinAt.comp (g := Ψ) (f := fun p : ℝ × Coef V ↦
      (p.1, (p.2.1, fun i ↦ p.2.2 i + Real.sqrt (p.1 * d) * z i))) (x := p0) (hΨc _ hmem) hf
      (fun p hp ↦ ⟨hp.1, mem_univ _⟩)

theorem heat_pos {V : Type} [Fintype V] (f : (V → ℝ) → ℝ) (hf : ∀ z, 0 < f z)
    (hint : Integrable f (SpinGlass.standardGaussianVector V)) :
    0 < ∫ z, f z ∂SpinGlass.standardGaussianVector V := by
  rw [integral_pos_iff_support_of_nonneg (fun z ↦ (hf z).le) hint]
  have hs : Function.support f = univ := Set.eq_univ_of_forall fun z ↦ (hf z).ne'
  rw [hs, measure_univ]
  norm_num

theorem growth_linear {V : Type} [Fintype V] {C B : ℝ} {b : Bond V → ℝ} {y : V → ℝ}
    (hb : ‖b‖ ≤ B) (hC : 0 ≤ C) {U : ℝ} (hU : |U| ≤ C * (1 + ‖((b, y) : Coef V)‖)) :
    |U| ≤ C * (1 + B) + C * ‖y‖ := by
  have hB0 : 0 ≤ B := (norm_nonneg b).trans hb
  have hn : ‖((b, y) : Coef V)‖ ≤ B + ‖y‖ := by
    rw [Prod.norm_def]
    exact max_le (by linarith [norm_nonneg y]) (by show ‖y‖ ≤ B + ‖y‖; linarith [norm_nonneg y])
  have h2 : C * (1 + ‖((b, y) : Coef V)‖) ≤ C * (1 + B) + C * ‖y‖ := by
    nlinarith [norm_nonneg y]
  linarith

theorem growthOfCont {V : Type} [Fintype V] (ν : SpinGlass.OrderParameter) (levels : List ℝ)
    (hL : ∀ c : ℝ, SpinGlass.BP.GK.GridValueLipschitz V c ν levels)
    (hcont : ContinuousOn (gridU V ν levels) (varDomain V)) :
    ∀ R : ℝ, 0 ≤ R → ∃ C : ℝ, 0 ≤ C ∧ ∀ c ∈ Icc (0 : ℝ) R, ∀ bx : Coef V,
      |gridU V ν levels (c, bx)| ≤ C * (1 + ‖bx‖) := by
  intro R hR
  have hdiff : ∀ c : ℝ, ∀ bx : Coef V,
      |gridU V ν levels (c, bx) - gridU V ν levels (c, 0)| ≤
        ((Fintype.card (Bond V) + Fintype.card V : NNReal) : ℝ) * ‖bx‖ := by
    intro c bx
    have h := (hL c).1.dist_le_mul bx 0
    rw [Real.dist_eq, dist_zero_right] at h
    exact h
  have hcpt : IsCompact (Icc (0 : ℝ) R ×ˢ ({0} : Set (Coef V))) :=
    isCompact_Icc.prod isCompact_singleton
  have hsub : Icc (0 : ℝ) R ×ˢ ({0} : Set (Coef V)) ⊆ varDomain V :=
    fun p hp ↦ ⟨hp.1.1, mem_univ _⟩
  obtain ⟨M, hM⟩ := hcpt.exists_bound_of_continuousOn (hcont.mono hsub)
  have hK0 : (0 : ℝ) ≤ ((Fintype.card (Bond V) + Fintype.card V : NNReal) : ℝ) :=
    NNReal.coe_nonneg _
  refine ⟨max M 0 + ((Fintype.card (Bond V) + Fintype.card V : NNReal) : ℝ), by
    have := le_max_right M 0
    linarith, ?_⟩
  intro c hc bx
  have hM0 : |gridU V ν levels (c, 0)| ≤ M := by
    have h := hM (c, 0) ⟨hc, mem_singleton _⟩
    rwa [Real.norm_eq_abs] at h
  have hd := hdiff c bx
  have htri : |gridU V ν levels (c, bx)| ≤ M + ((Fintype.card (Bond V) + Fintype.card V : NNReal) : ℝ) * ‖bx‖ := by
    obtain ⟨h1, h2⟩ := abs_le.1 hM0
    obtain ⟨h3, h4⟩ := abs_le.1 hd
    exact abs_le.2 ⟨by linarith, by linarith⟩
  have hmx : M ≤ max M 0 := le_max_left _ _
  have hm0 : (0 : ℝ) ≤ max M 0 := le_max_right _ _
  have hn := norm_nonneg bx
  nlinarith [mul_nonneg hm0 hn, mul_nonneg hK0 hn]

theorem growthAbs {V : Type} [Fintype V] (ν : SpinGlass.OrderParameter) (levels : List ℝ)
    (hgrow : ∀ R : ℝ, 0 ≤ R → ∃ C : ℝ, 0 ≤ C ∧ ∀ c ∈ Icc (0 : ℝ) R, ∀ bx : Coef V,
      |gridU V ν levels (c, bx)| ≤ C * (1 + ‖bx‖))
    (R B : ℝ) (hR : 0 ≤ R) :
    ∃ A D : ℝ, 0 ≤ A ∧ 0 ≤ D ∧ ∀ c ∈ Icc (0 : ℝ) R, ∀ b : Bond V → ℝ, ‖b‖ ≤ B →
      ∀ y : V → ℝ, |gridU V ν levels (c, (b, y))| ≤ D * Real.exp (A * ‖y‖) := by
  obtain ⟨C, hC, hU⟩ := hgrow R hR
  refine ⟨C, Real.exp (C * (1 + B)), hC, (Real.exp_pos _).le, ?_⟩
  intro c hc b hb y
  have h1 := growth_linear hb hC (hU c hc (b, y))
  calc |gridU V ν levels (c, (b, y))| ≤ C * (1 + B) + C * ‖y‖ := h1
    _ ≤ Real.exp (C * (1 + B) + C * ‖y‖) := by linarith [Real.add_one_le_exp (C * (1 + B) + C * ‖y‖)]
    _ = Real.exp (C * (1 + B)) * Real.exp (C * ‖y‖) := Real.exp_add _ _

theorem growthExp {V : Type} [Fintype V] (ν : SpinGlass.OrderParameter) (levels : List ℝ)
    (hgrow : ∀ R : ℝ, 0 ≤ R → ∃ C : ℝ, 0 ≤ C ∧ ∀ c ∈ Icc (0 : ℝ) R, ∀ bx : Coef V,
      |gridU V ν levels (c, bx)| ≤ C * (1 + ‖bx‖))
    (a : ℝ) (R B : ℝ) (hR : 0 ≤ R) :
    ∃ A D : ℝ, 0 ≤ A ∧ 0 ≤ D ∧ ∀ c ∈ Icc (0 : ℝ) R, ∀ b : Bond V → ℝ, ‖b‖ ≤ B →
      ∀ y : V → ℝ, |Real.exp (a * gridU V ν levels (c, (b, y)))| ≤ D * Real.exp (A * ‖y‖) := by
  obtain ⟨C, hC, hU⟩ := hgrow R hR
  refine ⟨|a| * C, Real.exp (|a| * C * (1 + B)), mul_nonneg (abs_nonneg a) hC,
    (Real.exp_pos _).le, ?_⟩
  intro c hc b hb y
  have h1 := growth_linear hb hC (hU c hc (b, y))
  have h2 : a * gridU V ν levels (c, (b, y)) ≤ |a| * (C * (1 + B) + C * ‖y‖) := by
    calc a * gridU V ν levels (c, (b, y)) ≤ |a * gridU V ν levels (c, (b, y))| := le_abs_self _
      _ = |a| * |gridU V ν levels (c, (b, y))| := abs_mul _ _
      _ ≤ |a| * (C * (1 + B) + C * ‖y‖) := mul_le_mul_of_nonneg_left h1 (abs_nonneg a)
  rw [abs_of_pos (Real.exp_pos _)]
  calc Real.exp (a * gridU V ν levels (c, (b, y)))
      ≤ Real.exp (|a| * (C * (1 + B) + C * ‖y‖)) := Real.exp_le_exp.2 h2
    _ = Real.exp (|a| * C * (1 + B)) * Real.exp (|a| * C * ‖y‖) := by
        rw [← Real.exp_add]; congr 1; ring

theorem contLog (V : Type) [Fintype V] :
    ContinuousOn (fun z : ℝ × Coef V ↦
      Real.log (SpinGlass.finitePartition (Sum.elim z.2.1 z.2.2))) (varDomain V) := by
  have hcs : Continuous (fun bx : Coef V ↦ (Sum.elim bx.1 bx.2 : Bond V ⊕ V → ℝ)) := by
    apply continuous_pi
    intro i
    cases i with
    | inl e => simp only [Sum.elim_inl]; fun_prop
    | inr x => simp only [Sum.elim_inr]; fun_prop
  have hP : Continuous (fun ω : Bond V ⊕ V → ℝ ↦ SpinGlass.finitePartition ω) := by
    unfold SpinGlass.finitePartition SpinGlass.finiteExponent SpinGlass.fieldValue
    fun_prop
  have hlog : Continuous (fun bx : Coef V ↦
      Real.log (SpinGlass.finitePartition (Sum.elim bx.1 bx.2))) :=
    Continuous.log (hP.comp hcs) (fun bx ↦ (SpinGlass.finitePartition_pos _).ne')
  have hlogz : Continuous (fun z : ℝ × Coef V ↦
      Real.log (SpinGlass.finitePartition (Sum.elim z.2.1 z.2.2))) := hlog.comp continuous_snd
  exact hlogz.continuousOn

theorem contNil (V : Type) [Fintype V] (ν : SpinGlass.OrderParameter) :
    ContinuousOn (gridU V ν []) (varDomain V) :=
  contLog V

theorem contSingle (V : Type) [Fintype V] (ν : SpinGlass.OrderParameter) (q : ℝ) :
    ContinuousOn (gridU V ν [q]) (varDomain V) :=
  contLog V

theorem contStep {V : Type} [Fintype V] (hG : SpinGlass.BP.GK.GaussianExponentialMoment)
    (ν : SpinGlass.OrderParameter) (q r : ℝ) (t : List ℝ)
    (hLt : ∀ c : ℝ, SpinGlass.BP.GK.GridValueLipschitz V c ν (r :: t))
    (ih : ContinuousOn (gridU V ν (r :: t)) (varDomain V)) :
    ContinuousOn (gridU V ν (q :: r :: t)) (varDomain V) := by
  have hgrow := growthOfCont ν (r :: t) hLt ih
  by_cases ha : 0 < SpinGlass.cumulative ν q
  · have hΨc : ContinuousOn (fun w : ℝ × Coef V ↦
        Real.exp (SpinGlass.cumulative ν q * gridU V ν (r :: t) w)) (varDomain V) :=
      Real.continuous_exp.comp_continuousOn (continuousOn_const.mul ih)
    have hΨb : ∀ R B : ℝ, 0 ≤ R → 0 ≤ B → ∃ A D : ℝ, 0 ≤ A ∧ 0 ≤ D ∧
        ∀ c ∈ Icc (0 : ℝ) R, ∀ b : Bond V → ℝ, ‖b‖ ≤ B → ∀ y : V → ℝ,
          |Real.exp (SpinGlass.cumulative ν q * gridU V ν (r :: t) (c, (b, y)))| ≤
            D * Real.exp (A * ‖y‖) :=
      fun R B hR _ ↦ growthExp ν (r :: t) hgrow _ R B hR
    obtain ⟨hint, hcont⟩ := heatProps hG (r - q) _ hΨc hΨb
    have heq : gridU V ν (q :: r :: t) = fun p : ℝ × Coef V ↦
        (SpinGlass.cumulative ν q)⁻¹ * Real.log (∫ z, Real.exp (SpinGlass.cumulative ν q *
          gridU V ν (r :: t) (p.1, (p.2.1, fun i ↦ p.2.2 i + Real.sqrt (p.1 * (r - q)) * z i)))
          ∂SpinGlass.standardGaussianVector V) := by
      funext p
      simp only [gridU, SpinGlass.finiteGridValue, ha, ↓reduceIte, SpinGlass.gridHeat]
    rw [heq]
    refine ContinuousOn.mul continuousOn_const (ContinuousOn.log hcont ?_)
    intro p hp
    exact (heat_pos _ (fun z ↦ Real.exp_pos _) (hint p hp)).ne'
  · have hΨb : ∀ R B : ℝ, 0 ≤ R → 0 ≤ B → ∃ A D : ℝ, 0 ≤ A ∧ 0 ≤ D ∧
        ∀ c ∈ Icc (0 : ℝ) R, ∀ b : Bond V → ℝ, ‖b‖ ≤ B → ∀ y : V → ℝ,
          |gridU V ν (r :: t) (c, (b, y))| ≤ D * Real.exp (A * ‖y‖) :=
      fun R B hR _ ↦ growthAbs ν (r :: t) hgrow R B hR
    have heq : gridU V ν (q :: r :: t) = fun p : ℝ × Coef V ↦
        ∫ z, gridU V ν (r :: t) (p.1, (p.2.1, fun i ↦ p.2.2 i + Real.sqrt (p.1 * (r - q)) * z i))
          ∂SpinGlass.standardGaussianVector V := by
      funext p
      simp only [gridU, SpinGlass.finiteGridValue, ha, ↓reduceIte, SpinGlass.gridHeat]
    rw [heq]
    exact (heatProps hG (r - q) (gridU V ν (r :: t)) ih hΨb).2

theorem gridU_cont_all {V : Type} [Fintype V] (hG : SpinGlass.BP.GK.GaussianExponentialMoment)
    (ν : SpinGlass.OrderParameter)
    (hL : ∀ (c : ℝ) (levels : List ℝ), SpinGlass.BP.GK.GridValueLipschitz V c ν levels)
    (levels : List ℝ) : ContinuousOn (gridU V ν levels) (varDomain V) := by
  induction levels with
  | nil => exact contNil V ν
  | cons q t ih =>
    cases t with
    | nil => exact contSingle V ν q
    | cons r t' => exact contStep hG ν q r t' (fun c ↦ hL c (r :: t')) ih

end

theorem main : SpinGlass.BP.GK.RecursionVarianceContinuity := by
  intro hG hL V _ ν levels
  have hcont : ContinuousOn (gridU V ν levels) (varDomain V) :=
    gridU_cont_all hG ν (fun c l ↦ hL V c ν l) levels
  exact ⟨hcont, growthOfCont ν levels (fun c ↦ hL V c ν levels) hcont⟩

end SpinGlass.W.GK046
