-- Modified for this formalization. See THIRD_PARTY_NOTICES.md.
module

/- SPDX-License-Identifier: Apache-2.0 -/

public import Parisi.Vendor.Scalar.SpinGlassOrder.BP.GK.Statements
public import Parisi.Vendor.Spin.SpinGlassOrder.Interpolation

@[expose] public section

set_option autoImplicit false

namespace SpinGlass.W.GK040

open MeasureTheory ProbabilityTheory Set
open SpinGlass SpinGlass.BP.GK
open scoped ENNReal Classical

noncomputable section

section Measurability

instance isProbability_gridDisorderLaw (V : Type) [Fintype V] (M : Bond V → ℝ) (γ : ℝ) :
    IsProbabilityMeasure (gridDisorderLaw M γ) := by
  unfold gridDisorderLaw; infer_instance

instance isProbability_standardNormal : IsProbabilityMeasure standardNormal := by
  unfold standardNormal; infer_instance

instance isProbability_standardGaussianVector (I : Type) [Fintype I] :
    IsProbabilityMeasure (standardGaussianVector I) := by
  unfold standardGaussianVector; infer_instance

instance isProbability_gaussianRows (V : Type) [Fintype V] (n : ℕ) :
    IsProbabilityMeasure (gaussianRows V n) := by
  unfold gaussianRows; infer_instance

variable {V : Type} [Fintype V]

theorem measurable_finitePartition :
    Measurable (fun ω : Disorder V ↦ finitePartition ω) := by
  unfold finitePartition finiteExponent fieldValue
  fun_prop

theorem measurable_finiteExponent (σ : Config V) :
    Measurable (fun ω : Disorder V ↦ finiteExponent ω σ) := by
  unfold finiteExponent fieldValue
  fun_prop

omit [Fintype V] in
theorem measurable_sumElim {α : Type} [MeasurableSpace α] {f : α → Bond V → ℝ}
    {g : α → V → ℝ} (hf : Measurable f) (hg : Measurable g) :
    Measurable (fun a ↦ (Sum.elim (f a) (g a) : Disorder V)) := by
  refine Measurable.of_eval fun i ↦ ?_
  rcases i with e | x
  · exact (measurable_pi_apply e).comp hf
  · exact (measurable_pi_apply x).comp hg

theorem measurable_logPartition :
    Measurable (fun s : (Bond V → ℝ) × (V → ℝ) ↦
      Real.log (finitePartition (Sum.elim s.1 s.2))) :=
  Real.measurable_log.comp
    (measurable_finitePartition.comp (measurable_sumElim measurable_fst measurable_snd))

theorem measurable_gridHeat_param (ρ : ℝ) (G : ((Bond V → ℝ) × (V → ℝ)) × (V → ℝ) → ℝ)
    (hG : Measurable G) :
    Measurable (fun p : (Bond V → ℝ) × (V → ℝ) ↦ gridHeat ρ (fun y ↦ G (p, y)) p.2) := by
  have hm : Measurable (fun u : ((Bond V → ℝ) × (V → ℝ)) × (V → ℝ) ↦
      G (u.1, fun i ↦ u.1.2 i + Real.sqrt ρ * u.2 i)) := by
    refine hG.comp (measurable_fst.prodMk ?_)
    refine Measurable.of_eval fun i ↦ ?_
    exact ((measurable_pi_apply i).comp (measurable_snd.comp measurable_fst)).add
      (((measurable_pi_apply i).comp measurable_snd).const_mul _)
  unfold gridHeat
  exact (hm.stronglyMeasurable.integral_prod_right' (ν := standardGaussianVector V)).measurable

theorem measurable_finiteGridValue (c : ℝ) (ν : OrderParameter) :
    ∀ L : List ℝ, Measurable (fun s : (Bond V → ℝ) × (V → ℝ) ↦ finiteGridValue s.1 c ν L s.2)
  | [] => measurable_logPartition
  | [_] => measurable_logPartition
  | q :: r :: L => by
    have hIH : Measurable (fun s : (Bond V → ℝ) × (V → ℝ) ↦
        finiteGridValue s.1 c ν (r :: L) s.2) :=
      measurable_finiteGridValue c ν (r :: L)
    have hG : Measurable (fun t : ((Bond V → ℝ) × (V → ℝ)) × (V → ℝ) ↦
        Real.exp (cumulative ν q * finiteGridValue t.1.1 c ν (r :: L) t.2)) :=
      Real.measurable_exp.comp (measurable_const.mul
        (hIH.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)))
    have hG' : Measurable (fun t : ((Bond V → ℝ) × (V → ℝ)) × (V → ℝ) ↦
        finiteGridValue t.1.1 c ν (r :: L) t.2) :=
      hIH.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
    have hH1 := measurable_gridHeat_param (V := V) (c * (r - q)) _ hG
    have hH2 := measurable_gridHeat_param (V := V) (c * (r - q)) _ hG'
    simp only [finiteGridValue]
    by_cases hpos : 0 < cumulative ν q
    · simp only [hpos, ↓reduceIte]
      exact measurable_const.mul (Real.measurable_log.comp hH1)
    · simp only [hpos, ↓reduceIte]
      exact hH2

theorem measurable_recordedField (c : ℝ) (L : List ℝ) (k : ℕ) :
    Measurable (fun s : (V → ℝ) × (Fin (L.length - 1) → V → ℝ) ↦
      recordedField c L s.1 s.2 k) := by
  unfold recordedField
  refine measurable_fst.add ?_
  apply Finset.measurable_sum
  intro j _
  by_cases h : j.val < k
  · simp only [h, ↓reduceIte]
    exact Measurable.smul (M := ℝ) measurable_const
      ((measurable_pi_apply (X := fun _ : Fin (L.length - 1) ↦ V → ℝ) j).comp measurable_snd)
  · simp only [h, ↓reduceIte]
    exact measurable_const

omit [Fintype V] in
theorem measurable_fieldValue' :
    Measurable (fun d : Disorder V ↦ fieldValue d) :=
  Measurable.of_eval fun x ↦ measurable_pi_apply (Sum.inr x)

omit [Fintype V] in
theorem measurable_bondPart :
    Measurable (fun d : Disorder V ↦ fun e : Bond V ↦ d (Sum.inl e)) :=
  Measurable.of_eval fun e ↦ measurable_pi_apply (Sum.inl e)

theorem measurable_gridValue_path (c : ℝ) (ν : OrderParameter) (L M : List ℝ) (k : ℕ) :
    Measurable (fun u : Disorder V × (Fin (L.length - 1) → V → ℝ) ↦
      finiteGridValue (fun e ↦ u.1 (Sum.inl e)) c ν M
        (recordedField c L (fieldValue u.1) u.2 k)) := by
  have hpair : Measurable (fun u : Disorder V × (Fin (L.length - 1) → V → ℝ) ↦
      ((fun e ↦ u.1 (Sum.inl e)), recordedField c L (fieldValue u.1) u.2 k)) :=
    ((measurable_bondPart (V := V)).comp measurable_fst).prodMk
      ((measurable_recordedField (V := V) c L k).comp
        (((measurable_fieldValue' (V := V)).comp measurable_fst).prodMk measurable_snd))
  exact (measurable_finiteGridValue (V := V) c ν M).comp hpair

end Measurability

section Weights

variable {V : Type} [Fintype V]

def gkWgt (c : ℝ) (ν : OrderParameter) (L : List ℝ) (d : Disorder V)
    (ys : Fin (L.length - 1) → V → ℝ) (σ : Config V) : ℝ :=
  recordedPathWeight (fun e ↦ d (Sum.inl e)) c ν L (fieldValue d) ys σ

def gkWq (c : ℝ) (ν : OrderParameter) (L : List ℝ)
    (q : Disorder V × ((Fin (L.length - 1) → V → ℝ) × Config V)) : ℝ :=
  gkWgt c ν L q.1 q.2.1 q.2.2

theorem gkWgt_nonneg (c : ℝ) (ν : OrderParameter) (L : List ℝ) (d : Disorder V)
    (ys : Fin (L.length - 1) → V → ℝ) (σ : Config V) : 0 ≤ gkWgt c ν L d ys σ := by
  unfold gkWgt recordedPathWeight
  dsimp only
  exact mul_nonneg (Finset.prod_nonneg fun _ _ ↦ (Real.exp_pos _).le)
    (div_nonneg (Real.exp_pos _).le (finitePartition_pos _).le)

theorem measurable_path_factor (c : ℝ) (ν : OrderParameter) (L : List ℝ) (qq r : ℝ)
    (tail : List ℝ) (j : ℕ) :
    Measurable (fun u : Disorder V × (Fin (L.length - 1) → V → ℝ) ↦
      Real.exp (cumulative ν qq * (finiteGridValue (fun e ↦ u.1 (Sum.inl e)) c ν (r :: tail)
          (recordedField c L (fieldValue u.1) u.2 (j + 1)) -
        finiteGridValue (fun e ↦ u.1 (Sum.inl e)) c ν (qq :: r :: tail)
          (recordedField c L (fieldValue u.1) u.2 j)))) :=
  Real.measurable_exp.comp (measurable_const.mul
    (Measurable.sub (measurable_gridValue_path (V := V) c ν L (r :: tail) (j + 1))
      (measurable_gridValue_path (V := V) c ν L (qq :: r :: tail) j)))

theorem measurable_path_prod (c : ℝ) (ν : OrderParameter) (L : List ℝ) :
    Measurable (fun u : Disorder V × (Fin (L.length - 1) → V → ℝ) ↦
      ∏ j : Fin (L.length - 1), Real.exp (cumulative ν ((L[j.val]?).getD 0) *
        (finiteGridValue (fun e ↦ u.1 (Sum.inl e)) c ν
            ((L[j.val + 1]?).getD 0 :: L.drop (j.val + 2))
            (recordedField c L (fieldValue u.1) u.2 (j.val + 1)) -
          finiteGridValue (fun e ↦ u.1 (Sum.inl e)) c ν
            ((L[j.val]?).getD 0 :: (L[j.val + 1]?).getD 0 :: L.drop (j.val + 2))
            (recordedField c L (fieldValue u.1) u.2 j.val)))) :=
  Finset.measurable_prod _ fun j _ ↦ measurable_path_factor c ν L _ _ _ j.val

theorem measurable_gkWgt_fixed (c : ℝ) (ν : OrderParameter) (L : List ℝ) (σ : Config V) :
    Measurable (fun u : Disorder V × (Fin (L.length - 1) → V → ℝ) ↦ gkWgt c ν L u.1 u.2 σ) := by
  have hD : Measurable (fun u : Disorder V × (Fin (L.length - 1) → V → ℝ) ↦
      (Sum.elim (fun e ↦ u.1 (Sum.inl e))
        (recordedField c L (fieldValue u.1) u.2 (L.length - 1)) : Disorder V)) := by
    have hpair : Measurable (fun u : Disorder V × (Fin (L.length - 1) → V → ℝ) ↦
        (fieldValue u.1, u.2)) :=
      ((measurable_fieldValue' (V := V)).comp measurable_fst).prodMk measurable_snd
    exact measurable_sumElim (f := fun u : Disorder V × (Fin (L.length - 1) → V → ℝ) ↦
        fun e ↦ u.1 (Sum.inl e)) (g := fun u ↦
        recordedField c L (fieldValue u.1) u.2 (L.length - 1))
      ((measurable_bondPart (V := V)).comp measurable_fst)
      ((measurable_recordedField (V := V) c L (L.length - 1)).comp hpair)
  have hfac := measurable_path_prod (V := V) c ν L
  have hexp : Measurable (fun u : Disorder V × (Fin (L.length - 1) → V → ℝ) ↦
      Real.exp (finiteExponent (Sum.elim (fun e ↦ u.1 (Sum.inl e))
        (recordedField c L (fieldValue u.1) u.2 (L.length - 1))) σ) /
      finitePartition (Sum.elim (fun e ↦ u.1 (Sum.inl e))
        (recordedField c L (fieldValue u.1) u.2 (L.length - 1)))) :=
    Measurable.div (Real.measurable_exp.comp ((measurable_finiteExponent σ).comp hD))
      (measurable_finitePartition.comp hD)
  unfold gkWgt recordedPathWeight
  dsimp only
  exact hfac.mul hexp

theorem measurable_gkWq (c : ℝ) (ν : OrderParameter) (L : List ℝ) :
    Measurable (gkWq (V := V) c ν L) := by
  have h1 : Measurable (fun q : (Disorder V × (Fin (L.length - 1) → V → ℝ)) × Config V ↦
      gkWgt c ν L q.1.1 q.1.2 q.2) :=
    measurable_from_prod_countable_left (f := fun q : (Disorder V × (Fin (L.length - 1) → V → ℝ)) × Config V ↦
      gkWgt c ν L q.1.1 q.1.2 q.2) fun σ ↦ measurable_gkWgt_fixed c ν L σ
  have h2 : Measurable (fun q : Disorder V × ((Fin (L.length - 1) → V → ℝ) × Config V) ↦
      ((q.1, q.2.1), q.2.2)) :=
    (measurable_fst.prodMk (measurable_fst.comp measurable_snd)).prodMk
      (measurable_snd.comp measurable_snd)
  have h3 := h1.comp h2
  exact h3

theorem finiteGibbsMean_const_one (ω : Disorder V) : finiteGibbsMean ω (fun _ ↦ 1) = 1 := by
  unfold finiteGibbsMean
  simp only [mul_one]
  exact div_self (finitePartition_pos ω).ne'

theorem recordedPathMean_const_one (c : ℝ) (ν : OrderParameter)
    (hK : ∀ q r tail, IsFieldKernel (fun bx : Coefficients V ↦
      SpinGlass.BP.GRID0.tiltedStepLaw bx.1 c ν q r tail bx.2)
      (fun bx ↦ tiltedGridStep bx.1 c ν q r tail bx.2))
    (b : Bond V → ℝ) :
    ∀ (L : List ℝ) (x : V → ℝ), recordedPathMean b c ν L (fun _ _ ↦ 1) x = 1
  | [], x => by
    simp only [recordedPathMean]
    exact finiteGibbsMean_const_one _
  | [_], x => by
    simp only [recordedPathMean]
    exact finiteGibbsMean_const_one _
  | q :: r :: L, x => by
    have ih := recordedPathMean_const_one c ν hK b (r :: L)
    simp only [recordedPathMean]
    simp only [ih]
    have hprob := ((hK q r L).2 (b, x)).1
    have hk := ((hK q r L).2 (b, x)).2 (fun _ ↦ 1) measurable_const ⟨1, fun _ ↦ by simp⟩
    have : IsProbabilityMeasure (SpinGlass.BP.GRID0.tiltedStepLaw b c ν q r L x) := hprob
    have hval : tiltedGridStep b c ν q r L x (fun _ ↦ 1) = 1 := by
      rw [show tiltedGridStep b c ν q r L x (fun _ ↦ 1) =
          ∫ y, (1 : ℝ) ∂(SpinGlass.BP.GRID0.tiltedStepLaw b c ν q r L x) from hk.2]
      simp
    exact hval

end Weights

section Core

variable {V : Type} [Fintype V]

def gkPathT (p : SpinGlass.BP.GRID0.Trial V) :
    (p.Noise → ℝ) × Config V → Disorder V × ((Fin (p.levels.length - 1) → V → ℝ) × Config V) :=
  fun zσ ↦ ((pathNoiseBlocks p zσ.1).1, ((pathNoiseBlocks p zσ.1).2, zσ.2))

def gkNu (p : SpinGlass.BP.GRID0.Trial V) :
    Measure (Disorder V × ((Fin (p.levels.length - 1) → V → ℝ) × Config V)) :=
  (gridDisorderLaw p.variances.1 p.variances.2.2).prod
    ((gaussianRows V (p.levels.length - 1)).prod Measure.count)

def gkTest (p : SpinGlass.BP.GRID0.Trial V)
    (f : (Bond V → ℝ) × (Fin p.levels.length → V → ℝ) × Config V → ℝ)
    (q : Disorder V × ((Fin (p.levels.length - 1) → V → ℝ) × Config V)) : ℝ :=
  f ((fun e ↦ q.1 (Sum.inl e)),
    (fun j : Fin p.levels.length ↦ recordedField p.variances.2.1 p.levels (fieldValue q.1) q.2.1 j.val),
    q.2.2)

theorem measurable_recordedField_pair (c : ℝ) (L : List ℝ) (k : ℕ) :
    Measurable (fun q : Disorder V × ((Fin (L.length - 1) → V → ℝ) × Config V) ↦
      recordedField c L (fieldValue q.1) q.2.1 k) :=
  (measurable_recordedField (V := V) c L k).comp
    (((measurable_fieldValue' (V := V)).comp measurable_fst).prodMk (measurable_fst.comp measurable_snd))

theorem measurable_gkTest (p : SpinGlass.BP.GRID0.Trial V)
    (f : (Bond V → ℝ) × (Fin p.levels.length → V → ℝ) × Config V → ℝ) (hf : Measurable f) :
    Measurable (gkTest p f) := by
  have hb : Measurable (fun q : Disorder V × ((Fin (p.levels.length - 1) → V → ℝ) × Config V) ↦
      (fun e : Bond V ↦ q.1 (Sum.inl e))) :=
    (measurable_bondPart (V := V)).comp measurable_fst
  have hx : Measurable (fun q : Disorder V × ((Fin (p.levels.length - 1) → V → ℝ) × Config V) ↦
      (fun j : Fin p.levels.length ↦
        recordedField p.variances.2.1 p.levels (fieldValue q.1) q.2.1 j.val)) :=
    Measurable.of_eval fun j ↦ measurable_recordedField_pair p.variances.2.1 p.levels j.val
  exact hf.comp (hb.prodMk (hx.prodMk (measurable_snd.comp measurable_snd)))

theorem core (hB : PathRawBlocks) (hE : PathRawEvaluation) (V : Type) [Fintype V]
    (p : SpinGlass.BP.GRID0.Trial V) (hp : p.Valid)
    (hRow : RecordedRowIntegrals V p.variances.2.1 p.law p.levels)
    (hK : ∀ q r tail, IsFieldKernel (fun bx : Coefficients V ↦
      SpinGlass.BP.GRID0.tiltedStepLaw bx.1 p.variances.2.1 p.law q r tail bx.2)
      (fun bx ↦ tiltedGridStep bx.1 p.variances.2.1 p.law q r tail bx.2)) :
    IsProbabilityMeasure p.pathLaw ∧ PathLawIntegrals p := by
  have hBl := hB V p hp
  have hEv := hE V p hp
  have hT : MeasurePreserving (gkPathT p)
      ((standardGaussianVector p.Noise).prod Measure.count) (gkNu p) :=
    (measurePreserving_prodAssoc _ _ _).comp (hBl.prod (MeasurePreserving.id _))
  have hWm := measurable_gkWq (V := V) p.variances.2.1 p.law p.levels
  have hWnn : ∀ q, 0 ≤ gkWq (V := V) p.variances.2.1 p.law p.levels q :=
    fun q ↦ gkWgt_nonneg _ _ _ _ _ _

  have hslice : ∀ d : Disorder V,
      Integrable (fun y : (Fin (p.levels.length - 1) → V → ℝ) × Config V ↦
        gkWgt p.variances.2.1 p.law p.levels d y.1 y.2)
        ((gaussianRows V (p.levels.length - 1)).prod Measure.count) ∧
      ∫ y, gkWgt p.variances.2.1 p.law p.levels d y.1 y.2
        ∂((gaussianRows V (p.levels.length - 1)).prod Measure.count) = 1 := by
    intro d
    obtain ⟨hI, hV⟩ := hRow (fun e ↦ d (Sum.inl e)) (fieldValue d) (fun _ ↦ 1)
      measurable_const ⟨1, fun _ ↦ by simp⟩
    refine ⟨?_, ?_⟩
    · simp only [mul_one] at hI
      exact hI
    · have hV1 : (∫ y, gkWgt p.variances.2.1 p.law p.levels d y.1 y.2
          ∂((gaussianRows V (p.levels.length - 1)).prod Measure.count)) =
          recordedPathMean (fun e ↦ d (Sum.inl e)) p.variances.2.1 p.law p.levels
            (fun _ _ ↦ 1) (fieldValue d) := by
        have hV2 := hV
        simp only [mul_one] at hV2
        exact hV2
      rw [hV1, recordedPathMean_const_one p.variances.2.1 p.law hK _ p.levels]
  have hmassSlice : ∀ d : Disorder V,
      ∫⁻ y, ENNReal.ofReal (gkWgt p.variances.2.1 p.law p.levels d y.1 y.2)
        ∂((gaussianRows V (p.levels.length - 1)).prod Measure.count) = 1 := by
    intro d
    rw [← ofReal_integral_eq_lintegral_ofReal (hslice d).1
      (ae_of_all _ fun y ↦ gkWgt_nonneg _ _ _ _ _ _), (hslice d).2, ENNReal.ofReal_one]
  have hmassF : ∫⁻ q, ENNReal.ofReal (gkWq (V := V) p.variances.2.1 p.law p.levels q)
      ∂(gkNu p) = 1 := by
    unfold gkNu
    rw [lintegral_prod _ (hWm.ennreal_ofReal.aemeasurable)]
    simp only [gkWq, hmassSlice, lintegral_const, measure_univ, mul_one]
  have hIntW : Integrable (gkWq (V := V) p.variances.2.1 p.law p.levels) (gkNu p) :=
    ⟨hWm.aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (ae_of_all _ hWnn)).2
        (by rw [hmassF]; exact ENNReal.one_lt_top)⟩
  have hW : ∀ zσ : (p.Noise → ℝ) × Config V,
      p.pathWeight zσ.1 zσ.2 = gkWq (V := V) p.variances.2.1 p.law p.levels (gkPathT p zσ) :=
    fun zσ ↦ (hEv zσ.1).2 zσ.2
  have hPL : p.pathLaw = ((standardGaussianVector p.Noise).prod Measure.count).withDensity
      (fun zσ ↦ ENNReal.ofReal (gkWq (V := V) p.variances.2.1 p.law p.levels (gkPathT p zσ))) := by
    unfold SpinGlass.BP.GRID0.Trial.pathLaw
    congr 1
    funext zσ
    rw [hW zσ]
  have hcomp : ∫⁻ zσ, ENNReal.ofReal (gkWq (V := V) p.variances.2.1 p.law p.levels (gkPathT p zσ))
      ∂((standardGaussianVector p.Noise).prod Measure.count) =
      ∫⁻ q, ENNReal.ofReal (gkWq (V := V) p.variances.2.1 p.law p.levels q) ∂(gkNu p) := by
    rw [← hT.map_eq]
    exact (lintegral_map hWm.ennreal_ofReal hT.measurable).symm
  have hmass : IsProbabilityMeasure p.pathLaw := by
    constructor
    rw [hPL, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, hcomp, hmassF]
  refine ⟨hmass, fun f hf hbd => ?_⟩
  dsimp only
  obtain ⟨C, hC⟩ := hbd
  have hC' : ∀ y, |f y| ≤ |C| := fun y ↦ (hC y).trans (le_abs_self C)
  have hTm := measurable_gkTest p f hf
  have hgm : Measurable (fun q ↦ gkWq (V := V) p.variances.2.1 p.law p.levels q * gkTest p f q) :=
    hWm.mul hTm
  have hInt : Integrable (fun q ↦ gkWq (V := V) p.variances.2.1 p.law p.levels q * gkTest p f q)
      (gkNu p) := by
    refine (hIntW.const_mul |C|).mono' hgm.aestronglyMeasurable (ae_of_all _ fun q ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hWnn q), mul_comm |C|]
    exact mul_le_mul_of_nonneg_left (hC' _) (hWnn q)
  have hG : ∀ zσ : (p.Noise → ℝ) × Config V,
      f (p.rawBonds zσ.1, (fun j : Fin p.levels.length ↦ p.rawField zσ.1 p.levels[j]), zσ.2) =
        gkTest p f (gkPathT p zσ) := by
    intro zσ
    have e1 : (fun j : Fin p.levels.length ↦ p.rawField zσ.1 p.levels[j]) =
        (fun j : Fin p.levels.length ↦ recordedField p.variances.2.1 p.levels
          (fieldValue (pathNoiseBlocks p zσ.1).1) (pathNoiseBlocks p zσ.1).2 j.val) :=
      funext fun j ↦ (hEv zσ.1).1 j
    rw [e1]
    rfl
  have hInt' : Integrable (fun zσ ↦ gkWq (V := V) p.variances.2.1 p.law p.levels (gkPathT p zσ) *
      gkTest p f (gkPathT p zσ)) ((standardGaussianVector p.Noise).prod Measure.count) :=
    (integrable_map_measure hgm.aestronglyMeasurable hT.measurable.aemeasurable).1
      (by rw [hT.map_eq]; exact hInt)
  have hpt : ∀ zσ, (ENNReal.ofReal (gkWq (V := V) p.variances.2.1 p.law p.levels (gkPathT p zσ))).toReal
      = gkWq (V := V) p.variances.2.1 p.law p.levels (gkPathT p zσ) :=
    fun zσ ↦ ENNReal.toReal_ofReal (hWnn _)
  have hfin : ∀ᵐ zσ ∂((standardGaussianVector p.Noise).prod Measure.count),
      ENNReal.ofReal (gkWq (V := V) p.variances.2.1 p.law p.levels (gkPathT p zσ)) < ⊤ :=
    ae_of_all _ fun zσ ↦ ENNReal.ofReal_lt_top
  have hdens : Measurable (fun zσ ↦
      ENNReal.ofReal (gkWq (V := V) p.variances.2.1 p.law p.levels (gkPathT p zσ))) :=
    (hWm.comp hT.measurable).ennreal_ofReal
  have hkey : ∫ zσ, gkWq (V := V) p.variances.2.1 p.law p.levels (gkPathT p zσ) *
      gkTest p f (gkPathT p zσ) ∂((standardGaussianVector p.Noise).prod Measure.count) =
      ∫ q, gkWq (V := V) p.variances.2.1 p.law p.levels q * gkTest p f q ∂(gkNu p) := by
    rw [← hT.map_eq]
    exact (integral_map hT.measurable.aemeasurable hgm.aestronglyMeasurable).symm
  constructor
  · rw [hPL, integrable_withDensity_iff_integrable_smul' hdens hfin]
    refine hInt'.congr (ae_of_all _ fun zσ ↦ ?_)
    dsimp only
    rw [hpt, smul_eq_mul, hG zσ]
  · rw [hPL, integral_withDensity_eq_integral_toReal_smul hdens hfin]
    calc _ = ∫ zσ, gkWq (V := V) p.variances.2.1 p.law p.levels (gkPathT p zσ) *
          gkTest p f (gkPathT p zσ) ∂((standardGaussianVector p.Noise).prod Measure.count) := by
          apply integral_congr_ae
          exact ae_of_all _ fun zσ ↦ by
            dsimp only
            rw [hpt, smul_eq_mul, hG zσ]
      _ = ∫ q, gkWq (V := V) p.variances.2.1 p.law p.levels q * gkTest p f q ∂(gkNu p) := hkey
      _ = _ := by
          unfold gkNu
          rw [integral_prod _ (by unfold gkNu at hInt; exact hInt)]
          congr 1
          funext d
          have hf' : Measurable (fun u : (Fin p.levels.length → V → ℝ) × Config V ↦
              f ((fun e ↦ d (Sum.inl e)), u.1, u.2)) :=
            hf.comp (measurable_const.prodMk measurable_id)
          obtain ⟨-, hV⟩ := hRow (fun e ↦ d (Sum.inl e)) (fieldValue d)
            (fun u ↦ f ((fun e ↦ d (Sum.inl e)), u.1, u.2)) hf' ⟨C, fun u ↦ hC _⟩
          exact hV

theorem main : SpinGlass.BP.GK.PathRepresentation := by
  intro hB hE V _ p hp hRow hK
  exact core hB hE V p hp hRow hK

end Core

end

end SpinGlass.W.GK040
