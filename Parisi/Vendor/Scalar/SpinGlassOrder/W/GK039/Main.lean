-- Modified for this formalization. See THIRD_PARTY_NOTICES.md.
module

/- SPDX-License-Identifier: Apache-2.0 -/

public import Parisi.Vendor.Scalar.SpinGlassOrder.BP.GK.Statements

@[expose] public section

set_option autoImplicit false

namespace SpinGlass.W.GK039

open MeasureTheory ProbabilityTheory
open scoped Classical
open SpinGlass SpinGlass.BP.GK

noncomputable section

instance standardNormal_isProbabilityMeasure' : IsProbabilityMeasure SpinGlass.standardNormal := by
  unfold SpinGlass.standardNormal
  infer_instance

instance standardGaussianVector_isProbabilityMeasure' (V : Type) [Fintype V] :
    IsProbabilityMeasure (SpinGlass.standardGaussianVector V) := by
  unfold SpinGlass.standardGaussianVector
  infer_instance

instance gaussianRows_isProbabilityMeasure' (V : Type) [Fintype V] (n : ℕ) :
    IsProbabilityMeasure (gaussianRows V n) := by
  unfold gaussianRows
  infer_instance

variable {V : Type} [Fintype V]

theorem measurable_gridHeat' (ρ : ℝ) {f : (V → ℝ) → ℝ} (hf : Measurable f) :
    Measurable (gridHeat ρ f) := by
  have h : Measurable (fun p : (V → ℝ) × (V → ℝ) ↦ f (fun i ↦ p.1 i + Real.sqrt ρ * p.2 i)) := by
    refine hf.comp (Measurable.of_eval fun i ↦ ?_)
    exact ((measurable_pi_apply i).comp measurable_fst).add
      (((measurable_pi_apply i).comp measurable_snd).const_mul _)
  unfold gridHeat
  exact (h.stronglyMeasurable.integral_prod_right' (ν := standardGaussianVector V)).measurable

theorem measurable_finiteExponent_field (b : Bond V → ℝ) (σ : Config V) :
    Measurable (fun y : V → ℝ ↦ finiteExponent (Sum.elim b y) σ) := by
  unfold finiteExponent
  simp only [fieldValue, Sum.elim_inr, Sum.elim_inl]
  fun_prop

theorem measurable_finitePartition_field (b : Bond V → ℝ) :
    Measurable (fun y : V → ℝ ↦ finitePartition (Sum.elim b y)) := by
  unfold finitePartition
  exact Finset.measurable_sum _ fun σ _ ↦ Real.measurable_exp.comp (measurable_finiteExponent_field b σ)

theorem measurable_finiteGridValue (b : Bond V → ℝ) (c : ℝ) (ν : OrderParameter) :
    ∀ l : List ℝ, Measurable (finiteGridValue b c ν l)
  | [] => Real.measurable_log.comp (measurable_finitePartition_field b)
  | [_] => Real.measurable_log.comp (measurable_finitePartition_field b)
  | q :: r :: l => by
      have ih := measurable_finiteGridValue b c ν (r :: l)
      have hf : finiteGridValue b c ν (q :: r :: l) = fun x ↦
          if 0 < cumulative ν q then
            (cumulative ν q)⁻¹ * Real.log (gridHeat (c * (r - q))
              (fun y ↦ Real.exp (cumulative ν q * finiteGridValue b c ν (r :: l) y)) x)
          else gridHeat (c * (r - q)) (finiteGridValue b c ν (r :: l)) x := rfl
      rw [hf]
      by_cases h : 0 < cumulative ν q
      · simp only [h, ite_true]
        exact measurable_const.mul (Real.measurable_log.comp
          (measurable_gridHeat' _ (Real.measurable_exp.comp (measurable_const.mul ih))))
      · simp only [h, ite_false]
        exact measurable_gridHeat' _ ih

theorem measurable_recordedField (c : ℝ) (L : List ℝ) (x : V → ℝ) (k : ℕ) :
    Measurable (fun z : Fin (L.length - 1) → V → ℝ ↦ recordedField c L x z k) := by
  unfold recordedField
  refine measurable_const.add (Finset.measurable_sum _ fun j _ ↦ ?_)
  by_cases h : j.val < k
  · simp only [h, ite_true]
    fun_prop
  · simp only [h, ite_false]
    exact measurable_const

theorem measurable_recordedPathWeight (b : Bond V → ℝ) (c : ℝ) (ν : OrderParameter)
    (L : List ℝ) (x : V → ℝ) (σ : Config V) :
    Measurable (fun z : Fin (L.length - 1) → V → ℝ ↦ recordedPathWeight b c ν L x z σ) := by
  unfold recordedPathWeight
  dsimp only
  refine Measurable.mul (Finset.measurable_prod _ fun j _ ↦ ?_) ?_
  · refine Real.measurable_exp.comp (measurable_const.mul ?_)
    exact ((measurable_finiteGridValue b c ν _).comp (measurable_recordedField c L x _)).sub
      ((measurable_finiteGridValue b c ν _).comp (measurable_recordedField c L x _))
  · exact Measurable.div (Real.measurable_exp.comp
      ((measurable_finiteExponent_field b σ).comp (measurable_recordedField c L x _)))
      ((measurable_finitePartition_field b).comp (measurable_recordedField c L x _))

theorem measurable_recordedPathWeight_joint (b : Bond V → ℝ) (c : ℝ) (ν : OrderParameter)
    (L : List ℝ) (x : V → ℝ) :
    Measurable (fun zσ : (Fin (L.length - 1) → V → ℝ) × Config V ↦
      recordedPathWeight b c ν L x zσ.1 zσ.2) :=
  measurable_from_prod_countable_left fun σ ↦ measurable_recordedPathWeight b c ν L x σ

theorem measurable_recordedRow (b : Bond V → ℝ) (c : ℝ) (ν : OrderParameter)
    (L : List ℝ) (x : V → ℝ) (f : (Fin L.length → V → ℝ) × Config V → ℝ) (hf : Measurable f) :
    Measurable (fun zσ : (Fin (L.length - 1) → V → ℝ) × Config V ↦
      recordedPathWeight b c ν L x zσ.1 zσ.2 *
        f ((fun j : Fin L.length ↦ recordedField c L x zσ.1 j.val), zσ.2)) := by
  refine Measurable.mul (measurable_recordedPathWeight_joint b c ν L x) ?_
  exact hf.comp (Measurable.prodMk
    (Measurable.of_eval fun j : Fin L.length ↦ (measurable_recordedField c L x j.val).comp measurable_fst)
    measurable_snd)

omit [Fintype V] in
theorem measurable_fin_cons_const (x : V → ℝ) (m : ℕ) :
    Measurable (fun y : Fin m → V → ℝ ↦ (Fin.cons x y : Fin (m + 1) → V → ℝ)) := by
  refine Measurable.of_eval fun j ↦ ?_
  induction j using Fin.cases with
  | zero => simp only [Fin.cons_zero]; exact measurable_const
  | succ j' => simp only [Fin.cons_succ]; exact measurable_pi_apply j'

theorem recordedPathWeight_nonneg (b : Bond V → ℝ) (c : ℝ) (ν : OrderParameter)
    (L : List ℝ) (x : V → ℝ) (z : Fin (L.length - 1) → V → ℝ) (σ : Config V) :
    0 ≤ recordedPathWeight b c ν L x z σ := by
  unfold recordedPathWeight
  dsimp only
  refine mul_nonneg (Finset.prod_nonneg fun j _ ↦ (Real.exp_pos _).le) ?_
  exact div_nonneg (Real.exp_pos _).le (finitePartition_pos _).le

theorem recordedPathMean_one (c : ℝ) (ν : OrderParameter)
    (hK : ∀ (q r : ℝ) (tail : List ℝ), IsFieldKernel
      (fun bx : Coefficients V ↦ SpinGlass.BP.GRID0.tiltedStepLaw bx.1 c ν q r tail bx.2)
      (fun bx ↦ tiltedGridStep bx.1 c ν q r tail bx.2)) :
    ∀ (l : List ℝ) (b : Bond V → ℝ) (x : V → ℝ),
      recordedPathMean b c ν l (fun _ _ ↦ 1) x = 1
  | [], b, x => by
      simp only [recordedPathMean, finiteGibbsMean, mul_one]
      exact div_self (finitePartition_pos _).ne'
  | [q], b, x => by
      rw [recordedPathMean]
      simp only [finiteGibbsMean, mul_one]
      exact div_self (finitePartition_pos _).ne'
  | q :: r :: l, b, x => by
      rw [recordedPathMean]
      have key : ∀ φ : (V → ℝ) → ℝ, (∀ y, φ y = 1) → tiltedGridStep b c ν q r l x φ = 1 := by
        intro φ hφ
        have hfun : φ = fun _ ↦ 1 := funext hφ
        subst hfun
        obtain ⟨hprob, hval⟩ := (hK q r l).2 (b, x)
        have h := (hval (fun _ ↦ 1) measurable_const ⟨1, fun _ ↦ by simp⟩).2
        have h' : tiltedGridStep b c ν q r l x (fun _ ↦ 1) =
            ∫ y, (1 : ℝ) ∂SpinGlass.BP.GRID0.tiltedStepLaw b c ν q r l x := h
        rw [h']
        simp
      exact key _ fun y ↦ recordedPathMean_one c ν hK (r :: l) b y

theorem recordedField_zero' (c : ℝ) (L : List ℝ) (x : V → ℝ) (z : Fin (L.length - 1) → V → ℝ) :
    recordedField c L x z 0 = x := by
  simp [recordedField]

theorem recordedField_cons_succ (c q r : ℝ) (tail : List ℝ) (x z0 : V → ℝ)
    (z : Fin tail.length → V → ℝ) (k : ℕ) :
    recordedField c (q :: r :: tail) x (Fin.cons z0 z) (k + 1) =
      recordedField c (r :: tail) (fun i ↦ x i + Real.sqrt (c * (r - q)) * z0 i) z k := by
  show x + ∑ j : Fin (tail.length + 1), (if j.val < k + 1 then
      Real.sqrt (c * (((q :: r :: tail)[j.val + 1]?).getD 0 - ((q :: r :: tail)[j.val]?).getD 0)) •
        (Fin.cons z0 z : Fin (tail.length + 1) → V → ℝ) j else 0) =
    (fun i ↦ x i + Real.sqrt (c * (r - q)) * z0 i) + ∑ j : Fin tail.length, (if j.val < k then
      Real.sqrt (c * (((r :: tail)[j.val + 1]?).getD 0 - ((r :: tail)[j.val]?).getD 0)) • z j
        else 0)
  rw [Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ, Fin.val_zero, Fin.val_succ, Nat.zero_lt_succ,
    ite_true, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some,
    Nat.add_lt_add_iff_right]
  have hY : (fun i ↦ x i + Real.sqrt (c * (r - q)) * z0 i) =
      x + Real.sqrt (c * (r - q)) • z0 := by
    funext i
    simp [Pi.smul_apply, smul_eq_mul]
  rw [hY, add_assoc]

theorem drop_two_cons' (q r : ℝ) (tail : List ℝ) : (q :: r :: tail).drop 2 = tail := rfl

theorem drop_three_cons' (q r : ℝ) (tail : List ℝ) (n : ℕ) :
    (q :: r :: tail).drop (n + 3) = (r :: tail).drop (n + 2) := rfl

theorem recordedField_one (c q r : ℝ) (tail : List ℝ) (x z0 : V → ℝ)
    (z : Fin tail.length → V → ℝ) :
    recordedField c (q :: r :: tail) x (Fin.cons z0 z) 1 =
      fun i ↦ x i + Real.sqrt (c * (r - q)) * z0 i :=
  (recordedField_cons_succ c q r tail x z0 z 0).trans (recordedField_zero' c _ _ _)

theorem recordedPathWeight_cons (b : Bond V → ℝ) (c : ℝ) (ν : OrderParameter) (q r : ℝ)
    (tail : List ℝ) (x z0 : V → ℝ) (z : Fin tail.length → V → ℝ) (σ : Config V) :
    recordedPathWeight b c ν (q :: r :: tail) x (Fin.cons z0 z) σ =
      Real.exp (cumulative ν q * (finiteGridValue b c ν (r :: tail)
          (fun i ↦ x i + Real.sqrt (c * (r - q)) * z0 i) -
        finiteGridValue b c ν (q :: r :: tail) x)) *
        recordedPathWeight b c ν (r :: tail) (fun i ↦ x i + Real.sqrt (c * (r - q)) * z0 i) z σ := by
  unfold recordedPathWeight
  dsimp only
  erw [Fin.prod_univ_succ]
  simp only [Fin.val_zero, Fin.val_succ, zero_add, recordedField_zero',
    recordedField_cons_succ, drop_two_cons', drop_three_cons', List.length_cons,
    Nat.add_sub_cancel, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
  rw [mul_assoc]
  congr 2

theorem fields_cons (c q r : ℝ) (tail : List ℝ) (x z0 : V → ℝ) (z : Fin tail.length → V → ℝ) :
    (fun j : Fin (q :: r :: tail).length ↦ recordedField c (q :: r :: tail) x (Fin.cons z0 z) j.val) =
      Fin.cons x (fun j : Fin (r :: tail).length ↦
        recordedField c (r :: tail) (fun i ↦ x i + Real.sqrt (c * (r - q)) * z0 i) z j.val) := by
  funext j
  induction j using Fin.cases with
  | zero => simp [recordedField_zero']
  | succ j' =>
    simp only [Fin.cons_succ, Fin.val_succ]
    exact recordedField_cons_succ c q r tail x z0 z j'.val

def peelEquiv (V : Type) [Fintype V] (n : ℕ) :
    ((Fin (n + 1) → V → ℝ) × Config V) ≃ᵐ ((V → ℝ) × ((Fin n → V → ℝ) × Config V)) :=
  ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ V → ℝ) 0).prodCongr
    (MeasurableEquiv.refl (Config V))).trans MeasurableEquiv.prodAssoc

theorem peelEquiv_measurePreserving (V : Type) [Fintype V] (n : ℕ) :
    MeasurePreserving (peelEquiv V n)
      ((gaussianRows V (n + 1)).prod Measure.count)
      ((standardGaussianVector V).prod ((gaussianRows V n).prod Measure.count)) := by
  have h1 : MeasurePreserving (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ V → ℝ) 0)
      (gaussianRows V (n + 1)) ((standardGaussianVector V).prod (gaussianRows V n)) :=
    measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ standardGaussianVector V) 0
  have h2 := h1.prod (MeasurePreserving.id (Measure.count : Measure (Config V)))
  exact (measurePreserving_prodAssoc _ _ _).comp h2

theorem peelEquiv_symm_apply (n : ℕ) (z0 : V → ℝ) (z : Fin n → V → ℝ) (σ : Config V) :
    (peelEquiv V n).symm (z0, (z, σ)) = (Fin.cons z0 z, σ) := by
  have h1 : (peelEquiv V n).symm (z0, (z, σ)) =
      (((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ V → ℝ) 0).symm (z0, z)), σ) := rfl
  rw [h1]
  congr 1
  rw [MeasurableEquiv.piFinSuccAbove_symm_apply]
  exact Fin.insertNth_zero' z0 z

theorem integrable_of_integral_eq_one {g : (V → ℝ) → ℝ}
    (h : ∫ z, g z ∂standardGaussianVector V = 1) : Integrable g (standardGaussianVector V) := by
  by_contra hn
  rw [integral_undef hn] at h
  norm_num at h

theorem tiltedGridStep_one (c : ℝ) (ν : OrderParameter)
    (hK : ∀ (q r : ℝ) (tail : List ℝ), IsFieldKernel
      (fun bx : Coefficients V ↦ SpinGlass.BP.GRID0.tiltedStepLaw bx.1 c ν q r tail bx.2)
      (fun bx ↦ tiltedGridStep bx.1 c ν q r tail bx.2))
    (b : Bond V → ℝ) (q r : ℝ) (tail : List ℝ) (x : V → ℝ) :
    tiltedGridStep b c ν q r tail x (fun _ ↦ 1) = 1 := by
  obtain ⟨hprob, hval⟩ := (hK q r tail).2 (b, x)
  have : IsProbabilityMeasure (SpinGlass.BP.GRID0.tiltedStepLaw b c ν q r tail x) := hprob
  have h := (hval (fun _ ↦ 1) measurable_const ⟨1, fun _ ↦ by simp⟩).2
  have h' : tiltedGridStep b c ν q r tail x (fun _ ↦ 1) =
      ∫ y, (1 : ℝ) ∂SpinGlass.BP.GRID0.tiltedStepLaw b c ν q r tail x := h
  rw [h']
  simp

theorem integrable_tilt (c : ℝ) (ν : OrderParameter)
    (hK : ∀ (q r : ℝ) (tail : List ℝ), IsFieldKernel
      (fun bx : Coefficients V ↦ SpinGlass.BP.GRID0.tiltedStepLaw bx.1 c ν q r tail bx.2)
      (fun bx ↦ tiltedGridStep bx.1 c ν q r tail bx.2))
    (b : Bond V → ℝ) (q r : ℝ) (tail : List ℝ) (x : V → ℝ) :
    Integrable (fun z : V → ℝ ↦ Real.exp (cumulative ν q *
      (finiteGridValue b c ν (r :: tail) (fun i ↦ x i + Real.sqrt (c * (r - q)) * z i) -
        finiteGridValue b c ν (q :: r :: tail) x))) (standardGaussianVector V) := by
  refine integrable_of_integral_eq_one ?_
  have h1 := tiltedGridStep_one c ν hK b q r tail x
  unfold tiltedGridStep gridHeat at h1
  simpa using h1

theorem sum_fin_eq_zero_of {m : ℕ} (hm : m = 0) (f : Fin m → ℝ) : ∑ j, f j = 0 := by
  subst hm
  simp

theorem prod_fin_eq_one_of {m : ℕ} (hm : m = 0) (f : Fin m → ℝ) : ∏ j, f j = 1 := by
  subst hm
  simp

theorem recordedField_single (c q : ℝ) (x : V → ℝ) (z : Fin ([q].length - 1) → V → ℝ) (k : ℕ) :
    recordedField c [q] x z k = x := by
  unfold recordedField
  have : IsEmpty (Fin ([q].length - 1)) := ⟨fun j ↦ absurd j.2 (by simp)⟩
  simp

theorem recordedPathWeight_single (b : Bond V → ℝ) (c : ℝ) (ν : OrderParameter) (q : ℝ)
    (x : V → ℝ) (z : Fin ([q].length - 1) → V → ℝ) (σ : Config V) :
    recordedPathWeight b c ν [q] x z σ =
      Real.exp (finiteExponent (Sum.elim b x) σ) / finitePartition (Sum.elim b x) := by
  unfold recordedPathWeight
  dsimp only
  rw [prod_fin_eq_one_of (m := [q].length - 1) rfl, one_mul, recordedField_single]

theorem recordedRow_single (c : ℝ) (ν : OrderParameter) (q : ℝ) :
    RecordedRowIntegrals V c ν [q] := by
  unfold RecordedRowIntegrals
  intro b x f hf hC G μ
  have hGm : Measurable G := measurable_recordedRow b c ν [q] x f hf
  have hμ : μ = (Measure.dirac (fun i : Fin 0 ↦ (Fin.elim0 i : V → ℝ))).prod Measure.count := by
    show (gaussianRows V 0).prod Measure.count = _
    rw [gaussianRows, Measure.pi_of_empty]
    rfl
  rw [hμ, Measure.dirac_prod]
  have hval : ∀ σ, G ((fun i : Fin 0 ↦ (Fin.elim0 i : V → ℝ)), σ) =
      Real.exp (finiteExponent (Sum.elim b x) σ) / finitePartition (Sum.elim b x) *
        f ((fun _ ↦ x), σ) := by
    intro σ
    show recordedPathWeight b c ν [q] x _ σ *
      f ((fun j : Fin [q].length ↦ recordedField c [q] x _ j.val), σ) = _
    rw [recordedPathWeight_single]
    simp only [recordedField_single]
  refine ⟨?_, ?_⟩
  · rw [integrable_map_measure hGm.aestronglyMeasurable measurable_prodMk_left.aemeasurable]
    exact Integrable.of_finite
  · rw [integral_map measurable_prodMk_left.aemeasurable hGm.aestronglyMeasurable]
    simp only [integral_count]
    rw [recordedPathMean]
    simp only [finiteGibbsMean]
    rw [Finset.sum_congr rfl fun σ _ ↦ hval σ, Finset.sum_div]
    exact Finset.sum_congr rfl fun σ _ ↦ by ring

theorem recordedRow_step (c : ℝ) (ν : OrderParameter)
    (hK : ∀ (q r : ℝ) (tail : List ℝ), IsFieldKernel
      (fun bx : Coefficients V ↦ SpinGlass.BP.GRID0.tiltedStepLaw bx.1 c ν q r tail bx.2)
      (fun bx ↦ tiltedGridStep bx.1 c ν q r tail bx.2))
    (q r : ℝ) (tail : List ℝ) (ih : RecordedRowIntegrals V c ν (r :: tail)) :
    RecordedRowIntegrals V c ν (q :: r :: tail) := by
  unfold RecordedRowIntegrals at ih ⊢
  intro b x f hf hC
  obtain ⟨C, hC⟩ := hC
  intro G μ
  have hGm : Measurable G := measurable_recordedRow b c ν (q :: r :: tail) x f hf
  let N := standardGaussianVector V
  let νin := (gaussianRows V tail.length).prod (Measure.count : Measure (Config V))
  let Yf : (V → ℝ) → (V → ℝ) := fun z0 i ↦ x i + Real.sqrt (c * (r - q)) * z0 i
  let E : (V → ℝ) → ℝ := fun z0 ↦ Real.exp (cumulative ν q *
    (finiteGridValue b c ν (r :: tail) (Yf z0) - finiteGridValue b c ν (q :: r :: tail) x))
  let g : (Fin (tail.length + 1) → V → ℝ) × Config V → ℝ := fun p ↦ f (Fin.cons x p.1, p.2)
  have hg : Measurable g :=
    hf.comp (Measurable.prodMk ((measurable_fin_cons_const x _).comp measurable_fst) measurable_snd)
  have hgC : ∀ p, |g p| ≤ C := fun p ↦ hC _
  have hEint : Integrable (fun z0 ↦ E z0) N := integrable_tilt c ν hK b q r tail x

  have hW1 : ∀ y : V → ℝ, Integrable (fun p : (Fin tail.length → V → ℝ) × Config V ↦
      recordedPathWeight b c ν (r :: tail) y p.1 p.2) νin ∧
      ∫ p, recordedPathWeight b c ν (r :: tail) y p.1 p.2 ∂νin = 1 := by
    intro y
    obtain ⟨hI, hV⟩ := ih b y (fun _ ↦ 1) measurable_const ⟨1, fun _ ↦ by simp⟩
    simp only [mul_one, recordedPathMean_one c ν hK] at hI hV
    exact ⟨hI, hV⟩
  have hWnn : ∀ (y : V → ℝ) (p : (Fin tail.length → V → ℝ) × Config V),
      0 ≤ recordedPathWeight b c ν (r :: tail) y p.1 p.2 :=
    fun y p ↦ recordedPathWeight_nonneg b c ν (r :: tail) y p.1 p.2

  have hpt : ∀ (z0 : V → ℝ) (p : (Fin tail.length → V → ℝ) × Config V),
      G ((peelEquiv V tail.length).symm (z0, p)) = E z0 *
        (recordedPathWeight b c ν (r :: tail) (Yf z0) p.1 p.2 *
          g ((fun j : Fin (r :: tail).length ↦ recordedField c (r :: tail) (Yf z0) p.1 j.val),
            p.2)) := by
    rintro z0 ⟨z, σ⟩
    rw [peelEquiv_symm_apply]
    show recordedPathWeight b c ν (q :: r :: tail) x (Fin.cons z0 z) σ *
      f ((fun j : Fin (q :: r :: tail).length ↦ recordedField c (q :: r :: tail) x (Fin.cons z0 z) j.val),
        σ) = _
    rw [recordedPathWeight_cons, fields_cons]
    simp only [E, Yf, g]
    ring
  have hslice_int : ∀ z0 : V → ℝ,
      Integrable (fun p ↦ G ((peelEquiv V tail.length).symm (z0, p))) νin := by
    intro z0
    have hfun : (fun p ↦ G ((peelEquiv V tail.length).symm (z0, p))) = fun p ↦ E z0 *
        (recordedPathWeight b c ν (r :: tail) (Yf z0) p.1 p.2 *
          g ((fun j : Fin (r :: tail).length ↦ recordedField c (r :: tail) (Yf z0) p.1 j.val),
            p.2)) := funext (hpt z0)
    rw [hfun]
    exact ((ih b (Yf z0) g hg ⟨C, hgC⟩).1).const_mul _

  have hT : MeasurePreserving (peelEquiv V tail.length).symm
      ((standardGaussianVector V).prod νin)
      ((gaussianRows V ((q :: r :: tail).length - 1)).prod (Measure.count : Measure (Config V))) :=
    MeasurePreserving.symm (peelEquiv V tail.length) (peelEquiv_measurePreserving V tail.length)
  have hFm : Measurable (fun zp : (V → ℝ) × ((Fin tail.length → V → ℝ) × Config V) ↦
      G ((peelEquiv V tail.length).symm zp)) :=
    hGm.comp (peelEquiv V tail.length).symm.measurable
  have hFint : Integrable (fun zp : (V → ℝ) × ((Fin tail.length → V → ℝ) × Config V) ↦
      G ((peelEquiv V tail.length).symm zp)) (N.prod νin) := by
    refine (integrable_prod_iff hFm.aestronglyMeasurable).2 ⟨Filter.Eventually.of_forall hslice_int, ?_⟩
    refine Integrable.mono' (hEint.const_mul C)
      (((hFm.norm.aestronglyMeasurable : AEStronglyMeasurable _ (N.prod νin))).integral_prod_right')
      (Filter.Eventually.of_forall fun z0 ↦ ?_)
    have hbd : ∀ p, ‖G ((peelEquiv V tail.length).symm (z0, p))‖ ≤
        E z0 * (recordedPathWeight b c ν (r :: tail) (Yf z0) p.1 p.2 * C) := by
      intro p
      rw [hpt z0 p, norm_mul, norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le,
        Real.norm_of_nonneg (hWnn _ p)]
      refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
      refine mul_le_mul_of_nonneg_left ?_ (hWnn _ p)
      rw [Real.norm_eq_abs]
      exact hgC _
    have hnn : 0 ≤ ∫ p, ‖G ((peelEquiv V tail.length).symm (z0, p))‖ ∂νin :=
      integral_nonneg fun p ↦ norm_nonneg _
    rw [Real.norm_of_nonneg hnn]
    have hWi : Integrable (fun p ↦ recordedPathWeight b c ν (r :: tail) (Yf z0) p.1 p.2) νin :=
      (hW1 (Yf z0)).1
    calc ∫ p, ‖G ((peelEquiv V tail.length).symm (z0, p))‖ ∂νin
        ≤ ∫ p, E z0 * (recordedPathWeight b c ν (r :: tail) (Yf z0) p.1 p.2 * C) ∂νin :=
          integral_mono (hslice_int z0).norm ((hWi.mul_const C).const_mul _) hbd
      _ = E z0 * ((∫ p, recordedPathWeight b c ν (r :: tail) (Yf z0) p.1 p.2 ∂νin) * C) := by
          rw [integral_const_mul, integral_mul_const]
      _ = C * E z0 := by rw [(hW1 (Yf z0)).2]; ring
  refine ⟨?_, ?_⟩
  · exact (hT.integrable_comp_emb (peelEquiv V tail.length).symm.measurableEmbedding).1 hFint
  · have e1 : ∫ zσ, G zσ ∂μ = ∫ zp, G ((peelEquiv V tail.length).symm zp)
        ∂((standardGaussianVector V).prod νin) := (hT.integral_comp' G).symm
    have e2 : ∀ z0 : V → ℝ, ∫ p, G ((peelEquiv V tail.length).symm (z0, p)) ∂νin =
        E z0 * recordedPathMean b c ν (r :: tail) (fun ys σ ↦ g (ys, σ)) (Yf z0) := by
      intro z0
      simp only [hpt z0]
      rw [integral_const_mul]
      congr 1
      exact (ih b (Yf z0) g hg ⟨C, hgC⟩).2
    rw [e1, integral_prod (fun zp ↦ G ((peelEquiv V tail.length).symm zp)) hFint]
    simp only [e2]
    rw [recordedPathMean]
    unfold tiltedGridStep gridHeat
    rfl

theorem rri_all (c : ℝ) (ν : OrderParameter)
    (hK : ∀ (q r : ℝ) (tail : List ℝ), IsFieldKernel
      (fun bx : Coefficients V ↦ SpinGlass.BP.GRID0.tiltedStepLaw bx.1 c ν q r tail bx.2)
      (fun bx ↦ tiltedGridStep bx.1 c ν q r tail bx.2)) :
    ∀ l : List ℝ, l ≠ [] → RecordedRowIntegrals V c ν l
  | [], h => absurd rfl h
  | [q], _ => recordedRow_single c ν q
  | q :: r :: tail, _ => recordedRow_step c ν hK q r tail
      (rri_all c ν hK (r :: tail) (List.cons_ne_nil _ _))

end

theorem main : SpinGlass.BP.GK.RecordedGaussianIntegration := by
  intro _ V _ c ν hK levels hne
  exact rri_all c ν hK levels hne

end SpinGlass.W.GK039
