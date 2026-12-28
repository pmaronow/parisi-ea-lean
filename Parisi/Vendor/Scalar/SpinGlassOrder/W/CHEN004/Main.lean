-- Modified for this formalization. See THIRD_PARTY_NOTICES.md.
module

/- SPDX-License-Identifier: Apache-2.0 -/

public import Parisi.Vendor.Scalar.SpinGlassOrder.BP.CHEN.Statements
public import Parisi.Vendor.Scalar.SpinGlassOrder.W.WIT001.Main

@[expose] public section

set_option autoImplicit false

namespace SpinGlass.W.CHEN004

open MeasureTheory ProbabilityTheory Set
open scoped NNReal
open SpinGlass SpinGlass.BP.GRID0

noncomputable section

private local instance : IsProbabilityMeasure standardNormal := by
  unfold standardNormal
  infer_instance

private theorem measurable_scalarGaussianAverage (v : ℝ≥0) {f : ℝ → ℝ}
    (hf : Measurable f) : Measurable (scalarGaussianAverage v f) := by
  unfold scalarGaussianAverage
  have h : Measurable (fun p : ℝ × ℝ ↦ f (p.1 + p.2)) :=
    hf.comp (measurable_fst.add measurable_snd)
  exact h.stronglyMeasurable.integral_prod_right' (ν := gaussianReal 0 v) |>.measurable

private theorem unit_gridHeat_eq_scalarGaussianAverage (ρ : ℝ) (hρ : 0 ≤ ρ)
    {f : ℝ → ℝ} (hf : Measurable f) (a : ℝ) :
    gridHeat ρ (fun x : Unit → ℝ ↦ f (x ())) (fun _ ↦ a) =
      scalarGaussianAverage (Real.toNNReal ρ) f a := by
  have hmeas : Measurable (fun z : ℝ ↦ f (a + Real.sqrt ρ * z)) :=
    hf.comp (measurable_const.add (measurable_const.mul measurable_id))
  unfold gridHeat standardGaussianVector
  change (∫ z : Unit → ℝ, (fun r : ℝ ↦ f (a + Real.sqrt ρ * r)) (z ())
      ∂Measure.pi (fun _ : Unit ↦ standardNormal)) = _
  calc
    (∫ z : Unit → ℝ, (fun r : ℝ ↦ f (a + Real.sqrt ρ * r)) (z ())
        ∂Measure.pi (fun _ : Unit ↦ standardNormal)) =
      ∫ z, f (a + Real.sqrt ρ * z) ∂standardNormal := by
        exact integral_comp_eval (μ := fun _ : Unit ↦ standardNormal) (i := ())
          (f := fun z : ℝ ↦ f (a + Real.sqrt ρ * z)) hmeas.aestronglyMeasurable
    _ = scalarGaussianAverage (Real.toNNReal ρ) f a := by
      rw [scalarGaussianAverage_eq_standardNormal (Real.toNNReal ρ) hf a]
      simp only [Real.coe_toNNReal ρ hρ]

private theorem cumulative_orderDirac_zero {q : Icc (0 : ℝ) 1}
    (hq : (q : ℝ) ∈ Ioo (0 : ℝ) 1) : cumulative (orderDirac q) 0 = 0 := by
  have hdata := SpinGlass.W.WIT001.main q q
  have hmix := hdata.1
  have hcdf := (hdata.2 0 ⟨le_rfl, zero_le_one⟩).1 0
  rw [hmix] at hcdf
  simpa [not_le.mpr hq.1] using hcdf

private theorem dirac_history_eq_gridHeat (bonds : Bond Unit → ℝ) (t : ℝ)
    (q : Icc (0 : ℝ) 1) (s : ℝ)
    (hq : (q : ℝ) ∈ Ioo (0 : ℝ) 1) (hs : s ∈ Icc (0 : ℝ) (q : ℝ))
    (f : (Unit → ℝ) → ℝ) (tail : List ℝ) (x : Unit → ℝ) :
    gridHistoryMean bonds t (orderDirac q) tail f
      ([0, (q : ℝ), 1].filter (fun r ↦ r < s) ++ [s]) x =
        gridHeat (t * s) f x := by
  by_cases hs0 : s = 0
  · subst s
    have hprefix : [0, (q : ℝ), 1].filter (fun r ↦ r < (0 : ℝ)) ++ [0] = [0] := by
      simp [not_lt.mpr hq.1.le]
    rw [hprefix]
    simp [gridHistoryMean, gridHeat, standardGaussianVector, standardNormal]
  · have hspos : 0 < s := lt_of_le_of_ne hs.1 (Ne.symm hs0)
    have hprefix : [0, (q : ℝ), 1].filter (fun r ↦ r < s) ++ [s] = [0, s] := by
      have hlast : ¬ (1 : ℝ) < s := not_lt.mpr (le_trans hs.2 hq.2.le)
      have hqnot : ¬ (q : ℝ) < s := not_lt.mpr hs.2
      simp [hspos, hqnot, hlast]
    rw [hprefix]
    simp only [gridHistoryMean, List.nil_append]
    unfold tiltedGridStep
    rw [cumulative_orderDirac_zero hq]
    simp

private theorem integrable_bounded_gaussian {f : ℝ → ℝ} (hf : Measurable f)
    (hbound : ∃ C : ℝ, ∀ x, |f x| ≤ C) (v : ℝ≥0) :
    Integrable f (gaussianReal 0 v) := by
  rcases hbound with ⟨C, hC⟩
  have hA : AEMeasurable f (gaussianReal 0 v) := hf.aemeasurable
  apply Integrable.of_mem_Icc (-|C|) |C| hA
  filter_upwards [] with x
  have hx := hC x
  exact abs_le.mp (hx.trans (le_abs_self C))

theorem main : SpinGlass.BP.CHEN.DiracLeftFieldAverage := by

  let : DecidableEq Unit := fun a b ↦ Classical.propDecidable (a = b)
  intro t γ ht hγ q hq s hs f hf hbound
  let u : ℝ≥0 := Real.toNNReal γ
  let v : ℝ≥0 := Real.toNNReal (t * s)
  have hρ : 0 ≤ t * s := mul_nonneg ht.le hs.1
  have hu : (u : ℝ) = γ := Real.coe_toNNReal γ hγ
  have hv : (v : ℝ) = t * s := Real.coe_toNNReal (t * s) hρ
  have huv : ((u + v : ℝ≥0) : ℝ) = γ + t * s := by
    rw [NNReal.coe_add, hu, hv]
  have hcdf : cumulative (orderDirac q) 0 = 0 := cumulative_orderDirac_zero hq
  have hhist (ω : Disorder Unit) :
      gridHistoryMean (fun e : Bond Unit ↦ ω (Sum.inl e)) t (orderDirac q)
        ([0, (q : ℝ), 1].filter (fun r ↦ (s : ℝ) < r))
        (fun x : Unit → ℝ ↦ f (x ()))
        ([0, (q : ℝ), 1].filter (fun r ↦ r < (s : ℝ)) ++ [s]) (fieldValue ω) =
        gridHeat (t * s) (fun x : Unit → ℝ ↦ f (x ())) (fieldValue ω) := by
    exact dirac_history_eq_gridHeat (fun e : Bond Unit ↦ ω (Sum.inl e)) t q s hq hs
      (fun x ↦ f (x ())) _ _
  have havgMeas : Measurable (scalarGaussianAverage v f) :=
    measurable_scalarGaussianAverage v hf
  have houterMeas : Measurable (fun z : ℝ ↦ scalarGaussianAverage v f z) := havgMeas
  have hsumInt : Integrable (fun z : ℝ ↦ f (0 + z)) (gaussianReal 0 (u + v)) := by
    have hI := integrable_bounded_gaussian hf hbound (u + v)
    simpa only [zero_add] using hI
  change (∫ ω, gridHistoryMean (fun e : Bond Unit ↦ ω (Sum.inl e)) t (orderDirac q)
      ([0, (q : ℝ), 1].filter (fun r ↦ (s : ℝ) < r))
      (fun x : Unit → ℝ ↦ f (x ()))
      ([0, (q : ℝ), 1].filter (fun r ↦ r < (s : ℝ)) ++ [s]) (fieldValue ω)
        ∂gridDisorderLaw (fun _ : Bond Unit ↦ (0 : ℝ)) γ) = _
  rw [integral_congr_ae (ae_of_all _ hhist)]
  calc
    (∫ ω, gridHeat (t * s) (fun x : Unit → ℝ ↦ f (x ())) (fieldValue ω)
        ∂gridDisorderLaw (fun _ : Bond Unit ↦ (0 : ℝ)) γ) =
      ∫ ω, scalarGaussianAverage v f (ω (Sum.inr ()))
        ∂gridDisorderLaw (fun _ : Bond Unit ↦ (0 : ℝ)) γ := by
          apply integral_congr_ae
          filter_upwards [] with ω
          have hfield : fieldValue ω = fun _ : Unit ↦ ω (Sum.inr ()) := by
            funext i
            exact congrArg (fun j : Unit ↦ ω (Sum.inr j)) (Subsingleton.elim _ _)
          rw [hfield]
          simpa [v] using unit_gridHeat_eq_scalarGaussianAverage (t * s) hρ hf
            (ω (Sum.inr ()))
    _ = ∫ z, scalarGaussianAverage v f z ∂gaussianReal 0 u := by
      unfold gridDisorderLaw
      rw [integral_comp_eval (i := Sum.inr ()) houterMeas.aestronglyMeasurable]
      rfl
    _ = scalarGaussianAverage u (scalarGaussianAverage v f) 0 := by
      simp [scalarGaussianAverage]
    _ = scalarGaussianAverage (u + v) f 0 :=
      scalarGaussianAverage_add u v f 0 hsumInt
    _ = scalarGaussianHeat f (γ + t * s) 0 := by
      rw [scalarGaussianAverage_eq_standardNormal (u + v) hf 0]
      unfold scalarGaussianHeat
      simp only [zero_add, huv]

end

end SpinGlass.W.CHEN004
