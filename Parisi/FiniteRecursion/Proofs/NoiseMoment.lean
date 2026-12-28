module
public import Parisi.FiniteRecursion.Statements.Evaluation

namespace Parisi.FiniteRecursion.Proofs

open MeasureTheory Parisi.FiniteRecursion Parisi.Cascade

variable {r : ℕ}

private lemma oneDraw_toMeasure (p : Parameters) (q : Grid r) (D : Env r) :
    (oneDraw p q D).toMeasure =
      (D.2.1.toMeasure.prod normal.toMeasure).map
        (fun u : Branches r × ℝ => readout p q D.1 D.2.2 u.1 u.2) :=
  rfl

private lemma readout_measurable (hObs : ObservationMeasurableStatement)
    (p : Parameters) (q : Grid r) (x : ℝ) (z : Marks r ℝ) :
    Measurable (fun u : Branches r × ℝ => readout p q x z u.1 u.2) :=
  (hObs p r q).1.comp
    (measurable_const.prodMk (measurable_const.prodMk
      (measurable_fst.prodMk measurable_snd)))

private lemma exp_split (p : Parameters) (q : Grid r) (c x : ℝ) (z : Marks r ℝ)
    (α : Branches r) (e : ℝ) :
    Real.exp (c * readout p q x z α e) =
      Real.exp (c * (Real.sqrt (rootVar p q) * x)) *
        Real.exp (tilt (gaps p q) c (pathMarks α z)) *
        Real.exp ((c * Real.sqrt (lastVar p q)) * e) := by
  have h : c * readout p q x z α e =
      c * (Real.sqrt (rootVar p q) * x) + tilt (gaps p q) c (pathMarks α z) +
        (c * Real.sqrt (lastVar p q)) * e := by
    unfold readout tilt
    ring
  rw [h, Real.exp_add, Real.exp_add]

private lemma scaled_mgf (hNM : NormalMomentStatement) (c L : ℝ) (hL : 0 ≤ L) :
    Integrable (fun e : ℝ => Real.exp ((c * Real.sqrt L) * e)) normal.toMeasure ∧
    (∫ e, Real.exp ((c * Real.sqrt L) * e) ∂normal.toMeasure) =
      Real.exp (c ^ 2 * L / 2) := by
  refine ⟨(hNM (c * Real.sqrt L)).1, ?_⟩
  rw [(hNM (c * Real.sqrt L)).2.1]
  congr 1
  rw [mul_pow, Real.sq_sqrt hL]

private lemma noise_core (hObs : ObservationMeasurableStatement)
    (hNM : NormalMomentStatement)
    (p : Parameters) (q : Grid r) (D : Env r) (c : ℝ) (hL : 0 ≤ lastVar p q)
    (hF : Integrable (fun α : Branches r =>
      Real.exp (tilt (gaps p q) c (pathMarks α D.2.2))) D.2.1.toMeasure) :
    Integrable (fun y => Real.exp (c * y)) (oneDraw p q D).toMeasure ∧
      noiseMean p q D c =
        Real.exp (c * (Real.sqrt (rootVar p q) * D.1) + c ^ 2 * lastVar p q / 2) *
          mass (gaps p q) c D.2 := by
  have hE := (scaled_mgf hNM c (lastVar p q) hL).1
  have hEi := (scaled_mgf hNM c (lastVar p q) hL).2
  have hf : Integrable (fun α : Branches r =>
      Real.exp (c * (Real.sqrt (rootVar p q) * D.1)) *
        Real.exp (tilt (gaps p q) c (pathMarks α D.2.2))) D.2.1.toMeasure :=
    hF.const_mul _
  have hprod := Integrable.mul_prod (μ := D.2.1.toMeasure)
    (ν := (normal : Law ℝ).toMeasure) hf hE
  have hmeas : Measurable (fun u : Branches r × ℝ =>
      readout p q D.1 D.2.2 u.1 u.2) :=
    readout_measurable hObs p q D.1 D.2.2
  have hcont : Continuous (fun y : ℝ => Real.exp (c * y)) := by fun_prop
  have hsplit : (fun u : Branches r × ℝ => Real.exp (c * readout p q D.1 D.2.2 u.1 u.2)) =
      fun u : Branches r × ℝ =>
        (Real.exp (c * (Real.sqrt (rootVar p q) * D.1)) *
          Real.exp (tilt (gaps p q) c (pathMarks u.1 D.2.2))) *
          Real.exp ((c * Real.sqrt (lastVar p q)) * u.2) :=
    funext fun u => exp_split p q c D.1 D.2.2 u.1 u.2
  have hint : (∫ u, Real.exp (c * readout p q D.1 D.2.2 u.1 u.2)
      ∂(D.2.1.toMeasure.prod (normal : Law ℝ).toMeasure)) =
      (∫ α, Real.exp (c * (Real.sqrt (rootVar p q) * D.1)) *
          Real.exp (tilt (gaps p q) c (pathMarks α D.2.2)) ∂D.2.1.toMeasure) *
        (∫ e, Real.exp ((c * Real.sqrt (lastVar p q)) * e) ∂(normal : Law ℝ).toMeasure) := by
    rw [hsplit]
    exact integral_prod_mul
      (fun α : Branches r => Real.exp (c * (Real.sqrt (rootVar p q) * D.1)) *
        Real.exp (tilt (gaps p q) c (pathMarks α D.2.2)))
      (fun e : ℝ => Real.exp ((c * Real.sqrt (lastVar p q)) * e))
  constructor
  · have hI : Integrable (fun u : Branches r × ℝ =>
        Real.exp (c * readout p q D.1 D.2.2 u.1 u.2))
        (D.2.1.toMeasure.prod (normal : Law ℝ).toMeasure) := by
      rw [hsplit]
      exact hprod
    rw [oneDraw_toMeasure, integrable_map_measure
      (μ := D.2.1.toMeasure.prod (normal : Law ℝ).toMeasure)
      hcont.measurable.aestronglyMeasurable hmeas.aemeasurable]
    exact hI
  · unfold noiseMean
    have hmap : (∫ y, Real.exp (c * y) ∂(oneDraw p q D).toMeasure) =
        ∫ u, Real.exp (c * readout p q D.1 D.2.2 u.1 u.2)
          ∂(D.2.1.toMeasure.prod (normal : Law ℝ).toMeasure) := by
      rw [oneDraw_toMeasure]
      exact integral_map (μ := D.2.1.toMeasure.prod (normal : Law ℝ).toMeasure)
        hmeas.aemeasurable hcont.measurable.aestronglyMeasurable
    rw [hmap, hint, integral_const_mul, hEi]
    have hF' : (∫ α, Real.exp (tilt (gaps p q) c (pathMarks α D.2.2)) ∂D.2.1.toMeasure) =
        mass (gaps p q) c D.2 := rfl
    rw [hF', Real.exp_add]
    ring

public theorem NoiseMoment : Parisi.FiniteRecursion.NoiseMomentStatement := by
  unfold Parisi.FiniteRecursion.NoiseMomentStatement
  intro hObs hNM hGap p r q hq D c hG
  have hL : 0 ≤ lastVar p q := (hGap p r q hq).2.1
  exact noise_core hObs hNM p q D c hL hG.1

end Parisi.FiniteRecursion.Proofs
