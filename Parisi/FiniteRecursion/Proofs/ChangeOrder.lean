module
public import Parisi.FiniteRecursion.Statements.Blocks

namespace Parisi.FiniteRecursion.Proofs

open MeasureTheory
open scoped ENNReal
open Parisi.Cascade Parisi.Contracts

variable {r n : ℕ}

private noncomputable def gFun (F : ℝ → Marks r ℝ → Labels r n → ℝ≥0∞) (w : Law (Branches r)) (x : ℝ)
    (z : Marks r ℝ) : ℝ≥0∞ :=
  ∫⁻ a, F x z a ∂(draws n w)

private lemma iter_prod {α β : Type} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [SFinite μ] [SFinite ν] (f : α → β → ℝ≥0∞)
    (hf : Measurable (fun q : α × β => f q.1 q.2)) :
    ∫⁻ x, ∫⁻ y, f x y ∂ν ∂μ = ∫⁻ q, f q.1 q.2 ∂(μ.prod ν) :=
  (lintegral_prod _ hf.aemeasurable).symm

private lemma iter_swap {α β : Type} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [SFinite μ] [SFinite ν] (f : α → β → ℝ≥0∞)
    (hf : Measurable (fun q : α × β => f q.1 q.2)) :
    ∫⁻ x, ∫⁻ y, f x y ∂ν ∂μ = ∫⁻ y, ∫⁻ x, f x y ∂μ ∂ν :=
  lintegral_lintegral_swap hf.aemeasurable

private lemma measurable_gFun
    (hD : ∀ (X : Type) [MeasurableSpace X] (k : ℕ), Measurable (draws (X := X) k))
    (F : ℝ → Marks r ℝ → Labels r n → ℝ≥0∞)
    (hF : Measurable (fun u : ℝ × Marks r ℝ × Labels r n => F u.1 u.2.1 u.2.2)) :
    Measurable (fun p : Law (Branches r) × ℝ × Marks r ℝ => gFun F p.1 p.2.1 p.2.2) := by
  have hsum : ∀ p : Law (Branches r) × ℝ × Marks r ℝ,
      gFun F p.1 p.2.1 p.2.2 = ∑' a, F p.2.1 p.2.2 a * draws n p.1 {a} :=
    fun p => lintegral_countable' _
  have e : (fun p : Law (Branches r) × ℝ × Marks r ℝ => gFun F p.1 p.2.1 p.2.2) =
      fun p => ∑' a, F p.2.1 p.2.2 a * draws n p.1 {a} := funext hsum
  rw [e]
  refine Measurable.tsum fun a => ?_
  have hFa : Measurable (fun p : Law (Branches r) × ℝ × Marks r ℝ => F p.2.1 p.2.2 a) := by
    have h : Measurable (fun p : Law (Branches r) × ℝ × Marks r ℝ =>
        ((p.2.1, p.2.2, a) : ℝ × Marks r ℝ × Labels r n)) := by
      fun_prop
    exact hF.comp h
  have hμ : Measurable (fun p : Law (Branches r) × ℝ × Marks r ℝ => draws n p.1 {a}) :=
    (Measure.measurable_coe (measurableSet_singleton a)).comp
      ((hD (Branches r) n).comp measurable_fst)
  exact hFa.mul hμ

public theorem ChangeOrder : Parisi.FiniteRecursion.ChangeOrderStatement := by
  unfold Parisi.FiniteRecursion.ChangeOrderStatement
  intro hR hS r n m F hF
  have hD : ∀ (X : Type) [MeasurableSpace X] (k : ℕ), Measurable (draws (X := X) k) :=
    (hS hR).1
  have hg : Measurable (fun p : Law (Branches r) × ℝ × Marks r ℝ => gFun F p.1 p.2.1 p.2.2) :=
    measurable_gFun hD F hF

  have hFa : ∀ a : Labels r n, Measurable (fun q : ℝ × Marks r ℝ => F q.1 q.2 a) := by
    intro a
    have h : Measurable (fun q : ℝ × Marks r ℝ =>
        ((q.1, q.2, a) : ℝ × Marks r ℝ × Labels r n)) := by
      fun_prop
    exact hF.comp h
  have hFw : Measurable (fun q : Labels r n × (ℝ × Marks r ℝ) => F q.2.1 q.2.2 q.1) := by
    have h : Measurable (fun q : Labels r n × (ℝ × Marks r ℝ) =>
        ((q.2.1, q.2.2, q.1) : ℝ × Marks r ℝ × Labels r n)) := by
      fun_prop
    exact hF.comp h

  have hstep : ∀ w : Law (Branches r),
      (∫⁻ a, ∫⁻ x, ∫⁻ z, F x z a ∂(markLaw (normals r)).toMeasure ∂normal.toMeasure
          ∂draws n w)
        = ∫⁻ x, ∫⁻ z, gFun F w x z ∂(markLaw (normals r)).toMeasure ∂normal.toMeasure := by
    intro w
    have h1 : ∀ a : Labels r n,
        (∫⁻ x, ∫⁻ z, F x z a ∂(markLaw (normals r)).toMeasure ∂normal.toMeasure)
          = ∫⁻ q, F q.1 q.2 a ∂(normal.toMeasure.prod (markLaw (normals r)).toMeasure) :=
      fun a => iter_prod normal.toMeasure (markLaw (normals r)).toMeasure
        (fun x z => F x z a) (hFa a)
    have hq : Measurable (fun q : ℝ × Marks r ℝ => gFun F w q.1 q.2) :=
      hg.comp (by fun_prop :
        Measurable (fun q : ℝ × Marks r ℝ => ((w, q.1, q.2) : Law (Branches r) × ℝ × Marks r ℝ)))
    calc (∫⁻ a, ∫⁻ x, ∫⁻ z, F x z a ∂(markLaw (normals r)).toMeasure ∂normal.toMeasure
            ∂draws n w)
        = ∫⁻ a, ∫⁻ q, F q.1 q.2 a ∂(normal.toMeasure.prod (markLaw (normals r)).toMeasure)
            ∂draws n w :=
          lintegral_congr fun a => h1 a
      _ = ∫⁻ q, ∫⁻ a, F q.1 q.2 a ∂draws n w
            ∂(normal.toMeasure.prod (markLaw (normals r)).toMeasure) :=
          iter_swap (draws n w) (normal.toMeasure.prod (markLaw (normals r)).toMeasure)
            (fun a q => F q.1 q.2 a) hFw
      _ = ∫⁻ x, ∫⁻ z, gFun F w x z ∂(markLaw (normals r)).toMeasure ∂normal.toMeasure :=
          (iter_prod normal.toMeasure (markLaw (normals r)).toMeasure
            (fun x z => gFun F w x z) hq).symm

  have hR' : (∫⁻ D, ∫⁻ a, F D.1 D.2.2 a ∂draws n D.2.1 ∂(environment m).toMeasure)
      = ∫⁻ x, ∫⁻ w, ∫⁻ z, gFun F w x z ∂(markLaw (normals r)).toMeasure
          ∂(weightLaw m).toMeasure ∂normal.toMeasure := by
    have henv : (environment m).toMeasure =
        normal.toMeasure.prod ((weightLaw m).toMeasure.prod (markLaw (normals r)).toMeasure) :=
      rfl
    have hq : Measurable (fun q : ℝ × (Law (Branches r) × Marks r ℝ) => gFun F q.2.1 q.1 q.2.2) :=
      hg.comp (by fun_prop :
        Measurable (fun q : ℝ × (Law (Branches r) × Marks r ℝ) =>
          ((q.2.1, q.1, q.2.2) : Law (Branches r) × ℝ × Marks r ℝ)))
    rw [henv]
    calc (∫⁻ D, ∫⁻ a, F D.1 D.2.2 a ∂draws n D.2.1
            ∂(normal.toMeasure.prod ((weightLaw m).toMeasure.prod
              (markLaw (normals r)).toMeasure)))
        = ∫⁻ q, gFun F q.2.1 q.1 q.2.2
            ∂(normal.toMeasure.prod ((weightLaw m).toMeasure.prod
              (markLaw (normals r)).toMeasure)) := rfl
      _ = ∫⁻ x, ∫⁻ p, gFun F p.1 x p.2
            ∂((weightLaw m).toMeasure.prod (markLaw (normals r)).toMeasure)
            ∂normal.toMeasure :=
          (iter_prod normal.toMeasure ((weightLaw m).toMeasure.prod
            (markLaw (normals r)).toMeasure) (fun x p => gFun F p.1 x p.2) hq).symm
      _ = ∫⁻ x, ∫⁻ w, ∫⁻ z, gFun F w x z ∂(markLaw (normals r)).toMeasure
            ∂(weightLaw m).toMeasure ∂normal.toMeasure := by
          refine lintegral_congr fun x => ?_
          have hwx : Measurable (fun q : Law (Branches r) × Marks r ℝ => gFun F q.1 x q.2) :=
            hg.comp (by fun_prop :
              Measurable (fun q : Law (Branches r) × Marks r ℝ =>
                ((q.1, x, q.2) : Law (Branches r) × ℝ × Marks r ℝ)))
          exact (iter_prod (weightLaw m).toMeasure (markLaw (normals r)).toMeasure
            (fun w z => gFun F w x z) hwx).symm

  have hh : Measurable (fun q : Law (Branches r) × ℝ =>
      ∫⁻ z, gFun F q.1 q.2 z ∂(markLaw (normals r)).toMeasure) := by
    have h2 : Measurable (fun q : (Law (Branches r) × ℝ) × Marks r ℝ => gFun F q.1.1 q.1.2 q.2) :=
      hg.comp (by fun_prop :
        Measurable (fun q : (Law (Branches r) × ℝ) × Marks r ℝ =>
          ((q.1.1, q.1.2, q.2) : Law (Branches r) × ℝ × Marks r ℝ)))
    exact Measurable.lintegral_prod_right' h2
  calc (∫⁻ w, ∫⁻ a, ∫⁻ x, ∫⁻ z, F x z a ∂(markLaw (normals r)).toMeasure ∂normal.toMeasure
          ∂draws n w ∂(weightLaw m).toMeasure)
      = ∫⁻ w, ∫⁻ x, ∫⁻ z, gFun F w x z ∂(markLaw (normals r)).toMeasure ∂normal.toMeasure
          ∂(weightLaw m).toMeasure :=
        lintegral_congr hstep
    _ = ∫⁻ x, ∫⁻ w, ∫⁻ z, gFun F w x z ∂(markLaw (normals r)).toMeasure
          ∂(weightLaw m).toMeasure ∂normal.toMeasure :=
        iter_swap (weightLaw m).toMeasure normal.toMeasure
          (fun w x => ∫⁻ z, gFun F w x z ∂(markLaw (normals r)).toMeasure) hh
    _ = _ := hR'.symm

end Parisi.FiniteRecursion.Proofs
