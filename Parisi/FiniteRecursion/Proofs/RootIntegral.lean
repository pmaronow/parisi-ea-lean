module
public import Parisi.FiniteRecursion.Statements.Evaluation

namespace Parisi.FiniteRecursion.Proofs

open MeasureTheory
open Parisi.Cascade Parisi.Contracts
open Parisi.FiniteRecursion

variable {r : ℕ}

private lemma environment_toMeasure (m : Fin r → ℝ) :
    (environment m).toMeasure = normal.toMeasure.prod (tree m) :=
  rfl

private lemma mixture_toMeasure (p : Parameters) (m : Fin r → ℝ) (q : Grid r) :
    (mixture p m q).toMeasure = (environment m).toMeasure.map (oneDraw p q) :=
  rfl

private lemma log_integrable_env (p : Parameters) (m : Fin r → ℝ) (q : Grid r) (h : ℝ)
    (hmeas : Measurable (oneDraw p q))
    (hint : Integrable (fun ν => Real.log (coshMean h ν)) (mixture p m q).toMeasure) :
    Integrable (fun D : Env r => Real.log (coshMean h (oneDraw p q D)))
      (environment m).toMeasure := by
  rw [mixture_toMeasure] at hint
  exact hint.comp_measurable hmeas

private lemma integral_mixture_eq (p : Parameters) (m : Fin r → ℝ) (q : Grid r) (h : ℝ)
    (hmeas : Measurable (oneDraw p q))
    (hint : Integrable (fun ν => Real.log (coshMean h ν)) (mixture p m q).toMeasure) :
    (∫ ν, Real.log (coshMean h ν) ∂(mixture p m q).toMeasure) =
      ∫ D, Real.log (coshMean h (oneDraw p q D)) ∂(environment m).toMeasure := by
  have hint' := hint
  rw [mixture_toMeasure] at hint'
  rw [mixture_toMeasure]
  exact integral_map hmeas.aemeasurable hint'.aestronglyMeasurable

public theorem RootIntegral : Parisi.FiniteRecursion.RootIntegralStatement := by
  unfold RootIntegralStatement
  intro hRoot p r m q hm hq hmeas h hint
  have hF := log_integrable_env p m q h hmeas hint
  rw [environment_toMeasure] at hF

  have hslice : ∀ x : ℝ,
      (∫ wz, Real.log (coshMean h (oneDraw p q (x, wz))) ∂tree m) = rootPay p m q h x :=
    fun x => hRoot p r m q hm hq h x
  have hfun : (fun x : ℝ => ∫ wz, Real.log (coshMean h (oneDraw p q (x, wz))) ∂tree m) =
      rootPay p m q h :=
    funext hslice
  have hsplit :
      (∫ D, Real.log (coshMean h (oneDraw p q D)) ∂(normal.toMeasure.prod (tree m))) =
        ∫ x, ∫ wz, Real.log (coshMean h (oneDraw p q (x, wz))) ∂tree m ∂normal.toMeasure :=
    integral_prod (fun D : Env r => Real.log (coshMean h (oneDraw p q D))) hF
  refine ⟨?_, ?_⟩
  · rw [← hfun]
    exact hF.integral_prod_left
  · rw [integral_mixture_eq p m q h hmeas hint, environment_toMeasure, hsplit, hfun]

end Parisi.FiniteRecursion.Proofs
