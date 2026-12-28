module
public import Parisi.CascadeSamples.Statements.Marginal

@[expose] public section
noncomputable section
open MeasureTheory
namespace Parisi.CascadeSamples.Proofs

private lemma tail_term_integrable (μ : Measure Parisi.UnitQ) [IsFiniteMeasure μ]
    (s : Set Parisi.UnitQ) (hs : MeasurableSet s) (c : ℝ) :
    Integrable (fun x => c * sᶜ.indicator (fun _ : Parisi.UnitQ => (1 : ℝ)) x) μ :=
  ((integrable_const (1 : ℝ)).indicator hs.compl).const_mul c

private lemma tail_term_integral (μ : Measure Parisi.UnitQ) [IsProbabilityMeasure μ]
    (s : Set Parisi.UnitQ) (hs : MeasurableSet s) (c : ℝ) :
    ∫ x, c * sᶜ.indicator (fun _ : Parisi.UnitQ => (1 : ℝ)) x ∂μ = c * (1 - μ.real s) := by
  rw [integral_const_mul, integral_indicator_const (1 : ℝ) hs.compl, smul_eq_mul, mul_one,
    probReal_compl_eq_one_sub hs]

private lemma extendB_levels_eq {r : ℕ} (ν : Parisi.OrderLaw) (q : Fin (r + 1) → Parisi.UnitQ)
    (i : Fin r) :
    Parisi.CascadeSamples.extendB (Parisi.Cascade.levels ν q) i.val =
      ν.toMeasure.real (Set.Iic (q i.castSucc)) := by
  simp only [Parisi.CascadeSamples.extendB, i.isLt, ↓reduceDIte]
  rfl

public theorem TailIntegral : Parisi.CascadeSamples.TailIntegralStatement := by
  intro ν r q a
  have hint : ∀ i ∈ (Finset.univ : Finset (Fin r)),
      Integrable (fun x => (a (i.val + 1) - a i.val) *
        (Set.Iic (q i.castSucc))ᶜ.indicator (fun _ : Parisi.UnitQ => (1 : ℝ)) x) ν.toMeasure :=
    fun i _ => tail_term_integrable ν.toMeasure _ measurableSet_Iic _
  have hsum := integrable_finsetSum Finset.univ hint
  have hfun : Parisi.CascadeSamples.steps q a = fun x => a 0 + ∑ i : Fin r,
      (a (i.val + 1) - a i.val) * (Set.Iic (q i.castSucc))ᶜ.indicator
        (fun _ : Parisi.UnitQ => (1 : ℝ)) x := rfl
  rw [hfun]
  refine ⟨(integrable_const (a 0)).add hsum, ?_⟩
  rw [integral_add (integrable_const (a 0)) hsum, integral_const, integral_finsetSum _ hint,
    probReal_univ, one_smul]
  rw [Finset.sum_congr rfl (fun i _ => tail_term_integral ν.toMeasure (Set.Iic (q i.castSucc))
    measurableSet_Iic (a (i.val + 1) - a i.val))]
  simp only [Parisi.CascadeSamples.tailSum, extendB_levels_eq]

end Parisi.CascadeSamples.Proofs
