module
public import Parisi.Profile.Statements.Bounds

public section
noncomputable section
open MeasureTheory ProbabilityTheory
namespace Parisi
open Local Contracts Cascade

theorem profileIncidentLaw_of_gram (gauss : GaussianStatement)
    (cont : profileIncidentContinuousStatement) (outside : profileOutsideSumStatement)
    (linear : profileIncidentLinStatement) (gram : profileCoeffGramStatement) :
    profileIncidentLawStatement := by
  intro p V _ _ K i hK τ
  let c := profileCoeff p K i τ
  have hn : sqNorm c = p.t * row K i := by
    unfold sqNorm
    simp_rw [sq]
    refine (gram p V K i hK (fun _ => τ) 0 0).trans ?_
    apply congrArg (p.t * ·)
    refine Eq.trans ?_ (outside V K i hK)
    refine Finset.sum_congr rfl fun j _ => ?_
    change K i j.val * (sign (τ j) * sign (τ j)) = _
    cases τ j <;> simp [sign]
  refine ⟨(cont p V K i).measurable.comp (measurable_id.prodMk measurable_const), ?_⟩
  have hl : (fun g => incident p K i g τ) = lin c := funext fun g => linear p V K i g τ
  rw [hl, (gauss.2.2.2.1 _ c c).1, hn]

theorem profileSpinCosh_of_law (law : profileIncidentLawStatement)
    (moment : profileNormalCoshStatement) : profileSpinCoshStatement := by
  intro p V _ _ K i hK h τ
  have hm := law p V K i hK τ
  have hv : 0 ≤ p.t * row K i := mul_nonneg p.ht.le (Finset.sum_nonneg fun j _ => hK.2.1 i j)
  have he := moment _ hv h
  refine ⟨hm.integrable_comp_of_integrable he.1, ?_⟩
  have hf := he.1.aestronglyMeasurable
  rw [← hm.map_eq] at hf
  exact (integral_map hm.measurable.aemeasurable hf).symm.trans (hm.map_eq.symm ▸ he.2)

theorem profileCoshFiber_of_spin (spin : profileSpinCoshStatement)
    (mix : profileMixFiniteStatement) : profileCoshFiberStatement := by
  intro p V _ _ K i hK h a
  have hm := mix (Spin (Outside i)) (Outside i → ℝ) ((deleteSite p K i).realized a)
    (iid (Outside i)).toMeasure (fun τ g => 2 * Real.cosh (h + incident p K i g τ))
    (2 * Real.cosh h * Real.exp (p.t * row K i / 2))
    (fun τ g => mul_pos zero_lt_two (Real.cosh_pos (h + incident p K i g τ)))
    (spin p V K i hK h)
  unfold profileCosh
  exact hm

theorem profileCoshMoment_of_fiber (meas : profileCoshMeasStatement)
    (fiber : profileCoshFiberStatement) (prod : profileConstantFibersStatement) :
    profileCoshMomentStatement := by
  intro p V _ _ K i hK h
  exact prod (Noise (Outside i)) (Outside i → ℝ)
    (iid (Features (Outside i))).toMeasure (iid (Outside i)).toMeasure
    (profileCosh p K i) h (2 * Real.cosh h * Real.exp (p.t * row K i / 2))
    (meas p V K i) (fiber p V K i hK h)

theorem profileSiteBounds_of_moment (eval : profileEvaluationStatement)
    (moment : profileCoshMomentStatement) (bound : profileLogMeanStatement) :
    profileSiteBoundsStatement := by
  intro p V _ _ K i C hK hC h
  have he := eval p V K i C hK hC h
  obtain ⟨pos, int, hm⟩ := moment p V K i hK h
  have hu := bound _ (profileEnvMeasure i) (profileCosh p K i h) _ _
    (mul_pos zero_lt_two (Real.cosh_pos h)) pos int he.2.2 hm
  exact ⟨he.2.1, (integral_prod _ he.2.2).symm.trans_le hu⟩

end Parisi
