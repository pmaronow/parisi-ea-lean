module
public import Parisi.GuerraFinite.Statements.Corrections

@[expose] public section
noncomputable section
open MeasureTheory Set

namespace Parisi.GuerraFinite.Proofs

private lemma gfCutTerm_integrable (ν : OrderLaw) (a : UnitQ) (c : ℝ) :
    Integrable ((Iic a).indicator (fun _ : UnitQ => c)) ν.toMeasure :=
  (integrable_const c).indicator measurableSet_Iic

private lemma gfIndicator_eq_sum {r : ℕ} (q : Fin (r+1) → UnitQ) (d : Fin (r+1) → ℝ) (x : UnitQ) :
    gfIndicator q d x =
      ∑ j : Fin r, (Iic (q j.castSucc)).indicator (fun _ : UnitQ => gfGap d j) x := by
  simp only [gfIndicator, Set.indicator_apply, Set.mem_Iic]

public theorem GFCdfIntegral : Parisi.GFCdfIntegralStatement := by
  intro ν r q d
  have hint : ∀ j ∈ (Finset.univ : Finset (Fin r)),
      Integrable ((Iic (q j.castSucc)).indicator (fun _ : UnitQ => gfGap d j)) ν.toMeasure :=
    fun j _ => gfCutTerm_integrable ν (q j.castSucc) (gfGap d j)
  refine ⟨?_, ?_⟩
  · have hfun : gfIndicator q d =
        fun x => ∑ j : Fin r, (Iic (q j.castSucc)).indicator (fun _ : UnitQ => gfGap d j) x :=
      funext (gfIndicator_eq_sum q d)
    rw [hfun]
    exact integrable_finsetSum _ hint
  · have hI : ∫ x, gfIndicator q d x ∂ν.toMeasure =
        ∫ x, ∑ j : Fin r, (Iic (q j.castSucc)).indicator (fun _ : UnitQ => gfGap d j) x
          ∂ν.toMeasure := by
      congr 1
    rw [hI, integral_finsetSum _ hint]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_indicator_const (gfGap d j) measurableSet_Iic, smul_eq_mul]
    simp only [Cascade.levels]

end Parisi.GuerraFinite.Proofs
