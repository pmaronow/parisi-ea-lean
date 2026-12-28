module
public import Parisi.SpinKernel.Statements.Finite

namespace Parisi.SpinKernel.Proofs

open MeasureTheory ProbabilityTheory

private theorem pinEvent_measurableSet {V : Type} [Fintype V] (B : Finset V) :
    MeasurableSet (Parisi.pinEvent B) := by
  have h : Parisi.pinEvent B =
      ⋂ x ∈ B, (fun σ : Parisi.Spin V => σ x) ⁻¹' {true} := by
    ext σ
    simp [Parisi.pinEvent]
  rw [h]
  exact Finset.measurableSet_biInter B fun x _ =>
    (measurable_pi_apply x) (measurableSet_singleton true)

private theorem pinned_eq_cond {V : Type} [Fintype V] (G : Law (Parisi.Spin V)) (B : Finset V)
    (hne : G.toMeasure (Parisi.pinEvent B) ≠ 0) :
    Parisi.pinned G B =
      ⟨ProbabilityTheory.cond G.toMeasure (Parisi.pinEvent B), cond_isProbabilityMeasure hne⟩ := by
  unfold Parisi.pinned
  simp only [hne, ↓reduceDIte]
  rfl

public theorem spinKernelCancel : Parisi.spinKernelCancelStatement := by
  intro V _ G P B hpos hA
  have hne : G.toMeasure (Parisi.pinEvent B) ≠ 0 := hpos.ne'
  have hfin : G.toMeasure (Parisi.pinEvent B) ≠ ⊤ := measure_ne_top _ _
  rw [pinned_eq_cond G B hne]
  apply ProbabilityMeasure.toMeasure_injective
  apply Measure.ext
  intro A hA'
  show ProbabilityTheory.cond G.toMeasure (Parisi.pinEvent B) A = P.toMeasure A
  rw [cond_apply' hA' G.toMeasure]
  have hyp : (G.toMeasure (Parisi.pinEvent B ∩ A)).toReal
      = (G.toMeasure (Parisi.pinEvent B)).toReal * (P.toMeasure A).toReal :=
    hA A hA'
  have hPfin : P.toMeasure A ≠ ⊤ := measure_ne_top _ _
  have hBfin : G.toMeasure (Parisi.pinEvent B ∩ A) ≠ ⊤ := measure_ne_top _ _
  have hmul : G.toMeasure (Parisi.pinEvent B) * P.toMeasure A ≠ ⊤ :=
    ENNReal.mul_ne_top hfin hPfin
  have key : G.toMeasure (Parisi.pinEvent B ∩ A) =
      G.toMeasure (Parisi.pinEvent B) * P.toMeasure A := by
    rw [← ENNReal.toReal_eq_toReal_iff' hBfin hmul, ENNReal.toReal_mul]
    exact hyp
  rw [key, ← mul_assoc, ENNReal.inv_mul_cancel hne hfin, one_mul]

end Parisi.SpinKernel.Proofs
