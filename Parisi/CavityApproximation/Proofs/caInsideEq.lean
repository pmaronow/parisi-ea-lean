module
public import Parisi.CavityApproximation.Statements.Continuity

namespace Parisi.CavityApproximation.Proofs

open MeasureTheory ProbabilityTheory

public theorem caInsideEq : Parisi.caInsideEqStatement := by
  unfold Parisi.caInsideEqStatement
  intro hF hAct hReal hKer p C n hn h R B hrows hint
  have hFc : Continuous (Parisi.caF (n := n) h) := hF n hn h
  have hBc : Continuous (Parisi.caAct B) := (hAct n B).1
  have hRead : Measurable (Parisi.caRead (n := n)) := (hKer p C n).1
  have hmapEq : (Parisi.iid (Fin n)).toMeasure.map (Parisi.caAct B)
      = (Parisi.Cascade.blockNormal p R n).map Parisi.caRead :=
    hReal p C n n R B hrows
  have hFm : ∀ μ : Measure (CaVec n), AEStronglyMeasurable (Parisi.caF (n := n) h) μ :=
    fun μ => hFc.measurable.aestronglyMeasurable
  have hInt1 : Integrable (fun y => Parisi.caF h (Parisi.caRead y))
      (Parisi.Cascade.blockNormal p R n) := by
    have hmap : Integrable (Parisi.caF (n := n) h)
        ((Parisi.Cascade.blockNormal p R n).map Parisi.caRead) := by
      rw [← hmapEq]
      exact (integrable_map_measure (hFm _) hBc.measurable.aemeasurable).2 hint
    exact (integrable_map_measure (hFm _) hRead.aemeasurable).1 hmap
  have hint2 : Parisi.caInside p n h R
      = ∫ z, Parisi.caF h (Parisi.caAct B z) ∂(Parisi.iid (Fin n)).toMeasure := by
    unfold Parisi.caInside
    calc ∫ y, Parisi.caF h (Parisi.caRead y) ∂(Parisi.Cascade.blockNormal p R n)
        = ∫ y, Parisi.caF h y ∂((Parisi.Cascade.blockNormal p R n).map Parisi.caRead) :=
          (integral_map hRead.aemeasurable (hFm _)).symm
      _ = ∫ y, Parisi.caF h y ∂((Parisi.iid (Fin n)).toMeasure.map (Parisi.caAct B)) := by
          rw [hmapEq]
      _ = ∫ z, Parisi.caF h (Parisi.caAct B z) ∂(Parisi.iid (Fin n)).toMeasure :=
          integral_map hBc.measurable.aemeasurable (hFm _)
  exact ⟨hInt1, hint2⟩

end Parisi.CavityApproximation.Proofs
