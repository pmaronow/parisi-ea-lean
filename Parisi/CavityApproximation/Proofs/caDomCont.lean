module
public import Parisi.CavityApproximation.Statements.Continuity

namespace Parisi.CavityApproximation.Proofs

open MeasureTheory Filter Set Topology

public theorem caDomCont : Parisi.caDomContStatement := by
  unfold Parisi.caDomContStatement
  intro hF hAct hDom p C n hn h B hB
  unfold Parisi.caFContinuousStatement at hF
  unfold Parisi.caActContinuousStatement at hAct
  unfold Parisi.caDominationStatement at hDom
  have hBc : ContinuousOn B {R | Parisi.Gram R} := by
    unfold Parisi.caFactor at hB
    exact hB.1
  obtain ⟨hInt, hBound⟩ := hDom p C n hn h B hB

  have hbound : ∀ R : Parisi.Overlaps C, Parisi.Gram R → ∀ z : Parisi.CaVec n,
      ‖Parisi.caF h (Parisi.caAct (B R) z)‖ ≤ Parisi.caDom (n := n) (p.t * C) h z := by
    intro R hR z
    rw [Real.norm_eq_abs]
    exact hBound R hR z

  have hmeas : ∀ R : Parisi.Overlaps C,
      AEStronglyMeasurable (fun z : Parisi.CaVec n => Parisi.caF h (Parisi.caAct (B R) z))
        (Parisi.iid (Fin n)).toMeasure := by
    intro R
    have hc : Continuous (fun z : Parisi.CaVec n => Parisi.caF h (Parisi.caAct (B R) z)) :=
      (hF n hn h).comp (hAct n (B R)).1
    exact hc.aestronglyMeasurable

  have hintegrable : ∀ R : Parisi.Overlaps C, Parisi.Gram R →
      Integrable (fun z : Parisi.CaVec n => Parisi.caF h (Parisi.caAct (B R) z))
        (Parisi.iid (Fin n)).toMeasure := by
    intro R hR
    exact Integrable.mono' hInt (hmeas R) (ae_of_all _ fun z => hbound R hR z)

  have hcontz : ∀ z : Parisi.CaVec n,
      ContinuousOn (fun R : Parisi.Overlaps C => Parisi.caF h (Parisi.caAct (B R) z))
        {R | Parisi.Gram R} := by
    intro z
    have hfc : Continuous (fun D : Fin n → Parisi.CaVec n => Parisi.caAct D z) :=
      (hAct n (fun _ => 0)).2 z
    exact (hF n hn h).comp_continuousOn (hfc.comp_continuousOn hBc)
  refine ⟨fun R hR => hintegrable R hR, ?_⟩
  exact continuousOn_of_dominated (μ := (Parisi.iid (Fin n)).toMeasure)
    (F := fun R z => Parisi.caF h (Parisi.caAct (B R) z))
    (bound := Parisi.caDom (n := n) (p.t * C) h)
    (fun R _ => hmeas R)
    (fun R hR => ae_of_all _ fun z => hbound R hR z)
    hInt
    (ae_of_all _ fun z => hcontz z)

end Parisi.CavityApproximation.Proofs
