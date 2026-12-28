module
public import Parisi.GibbsSpecification.Statements.Continuity

namespace Parisi.GibbsSpecification.Proofs

open MeasureTheory Set

private noncomputable def clopenIndicator {X : Type} [TopologicalSpace X] {D : Set X}
    (hD : IsClopen D) : C(X, ℝ) :=
  ⟨D.indicator (fun _ => (1 : ℝ)), hD.continuous_indicator continuous_const⟩

private lemma real_eq_integral_clopenIndicator {X : Type} [TopologicalSpace X]
    [MeasurableSpace X] [BorelSpace X] {D : Set X} (hD : IsClopen D)
    (G : Parisi.Law X) :
    ∫ x, clopenIndicator hD x ∂G.toMeasure = G.toMeasure.real D :=
  integral_indicator_one (μ := G.toMeasure) hD.isOpen.measurableSet

private lemma clopenMass_continuous {X : Type} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] {D : Set X} (hD : IsClopen D) :
    Continuous (fun G : Parisi.Law X => G.toMeasure.real D) :=
  (ProbabilityMeasure.continuous_integral_continuousMap (clopenIndicator hD)).congr
    fun G => real_eq_integral_clopenIndicator hD G

public theorem GSClopenMass : Parisi.GSClopenMassStatement := by
  intro d D hD
  exact clopenMass_continuous hD

end Parisi.GibbsSpecification.Proofs

namespace Parisi

public theorem GSClopenMass : Parisi.GSClopenMassStatement :=
  Parisi.GibbsSpecification.Proofs.GSClopenMass

end Parisi
