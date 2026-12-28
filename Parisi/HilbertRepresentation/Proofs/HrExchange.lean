module
public import Parisi.HilbertRepresentation.Statements.Triangle

namespace Parisi.HilbertRepresentation.Proofs

open MeasureTheory

private def relabelArr (e : Equiv.Perm ℕ) (R : Parisi.Arr) : Parisi.Arr :=
  fun i j => R (e i) (e j)

private theorem measurable_relabelArr (e : Equiv.Perm ℕ) :
    Measurable (relabelArr e) := by
  have h : ∀ i j : ℕ, Measurable fun R : Parisi.Arr => R (e i) (e j) :=
    fun i j => (measurable_pi_apply (e j)).comp (measurable_pi_apply (e i))
  exact Measurable.of_eval fun i => Measurable.of_eval fun j => h i j

private theorem arrayRelabel_hrUpper_eq (e : Equiv.Perm ℕ) (R : Parisi.Arr)
    (h : OverlapPaper.completeArray (Parisi.hrUpper R) = Parisi.hrEntries R) :
    OverlapPaper.arrayRelabel e (Parisi.hrUpper R) = Parisi.hrUpper (relabelArr e R) := by
  funext p
  apply Subtype.ext
  exact congrFun (congrFun h (e p.val.1)) (e p.val.2)

public theorem HrExchange : Parisi.HrExchangeStatement := by
  unfold Parisi.HrExchangeStatement
  intro hmeas P hP hae
  unfold OverlapPaper.WeaklyExchangeableOverlapLaw
  intro σ _hσ
  apply ProbabilityMeasure.toMeasure_injective
  have hrel : Measurable (relabelArr σ) := measurable_relabelArr σ
  have hcont : Measurable (OverlapPaper.arrayRelabel σ) :=
    (OverlapPaper.continuous_arrayRelabel σ).measurable
  have hfix : P.toMeasure.map (relabelArr σ) = P.toMeasure :=
    congrArg ProbabilityMeasure.toMeasure (hP.2 σ)
  have hae' : (OverlapPaper.arrayRelabel σ ∘ Parisi.hrUpper) =ᵐ[P.toMeasure]
      (Parisi.hrUpper ∘ relabelArr σ) := by
    filter_upwards [hae] with R hR
    exact arrayRelabel_hrUpper_eq σ R hR
  show (P.toMeasure.map Parisi.hrUpper).map (OverlapPaper.arrayRelabel σ) =
    P.toMeasure.map Parisi.hrUpper
  rw [Measure.map_map hcont hmeas, Measure.map_congr hae', ← Measure.map_map hmeas hrel, hfix]

end Parisi.HilbertRepresentation.Proofs
