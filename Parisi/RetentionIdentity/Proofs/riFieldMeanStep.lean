module
public import Parisi.RetentionIdentity.Statements.Finite

namespace Parisi.RetentionIdentity.Proofs

open MeasureTheory ProbabilityTheory
open Parisi Parisi.Local

private lemma barI_integrable_of_sites (p : Parameters) {V : Type} [Fintype V] [DecidableEq V]
    [Nonempty V] (K : Profile V)
    (hint : ∀ i : V, Integrable (siteI p K i) (gaussianReal 0 p.γ.toNNReal)) :
    Integrable (barI p K) (gaussianReal 0 p.γ.toNNReal) := by
  have hsum : Integrable (fun h => ∑ i, siteI p K i h) (gaussianReal 0 p.γ.toNNReal) :=
    integrable_finsetSum Finset.univ fun i _ => hint i
  exact hsum.div_const (Fintype.card V : ℝ)

private lemma atField_barI_eq_mean (p : Parameters) {V : Type} [Fintype V] [DecidableEq V]
    [Nonempty V] (K : Profile V)
    (hint : ∀ i : V, Integrable (siteI p K i) (gaussianReal 0 p.γ.toNNReal)) :
    atField p (barI p K) = mean (fun i => atField p (siteI p K i)) := by
  simp only [atField, barI, mean]
  rw [integral_div, integral_finsetSum Finset.univ fun i _ => hint i]

public theorem riFieldMeanStep : Parisi.riFieldMeanStepStatement := by
  intro hsite p V _ _ _ K hK
  have hint : ∀ i : V, Integrable (siteI p K i) (gaussianReal 0 p.γ.toNNReal) :=
    fun i => (hsite p V K hK i).2.1
  exact ⟨barI_integrable_of_sites p K hint, atField_barI_eq_mean p K hint⟩

end Parisi.RetentionIdentity.Proofs
