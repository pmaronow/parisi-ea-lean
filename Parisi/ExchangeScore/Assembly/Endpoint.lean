module
public import Parisi.ExchangeScore.Statements.Endpoint

public section
open MeasureTheory
namespace Parisi
open Spatial

theorem xsAmbient_of_marks (hprob : XsMeasureStatement) (hi : XsIidStatement)
    (hm : XsMarksStatement) : XsAmbientStatement := by
  intro d L π ρ
  have hmarks := hm d L π (hi _ π)
  have htree : MeasurePreserving (xsTreeSwap π) (treeLaw d L) (treeLaw d L) :=
    (MeasurePreserving.id (Cascade.weightLaw (exponent d)).toMeasure).prod hmarks
  let _ := (hprob d L).1
  exact (hi _ ρ).prod htree

theorem xsHamiltonian_of_swaps (he : XsEnergySwapStatement)
    (ho : XsOffsetSwapStatement) : XsHamiltonianStatement := by
  intro d L x s ρ lift p i ω c
  exact congrArg₂ (· + ·) (he d L x s ρ lift p ω.1 c) (ho d L x (x+s) i ω.2 c)

theorem xsSampleSwap_of_hamiltonian (hw : XsWeightsStatement) (ht : XsTuplesStatement)
    (hh : XsHamiltonianStatement) (hp : XsPinSwapStatement)
    (hr : XsTupleSwapStatement) : XsSampleSwapStatement := by
  intro spin rep d L p i B x s hx hy ρ lift n U hU ω
  exact hr d L B (ht rep d L B (hw spin d L B)) x (x+s) _ _
    (hp d L B x (x+s) hx hy _ _ (hh d L x s ρ lift p i ω)) n U hU

theorem xsEndpoint_of_ambient (hl : XsLiftStatement) (ha : XsAmbientStatement)
    (hs : XsSampleSwapStatement) (hn : XsNiceStatement) (hp : XsMeasureStatement)
    (hm : XsSampleStatement) : XsEndpointStatement := by
  intro spin rep p d L aux i B x s n U hU hx hy
  obtain ⟨ρ, lift⟩ := hl d L (Equiv.swap x (x+s))
  have pres := ha d L (Equiv.swap x (x+s)) ρ
  have good := hm rep p d L aux (hp d L).2 (swappedProfile x s 1) i B U (hn d L n U hU)
  let F := xsSample p (swappedProfile x s 1) i B U
  change (∫ ω, F ω ∂ambient d L) = _
  calc
    _ = ∫ ω, F ω ∂(ambient d L).map (xsEnvSwap (Equiv.swap x (x+s)) ρ) := by rw [pres.map_eq]
    _ = ∫ ω, F (xsEnvSwap (Equiv.swap x (x+s)) ρ ω) ∂ambient d L :=
      integral_map pres.measurable.aemeasurable good.1.aestronglyMeasurable
    _ = _ := integral_congr_ae (ae_of_all _ (hs spin rep d L p i B x s hx hy ρ lift n U hU))

theorem xsStart_of_profile : XsStartStatement := by
  intro p d L i B x s U
  have h : swappedProfile x s 0 = torusK d L := by
    funext y z
    simp [swappedProfile]
  unfold along expect
  rw [h]

end Parisi
