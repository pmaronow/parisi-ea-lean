module
public import Parisi.SwapRemainder.Statements.Law

namespace Parisi.SwapRemainder.Proofs

open MeasureTheory

private theorem first_eq_fill {d : Parisi.Dim} {L : Parisi.Side} {n : ℕ}
    {U : Parisi.Spatial.Test d L} (hU : Parisi.Spatial.First n U) (σ : Parisi.Spatial.Config d L) :
    U σ = U (Parisi.sRFill (fun j : Fin n => σ j.val)) :=
  hU σ _ (fun i hi => by simp [Parisi.sRFill, Parisi.Spatial.fill, hi])

private theorem indicator_sum {d : Parisi.Dim} {L : Parisi.Side} {n : ℕ}
    {U : Parisi.Spatial.Test d L} (hU : Parisi.Spatial.First n U) (σ : Parisi.Spatial.Config d L) :
    U σ = ∑ z : Parisi.SRTuple d L n,
      (Parisi.sRFiber z).indicator (fun _ => U (Parisi.sRFill z)) σ := by
  rw [Finset.sum_eq_single (fun j : Fin n => σ j.val)]
  · rw [Set.indicator_of_mem (show σ ∈ Parisi.sRFiber (fun j : Fin n => σ j.val) from rfl)]
    exact first_eq_fill hU σ
  · intro z _ hz
    apply Set.indicator_of_notMem
    intro h
    exact hz h.symm
  · intro h
    exact absurd (Finset.mem_univ _) h

private theorem atom_integrable {d : Parisi.Dim} {L : Parisi.Side} {n : ℕ}
    (P : Parisi.Law (Parisi.Spatial.Config d L))
    (hM : ∀ z : Parisi.SRTuple d L n, MeasurableSet (Parisi.sRFiber z))
    (c : ℝ) (z : Parisi.SRTuple d L n) :
    Integrable ((Parisi.sRFiber z).indicator (fun _ => c)) P.toMeasure :=
  (integrable_const c).indicator (hM z)

public theorem SRInner : Parisi.SRInnerStatement := by
  intro d L n P hM U hU
  have hint : ∀ z : Parisi.SRTuple d L n,
      Integrable ((Parisi.sRFiber z).indicator (fun _ => U (Parisi.sRFill z))) P.toMeasure :=
    fun z => atom_integrable P hM _ z
  have hsum := integrable_finsetSum (Finset.univ : Finset (Parisi.SRTuple d L n))
    (fun z (_ : z ∈ Finset.univ) => hint z)
  refine ⟨?_, ?_⟩
  · exact hsum.congr (ae_of_all _ fun σ => (indicator_sum hU σ).symm)
  · rw [integral_congr_ae (ae_of_all _ (indicator_sum hU)),
      integral_finsetSum (Finset.univ : Finset (Parisi.SRTuple d L n))
        (fun z (_ : z ∈ Finset.univ) => hint z)]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [integral_indicator_const _ (hM z), smul_eq_mul]

end Parisi.SwapRemainder.Proofs
