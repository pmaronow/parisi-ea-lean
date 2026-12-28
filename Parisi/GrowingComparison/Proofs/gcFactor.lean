module
public import Parisi.GrowingComparison.Statements.Expectation

namespace Parisi.GrowingComparison.Proofs

open Parisi.Spatial

private def slotExt {d : Dim} {L : Side}
    (τ : Parisi.gcSlots → Parisi.Spin (Torus d L)) : Config d L :=
  fun j => if h : j ∈ Finset.range 2 then τ ⟨j, h⟩ else fun _ => true

private theorem slotExt_restrict {d : Dim} {L : Side} {F : Test d L} (hF : First 2 F)
    (σ : Config d L) :
    F σ = F (slotExt ((Finset.range 2).restrict σ)) := by
  apply hF
  intro i hi
  have hmem : i ∈ Finset.range 2 := Finset.mem_range.mpr hi
  have h : slotExt ((Finset.range 2).restrict σ) i = σ i := by
    simp [slotExt, hmem]
  exact h.symm

public theorem gcFactor : Parisi.gcFactorStatement := by
  unfold Parisi.gcFactorStatement
  intro d L F hF
  refine ⟨fun τ => F (slotExt τ), ?_⟩
  funext σ
  exact slotExt_restrict hF σ

end Parisi.GrowingComparison.Proofs
