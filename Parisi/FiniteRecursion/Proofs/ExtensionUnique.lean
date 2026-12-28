module
public import Parisi.FiniteRecursion.Statements.Closure
public import Mathlib.Data.List.OfFn

namespace Parisi.FiniteRecursion.Proofs

open Parisi.Cascade Parisi.Contracts

private theorem agree_on_grid (p : Parameters) (F G : OrderLaw → ℝ → ℝ)
    (hF : ExtendsRecursion p F) (hG : ExtendsRecursion p G)
    (ν : OrderLaw) (r : ℕ) (q : Fin (r+1) → UnitQ) (hq : AtomicGrid ν q) :
    F ν = G ν := by
  have hl : (List.ofFn q).Pairwise (· < ·) :=
    List.pairwise_ofFn.mpr (fun _ _ hij => hq.1 hij)
  have hmem : ∀ᵐ x ∂ν.toMeasure, x ∈ List.ofFn q := by
    filter_upwards [hq.2.2] with x hx
    exact (List.mem_ofFn' q x).mpr hx
  rw [hF.2 ν (List.ofFn q) hl hmem, hG.2 ν (List.ofFn q) hl hmem]

public theorem ExtensionUnique : Parisi.FiniteRecursion.ExtensionUniqueStatement := by
  intro atoms p F G hF hG
  funext ν h
  refine atoms.1.induction (P := fun μ => F μ h = G μ h) ?_ ?_ ν
  · intro μ hμ
    obtain ⟨r, q, hq⟩ := atoms.2.1 μ hμ
    exact congrFun (agree_on_grid p F G hF hG μ r q hq) h
  · exact isClosed_eq (hF.1 h) (hG.1 h)

end Parisi.FiniteRecursion.Proofs
