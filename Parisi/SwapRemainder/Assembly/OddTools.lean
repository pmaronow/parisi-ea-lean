module
public import Parisi.SwapRemainder.Statements.OddTools

public section
namespace Parisi
open Spatial

theorem sROddTools_of_bounds (he : SROddEtaStatement) (hf : SROddFormStatement)
    (hm : SROddMatrixStatement) (hb : SROddBoundsStatement)
    (ht : SROddTransposeStatement) (ha : SROddMeanStatement) : SROddToolsStatement := by
  apply Filter.Eventually.mono he
  intro d hd p L i hc hcol hpath
  refine ⟨hf d L, ?_, ht d L, ?_⟩
  · intro N m n v R b s h
    refine ⟨hm d L N.chain n ?_, hb d L hd.1 hd.2 hc hcol N m n v R b s h⟩
    intro C hC
    exact (hf d L C n (2*R) (h.2.2.2.2.2.2.1.1 C hC).1).1
  · intro n U V a hU hV ha₀ h
    have hs : normSq p i U ≤ a^2 * normSq p i V :=
      ha p d L i hpath.1 n (fun σ x => U σ x ^ 2) (fun σ x => V σ x ^ 2) (a^2)
        (fun x σ τ e => congrArg (fun z : ℝ => z^2) (hU x σ τ e))
        (fun x σ τ e => congrArg (fun z : ℝ => z^2) (hV x σ τ e)) h
    unfold rms
    exact (Real.sqrt_le_sqrt hs).trans_eq (by
      rw [Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq ha₀])

end Parisi
