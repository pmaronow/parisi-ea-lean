module
public import Parisi.AuxPath.Statements.Tower

namespace Parisi.AuxPath.Proofs

open Parisi Parisi.Spatial Parisi.AuxPath

private theorem square_allowed {d : Dim} {L : Side} {H B : Cube d L → ℝ}
    (hreg : prefixRegular H B) (k : ℕ) (hk : k ≤ depth d) :
    allowed (fun (w : Hist d L (depth d)) (_ : Cube d L) => prefixMean H B k w ^ 2) 1 := by
  have hm : Measurable (prefixMean H B k) := (hreg k hk).1.1
  have hb : ∀ w, |prefixMean H B k w| ≤ 1 := (hreg k hk).2.1
  refine ⟨zero_le_one, ?_, ?_⟩
  · exact (hm.pow_const 2).comp measurable_fst
  · intro w _
    have h2 := abs_le.mp (hb w)
    rw [abs_of_nonneg (sq_nonneg _)]
    nlinarith [h2.1, h2.2]

private theorem prefixSquare_bounds {d : Dim} {L : Side} {H B : Cube d L → ℝ}
    (hr : rootLinear H) (hreg : prefixRegular H B) (k : ℕ) (hk : k ≤ depth d) :
    0 ≤ prefixSquare H B k ∧ prefixSquare H B k ≤ 1 := by
  have hall := square_allowed hreg k hk
  have hnn : ∀ (w : Hist d L (depth d)) (σ : Cube d L), 0 ≤ prefixMean H B k w ^ 2 :=
    fun w _ => sq_nonneg _
  exact hr.2.2 (fun (w : Hist d L (depth d)) (_ : Cube d L) => prefixMean H B k w ^ 2) 1 hall hnn

public theorem auxPathEnergySum : Parisi.auxPathEnergySumStatement := by
  unfold Parisi.auxPathEnergySumStatement
  intro d L H B hr hreg hjump
  have hsum : ∑ k ∈ Finset.range (depth d), jumpSq H B k
      = ∑ k ∈ Finset.range (depth d), (prefixSquare H B (k+1) - prefixSquare H B k) :=
    Finset.sum_congr rfl (fun k hk => hjump k (Finset.mem_range.mp hk))
  have htel := Finset.sum_range_sub (prefixSquare H B) (depth d)
  have h0 := prefixSquare_bounds hr hreg 0 (Nat.zero_le _)
  have hn := prefixSquare_bounds hr hreg (depth d) le_rfl
  rw [hsum]
  linarith [htel, h0.1, hn.2]

end Parisi.AuxPath.Proofs
