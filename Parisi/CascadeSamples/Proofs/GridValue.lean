module
public import Parisi.CascadeSamples.Statements.Marginal
public import Parisi.Vendor.IP.OAI.Probability.IsingPerceptron.JointShapes

namespace Parisi.CascadeSamples.Proofs

open Parisi.CascadeSamples

private lemma upper_indicator_at_atom {r : ℕ} (q : Fin (r+1) → UnitQ) (hq : StrictMono q)
    (k : Fin (r+1)) (i : Fin r) :
    (Set.Iic (q i.castSucc))ᶜ.indicator (fun _ => (1 : ℝ)) (q k)
      = if i.val + 1 ≤ k.val then 1 else 0 := by
  by_cases h : i.val + 1 ≤ k.val
  · have hlt : i.castSucc < k := by
      rw [Fin.lt_def, Fin.val_castSucc]
      omega
    have hmem : q k ∈ (Set.Iic (q i.castSucc))ᶜ := by
      rw [Set.mem_compl_iff, Set.mem_Iic, not_le]
      exact hq hlt
    rw [Set.indicator_of_mem hmem]
    simp [h]
  · have hle : k ≤ i.castSucc := by
      rw [Fin.le_def, Fin.val_castSucc]
      omega
    have hnmem : q k ∉ (Set.Iic (q i.castSucc))ᶜ := by
      rw [Set.mem_compl_iff, Set.mem_Iic, not_not]
      exact hq.monotone hle
    rw [Set.indicator_of_notMem hnmem]
    simp [h]

private lemma point_at_atom {r : ℕ} (q : Fin (r+1) → UnitQ) (k : Fin (r+1)) :
    point q k.val = q k := by
  unfold point
  congr 1
  apply Fin.ext
  show min k.val r = k.val
  exact min_eq_left (Nat.le_of_lt_succ k.isLt)

public theorem GridValue : Parisi.CascadeSamples.GridValueStatement := by
  unfold Parisi.CascadeSamples.GridValueStatement
  intro r q hq f k
  unfold steps
  have hsum : (∑ i : Fin r, (values q f (i.val + 1) - values q f i.val) *
      (Set.Iic (q i.castSucc))ᶜ.indicator (fun _ => (1 : ℝ)) (q k))
      = ∑ d : Fin r, (values q f (d.val + 1) - values q f d.val) *
          (if d.val + 1 ≤ k.val then 1 else 0) := by
    apply Finset.sum_congr rfl
    intro i _
    rw [upper_indicator_at_atom q hq k i]
  rw [hsum]
  have htel := OAI.IsingPerceptron.sum_prefix_telescope r k.val
    (Nat.le_of_lt_succ k.isLt) (values q f)
  rw [htel]
  unfold values
  rw [point_at_atom q k]

end Parisi.CascadeSamples.Proofs
