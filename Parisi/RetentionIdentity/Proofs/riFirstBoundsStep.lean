module
public import Parisi.RetentionIdentity.Statements.Edges

namespace Parisi.RetentionIdentity.Proofs

open Parisi Parisi.Local

private theorem rowTrace_bounds {V : Type} [Fintype V] [DecidableEq V]
    (p : Parameters) (K : Profile V) (hnn : ∀ i j : V, 0 ≤ K i j)
    (hq : ∀ i j : V, 0 ≤ pairQ p K i j ∧ pairQ p K i j ≤ 1) (i : V) :
    0 ≤ ∑ j, K i j * pairQ p K i j ∧ ∑ j, K i j * pairQ p K i j ≤ row K i := by
  constructor
  · exact Finset.sum_nonneg fun j _ => mul_nonneg (hnn i j) (hq i j).1
  · unfold row
    exact Finset.sum_le_sum fun j _ => mul_le_of_le_one_right (hnn i j) (hq i j).2

private theorem mean_bounds {V : Type} [Fintype V] [Nonempty V] (f g : V → ℝ)
    (hf : ∀ i, 0 ≤ f i) (hfg : ∀ i, f i ≤ g i) :
    0 ≤ mean f ∧ mean f ≤ mean g := by
  have hcard : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  unfold mean
  exact ⟨div_nonneg (Finset.sum_nonneg fun i _ => hf i) hcard.le,
    div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ => hfg i) hcard.le⟩

public theorem riFirstBoundsStep : Parisi.riFirstBoundsStepStatement := by
  intro hR hT
  unfold Parisi.riFirstBoundsStatement
  intro V _ _ _ p K hK
  have hq : ∀ i j : V, 0 ≤ pairQ p K i j ∧ pairQ p K i j ≤ 1 :=
    fun i j => (hR V p K i j).2
  have hnn : ∀ i j : V, 0 ≤ K i j := fun i j => hK.2.1 i j
  rw [hT p V K hK]
  exact mean_bounds _ _ (fun i => (rowTrace_bounds p K hnn hq i).1)
    (fun i => (rowTrace_bounds p K hnn hq i).2)

end Parisi.RetentionIdentity.Proofs
