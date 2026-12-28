module
public import Parisi.PinProducts.Statements.Orders

namespace Parisi.PinProducts.Proofs

open Parisi

open scoped Classical in
private theorem filter_mem_eq_self {α : Type} (B U : Finset α) (h : U ⊆ B) :
    B.filter (fun y => y ∈ U) = U := by
  ext y
  simp only [Finset.mem_filter]
  exact ⟨fun hy => hy.2, fun hy => ⟨h hy, hy⟩⟩

open scoped Classical in
private theorem sum_mem_indicator_eq_card {α : Type} (B U : Finset α) (h : U ⊆ B) :
    (∑ x : B, (if x.val ∈ U then 1 else 0 : ℕ)) = U.card := by
  rw [Finset.sum_coe_sort B (fun y => if y ∈ U then 1 else 0)]
  rw [Finset.sum_boole, filter_mem_eq_self B U h]
  simp

public theorem PPDegree : Parisi.PPDegreeStatement := by
  intro d L B U hUB
  unfold PP.index
  convert sum_mem_indicator_eq_card B U hUB

end Parisi.PinProducts.Proofs
