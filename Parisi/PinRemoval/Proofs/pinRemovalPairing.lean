module
public import Parisi.PinRemoval.Statements.Marks

@[expose] public section
noncomputable section
open MeasureTheory
namespace Parisi.PinRemoval.Proofs

open Parisi Parisi.PinRemoval Parisi.Spatial Parisi.Cascade

variable {d : Dim} {L : Side}

private lemma child_mem_nodes {S : Finset (Leaves d)} {a : Leaves d} (ha : a ∈ S)
    (i : Fin (depth d)) : (⟨i, child a i⟩ : Node d) ∈ nodes S := by
  unfold nodes
  exact Finset.mem_biUnion.2 ⟨a, ha, Finset.mem_image.2 ⟨i, Finset.mem_univ _, rfl⟩⟩

private lemma count_common {S : Finset (Leaves d)} {a : Leaves d} (ha : a ∈ S) (b : Leaves d) :
    (∑ q : ↥(nodes S), if (q : Node d).2 = child a (q : Node d).1 ∧
        (q : Node d).2 = child b (q : Node d).1 then (1 : ℝ) else 0) =
      ∑ i : Fin (depth d), if child a i = child b i then (1 : ℝ) else 0 := by
  rw [Finset.sum_coe_sort (nodes S) (fun q : Node d => if q.2 = child a q.1 ∧
        q.2 = child b q.1 then (1 : ℝ) else 0)]
  symm
  refine Finset.sum_bij_ne_zero (fun i _ _ => (⟨i, child a i⟩ : Node d)) ?_ ?_ ?_ ?_
  · intro i _ _
    exact child_mem_nodes ha i
  · intro i _ _ j _ _ h
    exact congrArg Sigma.fst h
  · intro q _ hne
    obtain ⟨j, c⟩ := q
    dsimp only at hne
    by_cases h : c = child a j ∧ c = child b j
    · obtain ⟨h1, h2⟩ := h
      subst h1
      exact ⟨j, Finset.mem_univ _, by simp [h2], rfl⟩
    · simp [h] at hne
  · intro i _ _
    dsimp only
    by_cases h : child a i = child b i <;> simp [h]

private lemma pointwise {S : Finset (Leaves d)} (u v : Pair d L S) (B : Finset (Torus d L))
    (hδ : 0 ≤ delta d) (j : Col d L S) :
    (variances S ∅ j - variances S B j) * (coeffs S u j * coeffs S v j) =
      (if j.1.val.2 = child u.2.val j.1.val.1 ∧ j.1.val.2 = child v.2.val j.1.val.1
        then (1 : ℝ) else 0) *
        (delta d * (if j.2 ∈ B then sign (u.1 j.2) * sign (v.1 j.2) else 0)) := by
  have hsq : Real.sqrt (delta d) * Real.sqrt (delta d) = delta d := Real.mul_self_sqrt hδ
  unfold variances coeffs
  split_ifs <;> first
    | (simp_all; done)
    | (exfalso; tauto)
    | linear_combination (sign (u.1 j.2) * sign (v.1 j.2)) * hsq

private lemma common_term {S : Finset (Leaves d)} (u v : Pair d L S) (B : Finset (Torus d L))
    (a : ↥(nodes S)) :
    (∑ x : Torus d L, (if (a : Node d).2 = child u.2.val (a : Node d).1 ∧
        (a : Node d).2 = child v.2.val (a : Node d).1 then (1 : ℝ) else 0) *
        (delta d * (if x ∈ B then sign (u.1 x) * sign (v.1 x) else 0))) =
      (if (a : Node d).2 = child u.2.val (a : Node d).1 ∧
        (a : Node d).2 = child v.2.val (a : Node d).1 then (1 : ℝ) else 0) *
        (delta d * ∑ x ∈ B, sign (u.1 x) * sign (v.1 x)) := by
  rw [← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_ite_mem, Finset.univ_inter]

public theorem pinRemovalPairing : Parisi.pinRemovalPairingStatement := by
  intro d L S _ hδ B u v
  have hδ' : 0 ≤ delta d := le_of_lt hδ
  unfold gram pairing
  simp only [Pi.sub_apply]
  rw [Finset.sum_congr rfl (fun j _ => pointwise u v B hδ' j)]
  simp only [Fintype.sum_prod_type]
  rw [Finset.sum_congr rfl (fun a _ => common_term u v B a)]
  rw [← Finset.sum_mul, count_common u.2.property (v.2.val), Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs <;> ring

end Parisi.PinRemoval.Proofs
