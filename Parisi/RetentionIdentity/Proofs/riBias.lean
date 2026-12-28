module
public import Parisi.RetentionIdentity.Statements.Sampling

namespace Parisi.RetentionIdentity.Proofs

open Parisi Parisi.Local

private theorem riBias_mark_sum {V : Type} [Fintype V] [DecidableEq V] (a : ℝ)
    (f : Finset V → V → ℝ) (s : Finset V) :
    ∑ i : V, riMark a i s * f s i = bernoulliMass a s / a * ∑ i ∈ s, f s i := by
  have h1 : ∀ i : V, riMark a i s * f s i =
      bernoulliMass a s / a * (if i ∈ s then f s i else 0) := by
    intro i
    unfold riMark riBit
    split_ifs <;> ring
  rw [Finset.sum_congr rfl (fun i _ => h1 i), ← Finset.mul_sum, Finset.sum_ite_mem,
    Finset.univ_inter]

private theorem riBias_subtype_mean {V : Type} [Fintype V] [DecidableEq V]
    (f : Finset V → V → ℝ) (s : Finset V) :
    Parisi.mean (fun i : s => f s i.val) = (∑ i ∈ s, f s i) / (s.card : ℝ) := by
  unfold Parisi.mean
  rw [Fintype.card_coe, Finset.sum_coe_sort s (f s)]

private theorem riBias_core {V : Type} [Fintype V] [DecidableEq V] [Nonempty V] (a : ℝ)
    (ha : 0 < a) (f : Finset V → V → ℝ) :
    Parisi.Local.distinguished a (fun s => Parisi.mean (fun i : s => f s i.val)) =
      Parisi.mean (fun i => ∑ s, riMark a i s * f s i) := by
  have hn : (Fintype.card V : ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_pos (α := V)).ne'
  have ha' : a ≠ 0 := ha.ne'
  have hR : (∑ i : V, ∑ s : Finset V, riMark a i s * f s i) =
      ∑ s : Finset V, bernoulliMass a s / a * ∑ i ∈ s, f s i := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun s _ => riBias_mark_sum a f s)
  simp only [riBias_subtype_mean]
  unfold Parisi.Local.distinguished
  unfold Parisi.mean
  rw [hR, Finset.sum_div]
  refine Finset.sum_congr rfl (fun s _ => ?_)
  split_ifs with hs
  · have hc : (s.card : ℝ) ≠ 0 := by exact_mod_cast hs.card_pos.ne'
    field_simp
  · rw [Finset.not_nonempty_iff_eq_empty.mp hs, Finset.sum_empty]
    simp

public theorem riBias : Parisi.riBiasStatement := by
  unfold Parisi.riBiasStatement
  intro V _ _ _ a ha f
  exact riBias_core a ha f

end Parisi.RetentionIdentity.Proofs
