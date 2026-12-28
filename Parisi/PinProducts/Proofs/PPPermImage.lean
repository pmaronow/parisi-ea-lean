module
public import Parisi.PinProducts.Statements.Orders

namespace Parisi.PinProducts.Proofs

open Parisi
open scoped Classical

variable {d : Dim} {L : Side}

private lemma mem_orders_iff {B U : Finset (Torus d L)} (r : PP.Order B) :
    r ∈ PP.orders B U ↔ r.1 ≤ U.card ∧ PP.Cover U (PP.sets r.2) := by
  obtain ⟨j, D⟩ := r
  simp only [PP.orders, Finset.mem_sigma, Finset.mem_range, Finset.mem_filter,
    Finset.mem_univ, true_and, Nat.lt_add_one_iff]

private lemma cover_perm {k : ℕ} (S : Fin k → Finset (Torus d L))
    (hne : ∀ l, (S l).Nonempty) (hdisj : ∀ l m, l ≠ m → Disjoint (S l) (S m))
    (a : Equiv.Perm (Fin k)) :
    PP.Cover (PP.total S) (fun l => S (a l)) := by
  refine ⟨fun l => hne (a l), fun l m hlm => hdisj (a l) (a m) (fun h => hlm (a.injective h)), ?_⟩
  ext x
  simp only [PP.total, Finset.mem_biUnion, Finset.mem_univ, true_and]
  exact ⟨fun ⟨l, h⟩ => ⟨a l, h⟩,
    fun ⟨l, h⟩ => ⟨a.symm l, by rw [Equiv.apply_symm_apply]; exact h⟩⟩

public theorem PPPermImage : Parisi.PPPermImageStatement := by
  intro d L B k S T hB hk hinj
  have hsub : ∀ l, S l ⊆ B := fun l => (hB.1 l).1
  have hne : ∀ l, (S l).Nonempty := fun l => (hB.1 l).2.1.1
  have hdisj : ∀ l m, l ≠ m → Disjoint (S l) (S m) := fun l m h => (hB.2 l m h).1
  refine ⟨fun a => ⟨k, fun l => ⟨S (a l), hsub (a l), hne (a l)⟩⟩, ?_, ?_⟩
  · intro a b h
    obtain ⟨-, hH⟩ := Sigma.mk.inj h
    have hf := eq_of_heq hH
    refine Equiv.ext fun l => hinj ?_
    exact congrArg Subtype.val (congrFun hf l)
  · ext r
    rw [Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨-, e, he⟩
      obtain ⟨j, D⟩ := r
      have he' : ∀ l, (D l).val = S (e l) := fun l => he l
      have hjk : j = k := by simpa using Fintype.card_congr e
      subst hjk
      exact ⟨e, Finset.mem_univ _,
        Sigma.ext rfl (heq_of_eq (funext fun l => Subtype.ext (he' l).symm))⟩
    · rintro ⟨a, -, rfl⟩
      exact ⟨(mem_orders_iff _).mpr ⟨hk, cover_perm S hne hdisj a⟩, a, fun l => rfl⟩

end Parisi.PinProducts.Proofs
