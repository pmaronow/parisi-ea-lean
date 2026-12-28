module
public import Parisi.PinProducts.Statements.Orders

namespace Parisi.PinProducts.Proofs

open Parisi Parisi.Spatial
open scoped Classical

variable {d : Dim} {L : Side}

private theorem empty_cond_iff (B U : Finset (Torus d L)) {j : ℕ}
    (D : Fin j → PP.Block B)
    (hcov : (∀ x : B, (∑ l, if x.val ∈ (D l).val then 1 else 0) = PP.index B U x) ↔
      PP.Cover U (PP.sets D)) :
    (∀ x : B, (if x.val ∈ (∅ : Finset (Torus d L)) then 1 else 0) +
      (∑ l, if x.val ∈ (D l).val then 1 else 0) = PP.index B U x) ↔
      PP.Cover U (PP.sets D) := by
  simpa using hcov

public theorem PPSquarefree : Parisi.PPSquarefreeStatement := by
  intro p i d L B U last e hnum hdeg hcov
  have h0 : numerator p i B (PP.test B last) e ∅ = PP.avg (PP.G p i B e) last := by
    rw [hnum ∅]
    simp
  simp only [Spatial.coeff, PP.orders]
  rw [hdeg, Finset.sum_sigma]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm, Finset.sum_filter]
  refine Finset.sum_congr rfl fun D _ => ?_
  refine (Finset.sum_eq_single (∅ : Finset (Torus d L)) ?_ ?_).trans ?_
  · intro A _ hA
    simp [hnum A, hA]
  · intro h
    exact absurd (Finset.empty_mem_powerset B) h
  · simp only [PP.blockTerm, PP.sets]
    rw [h0]
    have hiff := empty_cond_iff B U D (hcov j D)
    split_ifs <;> first
      | exact absurd (hiff.mp ‹_›) ‹_›
      | exact absurd (hiff.mpr ‹_›) ‹_›
      | ring

end Parisi.PinProducts.Proofs
