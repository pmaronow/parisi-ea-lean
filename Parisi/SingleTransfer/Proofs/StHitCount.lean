module
public import Parisi.SingleTransfer.Statements.Orbit

namespace Parisi.SingleTransfer.Proofs

open Parisi.ST

public theorem StHitCount : Parisi.StHitCountStatement := by
  intro d L Z hfree hinv j
  refine Finset.card_le_card_of_injOn (fun a => shiftCol (-a) j) ?_ ?_
  · intro a ha
    exact Finset.mem_coe.mpr (Finset.mem_filter.mp (Finset.mem_coe.mp ha)).2
  · intro a ha b hb hab
    have ha' : shiftCol (-a) j ∈ Z := (Finset.mem_filter.mp (Finset.mem_coe.mp ha)).2
    have hab' : shiftCol (-a) j = shiftCol (-b) j := hab
    have hA : shiftCol a (shiftCol (-a) j) = j := by
      have h := hinv (-a) j
      rwa [neg_neg] at h
    have hB : shiftCol b (shiftCol (-b) j) = j := by
      have h := hinv (-b) j
      rwa [neg_neg] at h
    have key : shiftCol a (shiftCol (-a) j) = shiftCol b (shiftCol (-a) j) := by
      rw [hA, hab', hB]
    exact hfree _ ha' key

end Parisi.SingleTransfer.Proofs
