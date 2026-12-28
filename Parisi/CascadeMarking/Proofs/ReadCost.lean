module
public import Parisi.CascadeMarking.Statements.Prefix

namespace Parisi.CascadeMarking.Proofs

open Parisi.CascadeMarking

private theorem summand_split {r : ℕ} {T : Type} (g : Fin r → T → ℝ) (i : Fin r)
    (s : Fin r → T) (a : T) (j : Fin r) :
    (if j.val < i.val + 1 then g j (writeMark r i.val (s, a) j) else 0)
      = (if j.val < i.val then g j (s j) else 0) + (if j = i then g i a else 0) := by
  by_cases hlt : j.val < i.val
  · have hne : j ≠ i := fun e => by rw [e] at hlt; exact lt_irrefl _ hlt
    have hne' : ¬ j.val = i.val := by omega
    have h1 : j.val < i.val + 1 := by omega
    simp [writeMark, h1, hlt, hne, hne']
  · by_cases heq : j.val = i.val
    · have hj : j = i := Fin.ext heq
      subst hj
      simp [writeMark]
    · have hne : j ≠ i := fun e => heq (by rw [e])
      have h1 : ¬ j.val < i.val + 1 := by omega
      simp [h1, hlt, hne]

public theorem ReadCost : Parisi.CascadeMarking.ReadCostStatement := by
  intro r T g i s a
  unfold prefixCost
  simp only [summand_split]
  rw [Finset.sum_add_distrib]
  simp

end Parisi.CascadeMarking.Proofs
