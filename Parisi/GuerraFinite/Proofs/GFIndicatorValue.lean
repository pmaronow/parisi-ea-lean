module
public import Parisi.GuerraFinite.Statements.Corrections

namespace Parisi.GuerraFinite.Proofs

public theorem GFIndicatorValue : Parisi.GFIndicatorValueStatement := by
  intro tel r q d hq k

  have hK : d 0 + ∑ i : Fin r, (if i.val < k.val then Parisi.gfGap d i else 0) = d k :=
    tel r d k
  have hLast : d 0 + ∑ i : Fin r, (if i.val < (Fin.last r).val then Parisi.gfGap d i else 0)
      = d (Fin.last r) :=
    tel r d (Fin.last r)

  have hAll : ∑ i : Fin r, (if i.val < (Fin.last r).val then Parisi.gfGap d i else 0)
      = ∑ i : Fin r, Parisi.gfGap d i := by
    apply Finset.sum_congr rfl
    intro i _
    simp
  rw [hAll] at hLast

  have hsplit : ∀ j : Fin r,
      (if k.val ≤ j.val then Parisi.gfGap d j else 0)
        + (if j.val < k.val then Parisi.gfGap d j else 0) = Parisi.gfGap d j := by
    intro j
    by_cases h : j.val < k.val
    · have h' : ¬ k.val ≤ j.val := by omega
      simp [h, h']
    · have h' : k.val ≤ j.val := by omega
      simp [h, h']
  have hsum : ∑ j : Fin r,
      ((if k.val ≤ j.val then Parisi.gfGap d j else 0)
        + (if j.val < k.val then Parisi.gfGap d j else 0))
      = ∑ j : Fin r, Parisi.gfGap d j :=
    Finset.sum_congr rfl (fun j _ => hsplit j)
  rw [Finset.sum_add_distrib] at hsum

  have hcond : ∀ j : Fin r, q k ≤ q j.castSucc ↔ k.val ≤ j.val := by
    intro j
    rw [hq.le_iff_le, Fin.le_def, Fin.val_castSucc]
  have hind : Parisi.gfIndicator q d (q k)
      = ∑ j : Fin r, (if k.val ≤ j.val then Parisi.gfGap d j else 0) := by
    unfold Parisi.gfIndicator
    apply Finset.sum_congr rfl
    intro j _
    by_cases h : k.val ≤ j.val
    · have h2 : q k ≤ q j.castSucc := (hcond j).2 h
      simp [h, h2]
    · have h2 : ¬ q k ≤ q j.castSucc := fun h' => h ((hcond j).1 h')
      simp [h, h2]
  rw [hind]
  linarith [hK, hLast, hsum]

end Parisi.GuerraFinite.Proofs
