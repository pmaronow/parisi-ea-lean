module
public import Parisi.PinLikelihood.Statements.Factor

namespace Parisi.PinLikelihood.Proofs

private lemma site_not_incident {d : Dim} {L : Side} (B : Finset (Torus d L)) (y : Torus d L) :
    Sum.inl y ∉ Parisi.Spatial.incident B := by
  simp [Parisi.Spatial.incident]

public theorem plOutside : Parisi.plOutsideStatement := by
  unfold Parisi.plOutsideStatement
  intro p d L B z w h
  unfold Parisi.plR
  funext c
  cases c with
  | inl y =>
    simp only [Sum.elim_inl]
    rw [h (Sum.inl y) (Finset.mem_compl.mpr (site_not_incident B y))]
  | inr e =>
    simp only [Sum.elim_inr, Parisi.plClean]
    by_cases hm : Sum.inr e ∈ Parisi.Spatial.incident B
    · simp [Parisi.plKeep, hm]
    · rw [h (Sum.inr e) (Finset.mem_compl.mpr hm)]

end Parisi.PinLikelihood.Proofs
