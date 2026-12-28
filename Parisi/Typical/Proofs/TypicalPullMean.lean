module
public import Parisi.Typical.Statements.Regression

namespace Parisi.Typical.Proofs

open MeasureTheory

private lemma signed_box_val (s : Parisi.Signed) : Parisi.signed (s : ℝ) = s := by
  unfold Parisi.signed
  exact Set.projIcc_val _ s

private lemma old_enclose_eq (C : Parisi.Local.Radius) (n : ℕ) (g : C(Parisi.Typical.Upper n, ℝ))
    (hE : ∀ R : Parisi.Arr, ∀ i j, (Parisi.Local.enclose C R i j).val = (R i j).val)
    (R : Parisi.Arr) :
    Parisi.Typical.old (c := C.val) g (Parisi.Local.enclose C R) = g (Parisi.Typical.upper n R) := by
  unfold Parisi.Typical.old Parisi.Local.readOff Parisi.Typical.extendTest
  congr 1
  funext i
  dsimp only
  rw [hE]
  exact signed_box_val (R _ _)

public theorem TypicalPullMean : Parisi.TypicalPullMeanStatement := by
  intro C P n g hEc hE hOld
  refine ⟨fun R => old_enclose_eq C n g hE R, ?_⟩
  have hEm : AEMeasurable (Parisi.Local.enclose C) P.toMeasure :=
    hEc.measurable.aemeasurable
  have hm : AEStronglyMeasurable (Parisi.Typical.old (c := C.val) g) (P.toMeasure.map (Parisi.Local.enclose C)) :=
    hOld.aestronglyMeasurable
  have key : Parisi.Local.lawMean (P.map (Parisi.Local.enclose C)) (Parisi.Typical.extendTest g) =
      ∫ R, Parisi.Typical.old (c := C.val) g (Parisi.Local.enclose C R) ∂P.toMeasure := by
    unfold Parisi.Local.lawMean
    rw [ProbabilityMeasure.toMeasure_map]
    exact integral_map (f := Parisi.Typical.old (c := C.val) g) hEm hm
  rw [key, Parisi.Typical.upperMean]
  exact integral_congr_ae (ae_of_all _ fun R => old_enclose_eq C n g hE R)

end Parisi.Typical.Proofs
