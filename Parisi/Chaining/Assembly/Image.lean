module
public import Parisi.Chaining.Statements.Image

public section
namespace Parisi
open MeasureTheory Contracts Local

theorem chainingLift_of_image_restriction_tail (image : ChainingImageStatement)
    (restrictMax : ChainingRestrictionStatement) (tail : ChainingTailStatement) :
    ChainingLiftStatement := by
  rintro ⟨C, hC, compare⟩
  refine ⟨C, hC, ?_⟩
  intro J T _ _ _ P h hcen heq htail
  obtain ⟨I, m, r, hfin, hn, cover, hd⟩ := image J T h
  let := Fintype.ofFinite I
  obtain ⟨hintX, hintG, hle⟩ := compare J T I P r (fun i => h (r i)) hd
    (fun i => hcen (r i)) (tail J T I P h r hd htail)
  have hX := restrictMax (T → ℝ) T I P (fun v x => x v) r (fun v => by
    obtain ⟨i, hi⟩ := cover v
    exact ⟨i, heq (r i) v hi⟩) hintX
  have hG := restrictMax (J → ℝ) T I (iid J) (fun v => lin (h v)) r (fun v => by
    obtain ⟨i, hi⟩ := cover v
    exact ⟨i, Filter.Eventually.of_forall fun g => congrArg (fun a => lin a g) hi⟩) hintG
  rw [hX.2.2, hG.2.2]
  exact hle

end Parisi
