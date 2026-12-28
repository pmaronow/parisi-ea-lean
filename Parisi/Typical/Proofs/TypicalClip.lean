module
public import Parisi.Typical.Statements.Geometry

namespace Parisi.Typical.Proofs

private theorem continuous_entry {c : ℝ} (i j : ℕ) :
    Continuous (fun R : Parisi.Overlaps c => (R i j).val) :=
  continuous_subtype_val.comp ((continuous_apply j).comp (continuous_apply i))

private theorem continuous_shrink_entry (c : ℝ) (i j : ℕ) :
    Continuous (fun R : Parisi.Overlaps c => Parisi.signed (R i j).val) :=
  (continuous_projIcc (a := -1) (b := 1)).comp (continuous_entry i j)

private theorem continuous_shrink (c : ℝ) :
    Continuous (Parisi.Typical.shrink (c := c)) := by
  unfold Parisi.Typical.shrink
  exact continuous_pi fun i => continuous_pi fun j => continuous_shrink_entry c i j

private theorem continuous_enclose (C : Parisi.Local.Radius) :
    Continuous (Parisi.Local.enclose C) := by
  unfold Parisi.Local.enclose Parisi.Local.clip
  refine continuous_pi fun i => continuous_pi fun j => ?_
  exact (continuous_projIcc (a := -C.val) (b := C.val)).comp (continuous_entry i j)

private theorem mem_box_of_unit (C : Parisi.Local.Radius) {x : ℝ}
    (hx : x ∈ Set.Icc (-1 : ℝ) 1) : x ∈ Set.Icc (-C.val) C.val := by
  obtain ⟨h1, h2⟩ := hx
  have hC := C.property
  exact ⟨by linarith, by linarith⟩

private theorem enclose_entry (C : Parisi.Local.Radius) (R : Parisi.Arr) (i j : ℕ) :
    (Parisi.Local.enclose C R i j).val = (R i j).val := by
  unfold Parisi.Local.enclose Parisi.Local.clip
  have hx : (R i j).val ∈ Set.Icc (-1 : ℝ) 1 := (R i j).property
  rw [Set.projIcc_of_mem _ (mem_box_of_unit C hx)]

private theorem shrink_fixes (c : ℝ) (R : Parisi.Overlaps c)
    (hR : ∀ i j, (R i j).val ∈ Set.Icc (-1 : ℝ) 1) (i j : ℕ) :
    (Parisi.Typical.shrink R i j).val = (R i j).val := by
  unfold Parisi.Typical.shrink Parisi.signed
  rw [Set.projIcc_of_mem _ (hR i j)]

public theorem TypicalClip : Parisi.TypicalClipStatement := by
  intro C
  exact ⟨continuous_shrink C.val, continuous_enclose C, enclose_entry C,
    fun R hR => shrink_fixes C.val R hR⟩

end Parisi.Typical.Proofs
