module
public import Parisi.PinSeries.Statements.Boxes

namespace Parisi.PinSeries.Proofs

open MeasureTheory

private lemma zero_mem_psBox (d : Parisi.Dim) (r : ℕ) :
    (0 : Parisi.Spatial.Leaves d) ∈ Parisi.psBox d r := by
  simp [Parisi.psBox, Fintype.mem_piFinset]

private lemma psBoxBase_of_pos (d : Parisi.Dim) (r : ℕ) (w : Parisi.Law (Parisi.Spatial.Leaves d))
    (h : 0 < Parisi.psBoxMass r w) :
    Parisi.psBase (Parisi.psWeight r w) ∧ ∑ α, Parisi.psWeight r w α = 1 := by
  have hw : ∀ α : Parisi.PsLeaf d r,
      Parisi.psWeight r w α = w.toMeasure.real {α.val} / Parisi.psBoxMass r w := by
    intro α
    simp [Parisi.psWeight, h]
  have hsum : ∑ α, Parisi.psWeight r w α = 1 := by
    rw [Finset.sum_congr rfl (fun α _ => hw α), ← Finset.sum_div]
    exact div_self h.ne'
  refine ⟨?_, hsum⟩
  unfold Parisi.psBase
  refine ⟨fun α => ?_, ?_⟩
  · rw [hw α]
    exact div_nonneg measureReal_nonneg h.le
  · rw [hsum]
    exact one_pos

private lemma psBoxBase_of_nonpos (d : Parisi.Dim) (r : ℕ) (w : Parisi.Law (Parisi.Spatial.Leaves d))
    (h : ¬ 0 < Parisi.psBoxMass r w) :
    Parisi.psBase (Parisi.psWeight r w) ∧ ∑ α, Parisi.psWeight r w α = 1 := by
  have hw : ∀ α : Parisi.PsLeaf d r,
      Parisi.psWeight r w α = if α.val = 0 then 1 else 0 := by
    intro α
    simp [Parisi.psWeight, h]
  have key : ∑ α : Parisi.PsLeaf d r, (if α.val = 0 then (1 : ℝ) else 0) =
      ∑ x ∈ Parisi.psBox d r, (if x = 0 then (1 : ℝ) else 0) :=
    Finset.sum_coe_sort (Parisi.psBox d r) (fun x => if x = 0 then (1 : ℝ) else 0)
  have hsum : ∑ α, Parisi.psWeight r w α = 1 := by
    rw [Finset.sum_congr rfl (fun α _ => hw α), key]
    simp [zero_mem_psBox d r]
  refine ⟨?_, hsum⟩
  unfold Parisi.psBase
  refine ⟨fun α => ?_, ?_⟩
  · rw [hw α]
    split_ifs <;> norm_num
  · rw [hsum]
    exact one_pos

public theorem PsBoxBase : Parisi.PsBoxBaseStatement := by
  intro d r w
  by_cases h : 0 < Parisi.psBoxMass r w
  · exact psBoxBase_of_pos d r w h
  · exact psBoxBase_of_nonpos d r w h

end Parisi.PinSeries.Proofs
