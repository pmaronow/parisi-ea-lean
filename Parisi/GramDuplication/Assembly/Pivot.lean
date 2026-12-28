module
public import Parisi.GramDuplication.Statements.Pivot

public section
open MeasureTheory OAI.IsingPerceptron
namespace Parisi.GramDuplication

theorem preserving : PreservingStatement := by
  intro P hP e
  refine ⟨by fun_prop, ?_⟩
  exact congrArg ProbabilityMeasure.toMeasure (hP.2 e)

theorem entry_of_events (zero : ZeroEventStatement) (rotate : RotateEventStatement)
    (copies : SwapSumStatement) : EntryStatement := by
  intro P hP hgg n hn i A hA t ht
  obtain ⟨C, hC, hmass, hlink⟩ :=
    rotate P n hn i (preserving P hP (Equiv.swap 0 i.val)) A hA
  have h := zero P hgg n hn C hC t ht
  have hfix : Equiv.swap 0 i.val n = n :=
    Equiv.swap_apply_of_ne_of_ne (by omega) (ne_of_gt i.isLt)
  simp only [hmass, hlink t ht, hfix] at h
  rw [copies n hn i (link P A t i.val)] at h
  change link P A t i.val n =
    (P.toMeasure.real (block n ⁻¹' A) * P.toMeasure.real {R | R 0 1 ∈ t}) / n +
      (∑ j ∈ Finset.univ.erase i, link P A t i.val j.val) / n
  rw [← add_div, ← h, mul_div_cancel_left₀ _ (show (n : ℝ) ≠ 0 by
    exact_mod_cast (show n ≠ 0 by omega))]

theorem pivot_of_entry (entry : EntryStatement) : PivotStatement := by
  intro P hP hgg
  exact (entry P hP hgg).real_map (measurable_subtype_coe (p := fun x : ℝ => x ∈ Set.Icc (-1) 1))

end Parisi.GramDuplication
