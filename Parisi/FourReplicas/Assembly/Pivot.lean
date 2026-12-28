module
public import Parisi.FourReplicas.Statements.Pivot

public section
noncomputable section
open MeasureTheory
namespace Parisi
open Main

theorem fourRotate_of_relabel (hr : FourRelabelStatement) : FourRotateStatement := by
  intro Λ hΛ f
  let e : Equiv.Perm ℕ := (Equiv.swap 0 1).trans (Equiv.swap 0 2)
  have he₀ : e 0 = 1 := by simp [e, Equiv.swap_apply_def]
  have he₁ : e 1 = 2 := by simp [e]
  have he₂ : e 2 = 0 := by simp [e, Equiv.swap_apply_def]
  have he₃ : e 3 = 3 := by simp [e, Equiv.swap_apply_def]
  have hc (i j : ℕ) : Continuous (fun R : Arr => f (R i j)) :=
    f.continuous.comp ((continuous_apply j).comp (continuous_apply i))
  have ht := (hr Λ hΛ e).2
  refine ⟨(ht (fun R => f (R 0 1)) (fun R => f (R 1 2)) (hc 0 1) ?_).2.2,
    (ht (pairTest f .separate) (fun R => f (R 1 2) * f (R 0 3))
      ((hc 0 1).mul (hc 2 3)) ?_).2.2⟩
  · intro R _
    change f (R (e 0) (e 1)) = _
    rw [he₀, he₁]
  · intro R _
    change f (R (e 0) (e 1)) * f (R (e 2) (e 3)) = _
    rw [he₀, he₁, he₂, he₃]

theorem fourCopies_of_relabel_swaps (hr : FourRelabelStatement) (hs : FourSwapsStatement) :
    FourCopiesStatement := by
  obtain ⟨p, q, h⟩ := hs
  intro Λ hΛ f
  have hc (i j : ℕ) : Continuous (fun R : Arr => f (R i j)) :=
    f.continuous.comp ((continuous_apply j).comp (continuous_apply i))
  have ht : Continuous (pairTest f .share) := (hc 0 1).mul (hc 0 2)
  exact ⟨((hr Λ hΛ p).2 _ (fun R => f (R 1 2) * f (R 0 1)) ht
    (fun R hR => (h R hR f).1)).2.2,
    ((hr Λ hΛ q).2 _ (fun R => f (R 1 2) * f (R 0 2)) ht
    (fun R hR => (h R hR f).2)).2.2⟩

theorem fourSingle_of_marginal (hm : FourMarginalStatement) : FourSingleStatement := by
  intro ν Λ hΛ f
  have ht := (hm ν Λ hΛ).2
  refine ⟨(ht f).2.2, ?_⟩
  let g : C(Signed, ℝ) := ⟨fun x => f x ^ 2, f.continuous.pow 2⟩
  have hw := (ht g).2.2
  change (∫ R, f (R 0 1) ^ 2 ∂Λ.toMeasure) = (∫ x, f x ^ 2 ∂(onSigned ν).toMeasure) at hw
  change (∫ R, f (R 0 1) * f (R 0 1) ∂Λ.toMeasure) = _
  simpa only [pow_two] using hw

theorem fourShared_of_two_single (h₂ : FourGGTwoStatement) (hs : FourSingleStatement) :
    FourSharedStatement := by
  intro ν Λ hΛ f
  obtain ⟨hm, hw⟩ := hs ν Λ hΛ f
  have h := h₂ Λ hΛ.2.2.1 f
  rw [hm, hw] at h
  exact h

theorem fourPivot_of_three_rotate_copies_single (h₃ : FourGGThreeStatement)
    (hr : FourRotateStatement) (hc : FourCopiesStatement) (hs : FourSingleStatement) :
    FourPivotStatement := by
  intro ν Λ hΛ f
  obtain ⟨h₁₂, hd⟩ := hr Λ hΛ.1 f
  obtain ⟨hc₁, hc₂⟩ := hc Λ hΛ.1 f
  have h := h₃ Λ hΛ.2.2.1 f
  rw [hd, h₁₂, (hs ν Λ hΛ f).1, hc₁, hc₂, ← pow_two, ← two_mul] at h
  exact h

theorem fourSolve : FourSolveStatement := by
  intro u w A B ha hb
  refine ⟨(eq_div_iff two_ne_zero).2 ?_, (eq_div_iff three_ne_zero).2 ?_⟩
  · rw [mul_comm, ha, add_comm]
  · rw [mul_comm, hb, ha, ← add_assoc, add_comm _ w, two_mul]

theorem fourTests_of_shared_pivot_solve (ha : FourSharedStatement) (hb : FourPivotStatement)
    (hs : FourSolveStatement) : FourTestsStatement := by
  intro ν Λ hΛ
  exact ⟨hΛ, fun f => hs _ _ _ _ (ha ν Λ hΛ f) (hb ν Λ hΛ f)⟩

end Parisi
