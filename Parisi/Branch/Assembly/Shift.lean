module
public import Parisi.Branch.Statements.Shift

public section
namespace Parisi
open Branch

theorem branchLipschitz_of_cap (c : BranchCapStatement) (l : BranchCapLipStatement)
    (p : BranchPhaseStatement) (w : BranchWaveStatement) : BranchLipschitzStatement :=
  fun d a R ω hR => w _ R _ ω (c d a R hR).1 (mul_nonneg hR.le (abs_nonneg _))
    (l d a R hR) (p ω)

theorem branchShift_of_square (l : BranchLikelihoodStatement)
    (s : BranchSquareStatement) (t : BranchTranslationStatement) : BranchShiftStatement :=
  fun p a => t p a (l p a).1 (s p a)

theorem branchPointShift_of_shift (s : BranchShiftStatement) (c : BranchCapStatement)
    (l : BranchLikelihoodStatement) (e : BranchCapErrorStatement)
    (q : BranchRegularStatement) (t : BranchArgumentStatement)
    (m : BranchPieceStatement) (i : BranchSplitIntegralStatement)
    (v : BranchSplitStatement) : BranchPointShiftStatement := by
  intro n x ε R hε hR a g
  let k := cap x.d.p (shift ε) R
  let f := fun h : ℝ => x.Q a g (Real.exp (-2*h))
  have hf : Measurable f := ((q n x).2.1 a g).comp
    (show Measurable (fun h : ℝ => Real.exp (-2*h)) by fun_prop)
  have hb : ∀ h, ‖f h‖ ≤ x.d.B :=
    fun h => (q n x).2.2 a g _ (Real.exp_pos (-2*h)).le
  have hk := c x.d.p (shift ε) R hR
  have hm := m n x (q n x) k R hk.1
  have hi := (i n x (v n x) (x.splitTest k) _ hm.1 hm.2).2.1.1 a g
  have hl := (l x.d.p (shift ε)).2
  have he := e x.d.p (shift ε) R f x.d.B hR hb
    (s x.d.p (shift ε) f x.d.B hf hb) hi hk.2 hl.1 hl.2
  have heq : (fun h => f (h+shift ε)) = (fun h => x.Q a g (arg ε h)) := by
    funext h
    exact congrArg (x.Q a g) (t ε hε h)
  rw [heq] at he
  exact he

theorem branchCompare_of_reduction (r : BranchReductionStatement) (c : BranchCapStatement)
    (s : BranchTiltSectionsStatement) (d : BranchIterDiffStatement)
    (p : BranchPointShiftStatement) : BranchCompareStatement := by
  intro n x ε R hε hR
  let k := cap x.d.p (shift ε) R
  obtain ⟨hu, h⟩ := r n x k R (c x.d.p (shift ε) R hR).1
  have hd := d n x (x.atTilt ε) (x.capped k) _ (s n x ε hε).2 hu (p n x ε R hε hR)
  change ‖x.iter (x.atTilt ε)‖ ≤ ‖x.cov k‖ / 2 + _
  rw [h, norm_mul, Complex.norm_two, mul_div_cancel_left₀ _ (two_ne_zero : (2:ℝ) ≠ 0)]
  exact (norm_le_norm_add_norm_sub' _ _).trans (add_le_add le_rfl hd)

end Parisi
