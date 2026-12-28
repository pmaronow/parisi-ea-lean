module
public import Parisi.Stability.Statements.Comparison

public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set Topology
namespace Parisi
open Local Contracts

theorem stabilityCorrection_of_cost (cost : stabilityCostLimitsStatement) :
    stabilityCorrectionStatement := by
  intro sens p C D K' h r s close
  apply (tendsto_zero_iff_abs_tendsto_zero _).mpr
  exact squeeze_zero (fun _ => abs_nonneg _) (fun n =>
    (sens p (D n).V C (D n).K (K' n) (D n).valid (h n) (r.1 n) (s.1 n)).1)
    (cost p C D K' close).2

theorem stabilityIdentity_of_cost (cost : stabilityCostLimitsStatement) :
    stabilityIdentityStatement := by
  intro sens p C D K' h r s close
  have lip : ∀ x y : ℝ, |id x - id y| ≤ 2 * |x-y| := by
    intro x y
    rw [two_mul]
    exact le_add_of_nonneg_right (abs_nonneg _)
  have hf : Tendsto (fun n => oddField p (K' n) id - oddField p (D n).K id) atTop (𝓝 0) :=
    (tendsto_zero_iff_abs_tendsto_zero _).mpr
      (squeeze_zero (fun _ => abs_nonneg _) (fun n =>
        ((sens p (D n).V C (D n).K (K' n) (D n).valid (h n) (r.1 n) (s.1 n)).2.2
          id (fun _ => rfl) lip).2) (cost p C D K' close).1)
  unfold stabilityComplementClose stabilityComplement
  simp only [sub_sub_sub_cancel_left, ← sub_div]
  have hs := hf.neg.div_const p.γ
  simp only [neg_sub, neg_zero, zero_div] at hs
  exact hs

theorem stabilityCentered_of_parts
    (cost : stabilityCostLimitsStatement) (square : stabilitySquareStatement)
    (osc : stabilityOscillationStatement) : stabilityCenteredStatement := by
  intro sens profile cavity p C D K' h r s close
  have finite := fun n => square sens profile cavity p C (D n).V
    (D n).K (K' n) (D n).valid (h n) (r.1 n) (s.1 n)
  exact osc p.γ.toNNReal (Real.toNNReal_pos.mpr p.hγ).ne' (fun n z => barI p (K' n) z - barI p (D n).K z)
    (fun n => stabilityProbe (barI p (D n).K) (barI p (K' n)))
    (fun n => (finite n).1) (fun n => ⟨(finite n).2.1.2.2.1, (finite n).2.1.2.2.2⟩)
    ((tendsto_zero_iff_abs_tendsto_zero _).mpr
      (squeeze_zero (fun _ => abs_nonneg _) (fun n => (finite n).2.2.2) (cost p C D K' close).1))

theorem stabilityComparison_of_parts
    (center : stabilityCenteredStatement) (identity : stabilityIdentityStatement)
    (corr : stabilityCorrectionStatement) : stabilityComparisonStatement := by
  intro sens profile cavity p C C' D K' h r s close
  let B : Radius := ⟨max C.val C'.val, C.property.trans (le_max_left _ _)⟩
  have rB : regular B D := ⟨fun n i => (r.1 n i).trans (le_max_left _ _), r.2⟩
  have sB : regular B (changed D K' h) :=
    ⟨fun n i => (s.1 n i).trans (le_max_right _ _), s.2⟩
  exact ⟨B, rB, sB, center sens profile cavity p B D K' h rB sB close,
    identity sens p B D K' h rB sB close, corr sens p B D K' h rB sB close⟩

end Parisi
