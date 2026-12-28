module
public import Parisi.UniformLimits.Statements.Selection
public import Parisi.UniformLimits.Statements.BoundedSides

public section
open Filter Topology
namespace Parisi

theorem uniformLimitsSides_of_selection_sideSequences
    (selection : uniformLimitsSelectionStatement)
    (sequences : uniformLimitsSideSequencesStatement) : uniformLimitsSidesStatement := by
  intro r a b hthree
  have hI : ∀ᶠ d in atTop, Nonempty (smallSides d a) := by
    refine hthree.mono fun d hd => ?_
    have hc : ((3 : ℕ) : ℝ) ≤ scale d a := by simpa only [Nat.cast_ofNat] using hd
    exact ⟨⟨⟨3, le_rfl⟩, hc⟩⟩
  have h := selection (fun d => smallSides d a) (fun d i => r d i.val) b hI
  refine (sequences r a b).trans (h.symm.trans ?_)
  constructor
  · intro hu ε hε
    exact (hu ε hε).mono fun _ hd L hL => hd ⟨L, hL⟩
  · intro hu ε hε
    exact (hu ε hε).mono fun _ hd i => hd i.val i.property

theorem uniformLimitsSupremum_of_finiteImage_supBound
    (finiteImage : uniformLimitsFiniteImageStatement)
    (supBound : uniformLimitsSupBoundStatement) : uniformLimitsSupremumStatement := by
  intro r a b hthree
  rw [Metric.nhds_basis_closedBall.tendsto_right_iff]
  refine forall_congr' fun ε => forall_congr' fun _ => ?_
  refine eventually_congr (hthree.mono fun d hd => ?_)
  rw [Metric.mem_closedBall, Real.dist_eq]
  exact supBound (r d) (scale d a) b ε hd
    (finiteImage (fun L => |r d L - b|) (scale d a)).bddAbove

end Parisi
