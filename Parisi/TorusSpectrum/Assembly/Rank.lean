module
public import Parisi.TorusSpectrum.Statements.Rank

public section
noncomputable section
open Filter Topology
namespace Parisi
open Spatial

theorem TSMoment_of_cycle (fac : TSFactorStatement) (cycle : TSCycleMomentStatement)
    (power : TSPowerStatement) : TSMomentStatement := by
  intro d L h
  rw [fac d L h]
  exact power d L h _ (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le) (cycle L h)

theorem TSTail_of_moment (moment : TSMomentStatement) (markov : TSMarkovStatement)
    (count : TSCountStatement) (arith : TSTailArithmeticStatement) : TSTailStatement := by
  intro d L u hu
  have hN : 0 < (Fintype.card (Torus d L) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  exact arith d.val _ u _ _ _ hN (count markov d L u hu) (moment d L u) (moment d L (-u))

theorem TSRank_of_tail (tail : TSTailStatement) (sq : TSEtaSquareStatement) :
    TSRankStatement := by
  intro d L
  have bound := tail d L (eta d) (sq d).1
  rw [(sq d).2] at bound
  exact bound

theorem TSCutoff_of_limit (lower : TSEtaLowerStatement) (lim : TSEtaLimitStatement) :
    TSCutoffStatement :=
  lower.and (lim.eventually (gt_mem_nhds (half_pos zero_lt_one)))

theorem TSCounts_of_leaves (coord : TSCoordinateStatement) (zeroSum : TSMeanZeroStatement)
    (chord : TSChordStatement) (sumChord : TSSumChordStatement) (fac : TSFactorStatement)
    (power : TSPowerStatement) (markov : TSMarkovStatement) (count : TSCountStatement)
    (arith : TSTailArithmeticStatement) (sq : TSEtaSquareStatement)
    (lower : TSEtaLowerStatement) (lim : TSEtaLimitStatement) : TSCountsStatement :=
  ⟨TSCutoff_of_limit lower lim,
   TSRank_of_tail (TSTail_of_moment
     (TSMoment_of_cycle fac (sumChord chord coord zeroSum) power) markov count arith) sq⟩

end Parisi
