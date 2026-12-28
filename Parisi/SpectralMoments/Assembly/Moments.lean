module
public import Parisi.SpectralMoments.Statements.Moments
import Mathlib.Tactic.NormNum

public section
namespace Parisi
open Spatial

theorem smDeterministic_of_mask (hm : SmMaskStatement) (hu : SmUnitWaveStatement) :
    SmDeterministicStatement := by
  intro d L hs s v
  let R := act (torusK d L) v
  have hdiff (k) := (hs.2.2.1 R k s).2.1
  have hnorm (k) := (hu d L k s).1
  constructor
  · refine (hm d L hs (highModes d L) (fun k => 1 - wave k s) R
      (act (high d L) (diff s R)) ?_).trans ?_
    · intro k
      rw [(hs.2.2.1 (diff s R) k s).2.2, hdiff]
    · unfold smEnergy
      exact Finset.sum_congr rfl fun k _ => congrArg (· * ‖ft R k‖ ^ 2) (hnorm k)
  · refine (hm d L hs Finset.univ (fun k => 1 - wave k s) R (diff s R) ?_).trans ?_
    · intro k
      rw [ite_eq_left (Finset.mem_univ k), hdiff]
    · unfold smEnergy
      exact Finset.sum_congr rfl fun k _ => congrArg (· * ‖ft R k‖ ^ 2) (hnorm k)

theorem smMoments_of_deterministic (hd : SmDeterministicStatement)
    (hm : SmSpatialMeanStatement) (he : SmEnergyMeanStatement) : SmMomentsStatement := by
  intro p d L i hs hw s a b hab
  have h := hm p d L i hw a b hab
  have e := he p d L i hw
  constructor
  · refine (h (fun v => act (high d L) (diff s (act (torusK d L) v)))).trans
      (Eq.trans ?_ (e (highModes d L) s))
    exact congrArg (smEval p i) (funext fun v => (hd d L hs s v).1)
  · refine (h (fun v => diff s (act (torusK d L) v))).trans (Eq.trans ?_ (e Finset.univ s))
    exact congrArg (smEval p i) (funext fun v => (hd d L hs s v).2)

theorem smLow_of_complement (hm : SmSpinMassStatement) (hl : SmLowModeStatement)
    (hc : SmComplementStatement) (hu : SmUnitWaveStatement)
    (ha : SmAverageLeStatement) (he : SmEnergyMeanStatement) : SmLowStatement := by
  intro p d L i hs hw s
  rw [← he p d L i hw Finset.univ s, ← he p d L i hw (highModes d L) s]
  apply ha p d L i hw
  intro t
  exact hc (Torus d L) (highModes d L) (fun k => smOsc k s * smMode (smOverlap t) k)
    (fun k => ‖ft (smOverlap t) k‖ ^ 2) _
    (mul_nonneg (by norm_num) (sq_nonneg _)) (fun k => sq_nonneg _) (hm d L hs t)
    (fun k hk => hl d L hs _ k s hk (hu d L k s).2)

end Parisi
