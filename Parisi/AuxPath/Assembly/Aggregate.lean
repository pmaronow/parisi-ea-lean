module
public import Parisi.AuxPath.Statements.Aggregate

public section
namespace Parisi
open Spatial AuxPath

theorem auxPathAggregate_of_leaves
    (linear : auxPathMeanSumStatement) (joint : auxPathPrefixJointStatement)
    (jAvg : auxPathJumpAverageStatement) (pAvg : auxPathPairAverageStatement)
    (jInt : auxPathJumpIntegrateStatement) (jSum : auxPathJumpTotalStatement)
    (pInt : auxPathPairIntegrateStatement) (form : auxPathProjectorFormStatement)
    (spin : auxPathSpinTraceStatement) (tMean : auxPathTraceMeanStatement)
    (rInt : auxPathReplicaIntStatement) (rSum : auxPathReplicaSumStatement)
    (collect : auxPathCollectStatement) : auxPathAggregateStatement := by
  intro avg tower resp hk hr hlog p d L ha hs hp hi he
  have lin := linear p d L he
  have hj := jAvg avg joint p d L ha hs.1 hi
  have ht := pAvg avg joint p d L ha hs.1 hi
  have hsign (x : Torus d L) (σ : Cube d L) : |site x σ| = 1 := by
    unfold site
    cases σ x <;> simp [sign]
  constructor
  · refine jSum p d L lin hj (fun x => jInt p d L x (hj x) ?_)
    intro H
    exact (tower d L ha hs H (site x) (fun σ => (hsign x σ).le)).1
  · refine collect p d L ?_ (rSum rInt form hk hr p d L hp) ?_
    · intro x y
      refine pInt p d L x y (ht x y) ?_ (resp hk hr hlog p d L x y).2
      intro H
      have hb (σ : Cube d L) : |pair x y σ| = 1 := by
        rw [pair, abs_mul, hsign, hsign, one_mul]
      apply (tower d L ha hs H (pair x y) (fun σ => (hb σ).le)).2
      intro σ
      rw [← sq_abs, hb, one_pow]
    · exact fun k h => tMean form spin p d L hp lin k h (fun x y => ht x y k h)

end Parisi
