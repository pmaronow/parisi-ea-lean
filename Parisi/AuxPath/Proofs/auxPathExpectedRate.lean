module
public import Parisi.AuxPath.Statements.Tower

namespace Parisi.AuxPath.Proofs

open Parisi.Spatial (Vec depth levels pathAt delta)

private lemma posAt_zero_eq {d : Dim} {L : Side} (w : Parisi.AuxPath.Hist d L (depth d))
    (k : ℕ) :
    Parisi.AuxPath.posAt 1 (0 : Vec d L) w k = pathAt w k := by
  funext a
  simp [Parisi.AuxPath.posAt, pathAt]

private lemma m_depth_sub {d : Dim} (k : ℕ) (hk : k < depth d) :
    Parisi.AuxPath.m d (depth d - (k+1) + 1) = ((k : ℝ) + 1) / levels d := by
  have hkd : k ≤ depth d := hk.le
  have hc : ((depth d - (k+1) + 1 : ℕ) : ℝ) = (depth d : ℝ) - k := by
    rw [show depth d - (k+1) + 1 = depth d - k by omega, Nat.cast_sub hkd]
  unfold Parisi.AuxPath.m
  rw [hc]
  unfold levels
  push_cast
  ring

public theorem auxPathExpectedRate : Parisi.auxPathExpectedRateStatement := by
  unfold Parisi.auxPathExpectedRateStatement
  intro hpos hscale hflat hnext d L hana hsf H B hB k hk
  try dsimp only
  unfold Parisi.AuxPath.scalarFacts at hsf
  obtain ⟨J, hJ⟩ : ∃ J, depth d - (k+1) = J := ⟨_, rfl⟩
  have hJlt : J < depth d := by omega
  have hJle : J ≤ depth d := hJlt.le
  have hjs : depth d - k = J + 1 := by omega
  have hm : Parisi.AuxPath.m d (J+1) = ((k : ℝ) + 1) / levels d := by
    rw [← hJ]
    exact m_depth_sub k hk
  generalize ha : ((k : ℝ) + 1) / (levels d : ℝ) = a at hm ⊢

  have hupd : ∀ x : Vec d L,
      Parisi.AuxPath.dTwo H B (J+1) x + a * Parisi.AuxPath.dOne H B (J+1) x ^ 2 =
        Parisi.AuxPath.step H 1 J x (fun y =>
          Parisi.AuxPath.dTwo H B J (Parisi.AuxPath.advance 1 x y) +
            a * Parisi.AuxPath.dOne H B J (Parisi.AuxPath.advance 1 x y) ^ 2) := by
    intro x
    have hu := hsf.2.2.2.2.1 H B J hJlt x
    simp only [Parisi.AuxPath.updateRate] at hu
    rw [hm] at hu
    exact hu.2

  have hLHS : Parisi.AuxPath.initial H
      (fun w _ => Parisi.AuxPath.prefixCurv H B k w +
        a * Parisi.AuxPath.prefixMean H B k w ^ 2) =
      Parisi.AuxPath.walk H 1 (depth d) 0 (fun w _ =>
        Parisi.AuxPath.step H 1 J (pathAt w k) (fun y =>
          Parisi.AuxPath.dTwo H B J (Parisi.AuxPath.advance 1 (pathAt w k) y) +
            a * Parisi.AuxPath.dOne H B J (Parisi.AuxPath.advance 1 (pathAt w k) y) ^ 2)) := by
    unfold Parisi.AuxPath.initial
    congr 1
    funext w _
    unfold Parisi.AuxPath.prefixCurv Parisi.AuxPath.prefixMean
    rw [hjs]
    exact hupd (pathAt w k)

  have hRHS : Parisi.AuxPath.initial H
      (fun w _ => Parisi.AuxPath.prefixCurv H B (k+1) w +
        a * Parisi.AuxPath.prefixMean H B (k+1) w ^ 2) =
      Parisi.AuxPath.walk H 1 (depth d) 0 (fun w _ =>
        Parisi.AuxPath.dTwo H B J (pathAt w (k+1)) +
          a * Parisi.AuxPath.dOne H B J (pathAt w (k+1)) ^ 2) := by
    unfold Parisi.AuxPath.initial
    congr 1
    funext w _
    unfold Parisi.AuxPath.prefixCurv Parisi.AuxPath.prefixMean
    rw [hJ]

  have hctl := hsf.1
  unfold Parisi.AuxPath.controls at hctl
  have hpair : Measurable (fun y : Vec d L => (H, y)) :=
    measurable_const.prodMk measurable_id
  have hmO : Measurable (fun y : Vec d L => Parisi.AuxPath.dOne H B J y) :=
    (hctl B J hJle).1.comp hpair
  have hmT : Measurable (fun y : Vec d L => Parisi.AuxPath.dTwo H B J y) :=
    (hctl B J hJle).2.1.comp hpair
  have hgm : Measurable (fun y : Vec d L =>
      Parisi.AuxPath.dTwo H B J y + a * Parisi.AuxPath.dOne H B J y ^ 2) :=
    hmT.add ((hmO.pow_const 2).const_mul a)
  have hgb : ∃ C : ℝ, ∀ y : Vec d L,
      |Parisi.AuxPath.dTwo H B J y + a * Parisi.AuxPath.dOne H B J y ^ 2| ≤ C := by
    refine ⟨2 * ((J : ℝ) + 1) * 1 ^ 2 + |a|, fun y => ?_⟩
    obtain ⟨h1, h2⟩ := (hctl B J hJle).2.2 1 zero_le_one hB H y
    have hsq : Parisi.AuxPath.dOne H B J y ^ 2 ≤ 1 := by
      have := abs_le.mp h1
      nlinarith [this.1, this.2]
    calc |Parisi.AuxPath.dTwo H B J y + a * Parisi.AuxPath.dOne H B J y ^ 2|
        ≤ |Parisi.AuxPath.dTwo H B J y| + |a * Parisi.AuxPath.dOne H B J y ^ 2| :=
          abs_add_le _ _
      _ = |Parisi.AuxPath.dTwo H B J y| + |a| * Parisi.AuxPath.dOne H B J y ^ 2 := by
          rw [abs_mul, abs_of_nonneg (sq_nonneg (Parisi.AuxPath.dOne H B J y))]
      _ ≤ 2 * ((J : ℝ) + 1) * 1 ^ 2 + |a| := by
          have := mul_le_of_le_one_right (abs_nonneg a) hsq
          linarith

  have hN := hnext hpos hscale hflat d L hana H (depth d) le_rfl 0 k hk
    (fun y => Parisi.AuxPath.dTwo H B J y + a * Parisi.AuxPath.dOne H B J y ^ 2) hgm hgb
  simp only [posAt_zero_eq, hJ] at hN
  exact hLHS.trans (hN.symm.trans hRHS.symm)

end Parisi.AuxPath.Proofs
