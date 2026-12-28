module
public import Parisi.GrowingComparison.Statements.Iteration
public import Parisi.Spatial.Interface
import Mathlib.Tactic.NormNum

public section
open Filter
namespace Parisi
open Spatial Contracts

theorem gcStar_of_geometry (stars : StarGeometryStatement) : gcStarStatement := by
  intro p
  obtain ⟨_, _, h⟩ := stars p
  refine h.mono ?_
  intro d hd L M hm dim size one small
  obtain ⟨B, W, footprint, ref⟩ := (hd L).2 M M hm hm dim
  obtain ⟨_, _, _, _, _, h0, hs, hb⟩ := id footprint
  have few : gcSmallPins d B.card := (Nat.cast_le.mpr hb : (B.card : ℝ) ≤ _).trans size
  have even := ((hd L).1 1 B le_rfl h0 hs (small B.card few)).2 few
  exact ⟨B, W, footprint, ref.2 size, few, even (by simpa using one)⟩

theorem gcInitial_of_regime (reg : gcRegimeStatement) : gcInitialStatement := by
  intro p a c A d L B W sch star
  have h := reg p a c A d L B W sch star 0 (Nat.zero_le _)
  simpa only [countAt, zero_mul, add_zero, radiusAt] using h

theorem gcIteration_of_recursion (reg : gcRegimeStatement) (advance : gcAdvanceStatement) :
    gcIterationStatement := by
  intro p a c A d L B W D sch star recurs disc scalar nonneg
  let m := order a d
  let M := gcCap a A d
  have near : nearPins B := star.footprint.2.2.2.1
  apply scalar.1 (gSum p d L) (gcPath p B c m) nonneg
  · exact (disc _ _ _).2.2.1
  · intro j hj
    have h := (Finset.mem_Icc.mp hj).2.trans (Nat.le_succ _)
    have count := (sch.2.2.2.2 j h).1
    have step := (recurs m _ _ _ B near (reg p a c A d L B W sch star j h)).2
      M M W count count sch.2.2.2.1 star.footprint star.ref
    rw [advance, mul_one] at step
    exact step

theorem gcPositive_of_root (root : gcRootStatement) (advance : gcAdvanceStatement) :
    gcPositiveStatement := by
  intro geom p d L B c A m D law chains near reg recurs
  obtain ⟨input, eqn⟩ := root geom p d L B A m law chains near reg
  have h := (recurs m 2 2 2 B near reg).1 _ _ _ input
  have next := advance p d L B c m 0 D (eta d)
  simp only [countAt, zero_mul, add_zero, radiusAt] at next
  rw [next] at h
  rw [eqn, eqn, ← mul_sub, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 4)]
  exact mul_le_mul_of_nonneg_left h (by norm_num)

theorem gcControl_of_scales (limits : gcLimitsStatement) (power : gcPowerStatement)
    (ratio : gcRatioStatement) : gcControlStatement := by
  intro a U C D T d L ht hd htc hm spec bounds
  obtain ⟨hη, hr, hr'⟩ := limits d L bounds.dim spec
  obtain ⟨b, t, u, v, w, e⟩ := power d (rounds a d) (order a d) C D T hm.1 rfl ht hd htc
  obtain ⟨z, z', z''⟩ := ratio d _ C D hd bounds.upper
  exact ⟨bounds.lower, hη, hr, hr', b, t, u, v, w, e, z, z', z''⟩

theorem gcLow_of_iteration (initial : gcInitialStatement) (iter : gcIterationStatement)
    (pos : gcPositiveStatement) (substStep : gcSubstituteStatement) (collect : gcCollectStatement) :
    gcLowStatement := by
  intro geom p a c A d L B W D T K E law chains sch star recurs disc scalar hg h
  have one := iter p a c A d L B W D sch star recurs disc scalar hg
  have zero := pos geom p d L B c (8*A^2) (order a d) D law chains star.footprint.2.2.2.1
    (initial p a c A d L B W sch star) recurs
  have he : 0 ≤ E := (Real.rpow_nonneg (Nat.cast_nonneg _) _).trans h.floor
  exact zero.trans ((substStep _ _ _ _ _ _ _ _ _ h.etaNonneg hg he h.mult h.initial h.terminal
    h.ratio h.ratioOne one).trans (add_le_add
      (collect _ _ _ _ _ h.large h.etaNonneg hg h.ratioK) le_rfl))

end Parisi
