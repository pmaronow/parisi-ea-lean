module
public import Parisi.OddExpansion.Statements.High

namespace Parisi.OddExpansion.Proofs

open Parisi Parisi.Spatial

theorem oeOM_sum_mul_self {d : Dim} {L : Side} (v : Parisi.Spatial.Vec d L) :
    ∑ x, v x * v x = Parisi.Spatial.sizeSq v := by
  unfold Parisi.Spatial.sizeSq
  exact Finset.sum_congr rfl fun x _ => (pow_two (v x)).symm

theorem oeOM_sizeSq_nonneg {d : Dim} {L : Side} (v : Parisi.Spatial.Vec d L) :
    0 ≤ Parisi.Spatial.sizeSq v := by
  unfold Parisi.Spatial.sizeSq
  exact Finset.sum_nonneg fun x _ => sq_nonneg (v x)

theorem oeOM_opBound {d : Dim} {L : Side} {M : Parisi.Spatial.Mat d L} {a : ℝ}
    (h : Parisi.Spatial.OpBound M a) (v : Parisi.Spatial.Vec d L) :
    Parisi.Spatial.sizeSq (Parisi.Spatial.act M v) ≤ a ^ 2 * Parisi.Spatial.sizeSq v := by
  unfold Parisi.Spatial.OpBound at h
  exact h.2 v

theorem oeOM_dot_self {d : Dim} {L : Side} {n : ℕ} (q : Parisi.OETuple d L n → ℝ)
    (F : Parisi.Spatial.Field d L) :
    Parisi.oeDot q F F =
      (∑ u, q u * Parisi.Spatial.sizeSq (F (Parisi.oeExtend u))) /
        (Fintype.card (Parisi.Torus d L) : ℝ) := by
  unfold Parisi.oeDot Parisi.mean
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => ?_
  simp only [Parisi.Spatial.sizeSq, pow_two, Finset.mul_sum]

theorem oeOM_weighted {d : Dim} {L : Side} {n : ℕ} (q : Parisi.OETuple d L n → ℝ)
    (hq : ∀ u, 0 ≤ q u) (J : Parisi.Spatial.Chain d L) (Z : Parisi.Spatial.Field d L)
    (a : ℝ) (hJ : ∀ σ, Parisi.Spatial.OpBound (Parisi.Spatial.matrix J σ false) a) :
    ∑ u, q u * Parisi.Spatial.sizeSq (Parisi.Spatial.applyChain J Z (Parisi.oeExtend u)) ≤
      a ^ 2 * ∑ u, q u * Parisi.Spatial.sizeSq (Z (Parisi.oeExtend u)) := by
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun u _ => ?_
  have h1 : Parisi.Spatial.sizeSq (Parisi.Spatial.applyChain J Z (Parisi.oeExtend u)) ≤
      a ^ 2 * Parisi.Spatial.sizeSq (Z (Parisi.oeExtend u)) :=
    oeOM_opBound (hJ (Parisi.oeExtend u)) (Z (Parisi.oeExtend u))
  calc q u * Parisi.Spatial.sizeSq (Parisi.Spatial.applyChain J Z (Parisi.oeExtend u))
      ≤ q u * (a ^ 2 * Parisi.Spatial.sizeSq (Z (Parisi.oeExtend u))) :=
        mul_le_mul_of_nonneg_left h1 (hq u)
    _ = a ^ 2 * (q u * Parisi.Spatial.sizeSq (Z (Parisi.oeExtend u))) := by ring

theorem oeOM_dot_le {d : Dim} {L : Side} {n : ℕ} (q : Parisi.OETuple d L n → ℝ)
    (hq : ∀ u, 0 ≤ q u) (J : Parisi.Spatial.Chain d L) (Z : Parisi.Spatial.Field d L)
    (a : ℝ) (hJ : ∀ σ, Parisi.Spatial.OpBound (Parisi.Spatial.matrix J σ false) a) :
    Parisi.oeDot q (Parisi.Spatial.applyChain J Z) (Parisi.Spatial.applyChain J Z) ≤
      a ^ 2 * Parisi.oeDot q Z Z := by
  rw [oeOM_dot_self, oeOM_dot_self, ← mul_div_assoc]
  gcongr
  exact oeOM_weighted q hq J Z a hJ

public theorem oeOpMean : Parisi.oeOpMeanStatement := by
  unfold Parisi.oeOpMeanStatement
  intro d L n q hq J Z a ha hJ
  have key := oeOM_dot_le q hq J Z a hJ
  calc Real.sqrt (Parisi.oeDot q (Parisi.Spatial.applyChain J Z) (Parisi.Spatial.applyChain J Z))
      ≤ Real.sqrt (a ^ 2 * Parisi.oeDot q Z Z) := Real.sqrt_le_sqrt key
    _ = Real.sqrt (a ^ 2) * Real.sqrt (Parisi.oeDot q Z Z) :=
        Real.sqrt_mul (sq_nonneg a) _
    _ = a * Real.sqrt (Parisi.oeDot q Z Z) := by rw [Real.sqrt_sq ha]

end Parisi.OddExpansion.Proofs
