module
public import Parisi.Branch.Statements.Moment

namespace Parisi.Branch.Proofs

private theorem branchMajor_pos_aux (u v : ℝ) (hu : 0 < u) (huv : 1 ≤ u * v) : 0 < v := by
  by_contra h
  have h' : v ≤ 0 := not_lt.mp h
  nlinarith [mul_nonneg hu.le (neg_nonneg.mpr h')]

private theorem branchMajor_m_le_aux (u v m : ℝ) (hu : 0 < u) (huv : 1 ≤ u * v) (hm : m = v / u) :
    0 ≤ m ∧ m ≤ v ^ 2 := by
  have hv : 0 < v := branchMajor_pos_aux u v hu huv
  have hmu : m * u = v := by
    rw [hm]
    field_simp
  constructor
  · rw [hm]
    positivity
  · have key : m * u ≤ v ^ 2 * u := by
      rw [hmu]
      nlinarith [mul_nonneg hv.le (sub_nonneg.mpr huv)]
    nlinarith [key, hu]

private theorem branchMajor_sq_aux (m v : ℝ) (hm0 : 0 ≤ m) (hmv : m ≤ v ^ 2) : m ^ 2 ≤ v ^ 4 := by
  have h := mul_le_mul hmv hmv hm0 (sq_nonneg v)
  nlinarith [h]

public theorem BranchMajor : Parisi.BranchMajorStatement := by
  unfold Parisi.BranchMajorStatement
  intro u v r m hu huv hr hm
  obtain ⟨hm0, hmv⟩ := branchMajor_m_le_aux u v m hu huv hm
  have hv4 : 0 ≤ v ^ 4 := by positivity
  have h1 : v ^ 2 ≤ 1 + v ^ 4 := by
    nlinarith [sq_nonneg (v ^ 2 - 1), sq_nonneg v]
  have hsq : m ^ 2 ≤ v ^ 4 := branchMajor_sq_aux m v hm0 hmv
  refine ⟨by linarith, ?_, ?_⟩
  · linarith
  · linarith

end Parisi.Branch.Proofs
