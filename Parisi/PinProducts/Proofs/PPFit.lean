module
public import Parisi.PinProducts.Statements.Finish

namespace Parisi.PinProducts.Proofs

private theorem fit_exp_bound (C H X D : ℝ) (hC : 0 < C) (hH : 0 < H) (hX : 0 ≤ X) :
    4 * H * X * Real.exp (-D^2) + Real.exp (C * X - D^2) ≤
      Real.exp ((C + 4 * H) * X - D^2) := by
  have hCX : 0 ≤ C * X := mul_nonneg hC.le hX
  have h1 : (1 : ℝ) ≤ Real.exp (C * X) := Real.one_le_exp hCX
  have e1 : C * X - D^2 = C * X + -D^2 := by ring
  have hsplit : Real.exp (C * X - D^2) = Real.exp (C * X) * Real.exp (-D^2) := by
    rw [e1, Real.exp_add]
  have e2 : (C + 4 * H) * X - D^2 = 4 * H * X + (C * X - D^2) := by ring
  have hsplit2 : Real.exp ((C + 4 * H) * X - D^2) =
      Real.exp (4 * H * X) * Real.exp (C * X - D^2) := by
    rw [e2, Real.exp_add]
  have hE : 0 < Real.exp (C * X - D^2) := Real.exp_pos _
  have hA : Real.exp (-D^2) ≤ Real.exp (C * X - D^2) := by
    rw [hsplit]
    exact le_mul_of_one_le_left (Real.exp_pos _).le h1
  have hHX : 0 ≤ 4 * H * X := by positivity
  have hB : 4 * H * X * Real.exp (-D^2) ≤ 4 * H * X * Real.exp (C * X - D^2) :=
    mul_le_mul_of_nonneg_left hA hHX
  have hC' : 4 * H * X + 1 ≤ Real.exp (4 * H * X) := Real.add_one_le_exp _
  have hD : (4 * H * X + 1) * Real.exp (C * X - D^2) ≤
      Real.exp (4 * H * X) * Real.exp (C * X - D^2) :=
    mul_le_mul_of_nonneg_right hC' hE.le
  rw [hsplit2]
  linarith

public theorem PPFit : Parisi.PPFitStatement := by
  unfold Parisi.PPFitStatement
  intro C H X D x y z hC hH hX hxy hzy
  have h3 := abs_sub_le x y z
  rw [abs_sub_comm y z] at h3
  have h4 := add_le_add hxy hzy
  have key := fit_exp_bound C H X D hC hH hX
  linarith

end Parisi.PinProducts.Proofs
