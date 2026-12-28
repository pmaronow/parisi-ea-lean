module
public import Parisi.MomentBound.Statements.Rows

namespace Parisi.MomentBound.Proofs

private theorem abs_u_le_one_aux {V : Type} (σ : ℕ → Parisi.Spin V) (i j : ℕ) (x : V) :
    |Parisi.u σ i j x| ≤ 1 := by
  unfold Parisi.u Parisi.sign
  split_ifs <;> norm_num

private theorem abs_sub_le_two_aux {a b : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) :
    |a - b| ≤ 2 := by
  have h1 := abs_le.mp ha
  have h2 := abs_le.mp hb
  rw [abs_le]
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

private theorem abs_sub_le_abs_add_aux (a b : ℝ) : |a - b| ≤ |a| + |b| := by
  rw [abs_le]
  constructor <;> linarith [le_abs_self a, le_abs_self b, neg_le_abs a, neg_le_abs b,
    abs_nonneg a, abs_nonneg b]

public theorem MbEnergy : Parisi.MbEnergyStatement := by
  unfold Parisi.MbEnergyStatement
  intro d L x s σ v hb hv
  unfold Parisi.mbCoeffBounds at hb
  obtain ⟨hsumC, hmaxC⟩ := hb x

  have hU : ∀ y, |Parisi.u σ 0 1 y - Parisi.u σ 0 1 (y + s)| ≤ 2 :=
    fun y => abs_sub_le_two_aux (abs_u_le_one_aux σ 0 1 y) (abs_u_le_one_aux σ 0 1 (y + s))

  have hloc : ∀ y, |v y| ≤ 2 * (|Parisi.mbCoeff x y| + |Parisi.mbCoeff x (y + s)|) := by
    intro y
    rw [hv y, abs_mul]
    calc |Parisi.mbCoeff x y - Parisi.mbCoeff x (y + s)|
          * |Parisi.u σ 0 1 y - Parisi.u σ 0 1 (y + s)|
        ≤ (|Parisi.mbCoeff x y| + |Parisi.mbCoeff x (y + s)|) * 2 :=
          mul_le_mul (abs_sub_le_abs_add_aux _ _) (hU y) (abs_nonneg _) (by positivity)
      _ = 2 * (|Parisi.mbCoeff x y| + |Parisi.mbCoeff x (y + s)|) := by ring

  have hpt : ∀ y, |v y| ≤ 2 / ((d.val : ℕ) : ℝ) := by
    intro y
    have h1 := hmaxC y
    have h2 := hmaxC (y + s)
    calc |v y| ≤ 2 * (|Parisi.mbCoeff x y| + |Parisi.mbCoeff x (y + s)|) := hloc y
      _ ≤ 2 * ((2 * ((d.val : ℕ) : ℝ))⁻¹ + (2 * ((d.val : ℕ) : ℝ))⁻¹) := by linarith
      _ = 2 / ((d.val : ℕ) : ℝ) := by ring

  have hshift : ∑ y, |Parisi.mbCoeff x (y + s)| = ∑ z, |Parisi.mbCoeff x z| :=
    Equiv.sum_comp (Equiv.addRight s) (fun z => |Parisi.mbCoeff x z|)

  have hsumv : ∑ y, |v y| ≤ 8 := by
    calc ∑ y, |v y|
        ≤ ∑ y, 2 * (|Parisi.mbCoeff x y| + |Parisi.mbCoeff x (y + s)|) :=
          Finset.sum_le_sum (fun y _ => hloc y)
      _ = 2 * ∑ y, |Parisi.mbCoeff x y| + 2 * ∑ y, |Parisi.mbCoeff x (y + s)| := by
          simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
      _ ≤ 8 := by
          rw [hshift]
          linarith
  refine ⟨hpt, ?_⟩

  have hsq : ∀ y, v y ^ 2 ≤ 2 / ((d.val : ℕ) : ℝ) * |v y| := by
    intro y
    rw [← sq_abs, sq]
    exact mul_le_mul_of_nonneg_right (hpt y) (abs_nonneg _)
  calc ∑ y, v y ^ 2
      ≤ ∑ y, 2 / ((d.val : ℕ) : ℝ) * |v y| := Finset.sum_le_sum (fun y _ => hsq y)
    _ = 2 / ((d.val : ℕ) : ℝ) * ∑ y, |v y| := by rw [Finset.mul_sum]
    _ ≤ 2 / ((d.val : ℕ) : ℝ) * 8 :=
        mul_le_mul_of_nonneg_left hsumv (by positivity)
    _ = 16 / ((d.val : ℕ) : ℝ) := by ring

end Parisi.MomentBound.Proofs
