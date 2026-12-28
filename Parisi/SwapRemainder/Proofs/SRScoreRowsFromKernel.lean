module
public import Parisi.SwapRemainder.Statements.Score

namespace Parisi.SwapRemainder.Proofs

private lemma sign_abs_one (b : Bool) : |Parisi.sign b| = 1 := by
  cases b <;> simp [Parisi.sign]

private lemma u_abs_one {d : Parisi.Dim} {L : Parisi.Side} (σ : ℕ → Parisi.Spin (Parisi.Torus d L))
    (i j : ℕ) (y : Parisi.Torus d L) : |Parisi.u σ i j y| = 1 := by
  unfold Parisi.u
  rw [abs_mul, sign_abs_one, sign_abs_one, one_mul]

private lemma torusK_nonneg' {d : Parisi.Dim} {L : Parisi.Side} (x y : Parisi.Torus d L) :
    0 ≤ Parisi.torusK d L x y := by
  unfold Parisi.torusK
  split_ifs <;> positivity

private lemma torusK_le_one {d : Parisi.Dim} {L : Parisi.Side} (x y : Parisi.Torus d L)
    (hK : ∑ z, Parisi.torusK d L x z ≤ 1) : Parisi.torusK d L x y ≤ 1 :=
  (Finset.single_le_sum (f := fun z => Parisi.torusK d L x z)
    (fun z _ => torusK_nonneg' x z) (Finset.mem_univ y)).trans hK

private lemma act_torusK_le_one {d : Parisi.Dim} {L : Parisi.Side} (x : Parisi.Torus d L)
    (w : Parisi.Torus d L → ℝ) (hw : ∀ y, |w y| ≤ 1)
    (hK : ∑ z, Parisi.torusK d L x z ≤ 1) :
    |Parisi.Spatial.act (Parisi.torusK d L) w x| ≤ 1 := by
  unfold Parisi.Spatial.act
  calc |∑ y, Parisi.torusK d L x y * w y|
      ≤ ∑ y, |Parisi.torusK d L x y * w y| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ y, Parisi.torusK d L x y := by
        apply Finset.sum_le_sum
        intro y _
        rw [abs_mul, abs_of_nonneg (torusK_nonneg' x y)]
        exact mul_le_of_le_one_right (torusK_nonneg' x y) (hw y)
    _ ≤ 1 := hK

private lemma real_abs_sub_le_two {p q : ℝ} (hp : |p| ≤ 1) (hq : |q| ≤ 1) :
    |p - q| ≤ 2 := by
  obtain ⟨p1, p2⟩ := abs_le.mp hp
  obtain ⟨q1, q2⟩ := abs_le.mp hq
  rw [abs_le]
  constructor <;> linarith

private lemma real_row_bound {A B K0 f : ℝ} (hA : |A| ≤ 1) (hB : |B| ≤ 1)
    (hK0 : 0 ≤ K0) (hK1 : K0 ≤ 1) (hf : |f| ≤ 2) : |A - B + K0 * f| ≤ 4 := by
  have hT : |K0 * f| ≤ 2 := by
    rw [abs_mul, abs_of_nonneg hK0]
    calc K0 * |f| ≤ 1 * |f| := mul_le_mul_of_nonneg_right hK1 (abs_nonneg f)
      _ ≤ 2 := by linarith
  obtain ⟨a1, a2⟩ := abs_le.mp hA
  obtain ⟨b1, b2⟩ := abs_le.mp hB
  obtain ⟨t1, t2⟩ := abs_le.mp hT
  rw [abs_le]
  constructor <;> linarith

public theorem SRScoreRowsFromKernel : Parisi.SRScoreRowsFromKernelStatement := by
  unfold Parisi.SRScoreRowsFromKernelStatement Parisi.SRScoreKernelStatement
    Parisi.SRScoreRowsStatement
  intro hK d L x s σ a a'
  have hKd := hK d L
  have hw : ∀ y, |Parisi.u σ a a' y| ≤ 1 := fun y => (u_abs_one σ a a' y).le
  have hA : |Parisi.Spatial.act (Parisi.torusK d L) (Parisi.u σ a a') x| ≤ 1 :=
    act_torusK_le_one x (Parisi.u σ a a') hw (hKd x)
  have hB : |Parisi.Spatial.act (Parisi.torusK d L) (Parisi.u σ a a') (x + s)| ≤ 1 :=
    act_torusK_le_one (x + s) (Parisi.u σ a a') hw (hKd (x + s))
  have hφ : |Parisi.Spatial.phiDiff s a a' σ x| ≤ 2 :=
    real_abs_sub_le_two (p := Parisi.u σ a a' x) (q := Parisi.u σ a a' (x + s)) (hw x) (hw (x + s))
  have hrow : |Parisi.Spatial.row s a a' σ x| ≤ 4 :=
    real_row_bound (A := Parisi.Spatial.act (Parisi.torusK d L) (Parisi.u σ a a') x)
      (B := Parisi.Spatial.act (Parisi.torusK d L) (Parisi.u σ a a') (x + s))
      (K0 := Parisi.torusK d L 0 s) (f := Parisi.Spatial.phiDiff s a a' σ x)
      hA hB (torusK_nonneg' 0 s) (torusK_le_one 0 s (hKd 0)) hφ
  refine ⟨hrow, ?_⟩
  unfold Parisi.Spatial.pairScore
  rw [abs_neg, abs_mul]
  exact mul_le_mul_of_nonneg_right hφ (abs_nonneg _)

end Parisi.SwapRemainder.Proofs
