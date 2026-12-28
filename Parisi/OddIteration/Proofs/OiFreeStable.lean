module
public import Parisi.OddIteration.Statements.Collect

namespace Parisi.OddIteration.Proofs

open Parisi

private lemma oiFree_zero_cost (loss : OiPair) : oiFree loss 0 (fun _ => 0) := by
  intro i
  simp

private lemma oiFree_mono (loss : OiPair) (hloss : ∀ i, 0 ≤ loss i)
    (a b : ℝ) (z : OiPair) (hab : a ≤ b) (hz : oiFree loss a z) :
    oiFree loss b z := by
  intro i
  exact le_trans (hz i) (mul_le_mul_of_nonneg_right hab (hloss i))

private lemma oiFree_comb (loss : OiPair) (a b s : ℝ) (z y : OiPair)
    (hz : oiFree loss a z) (hy : oiFree loss b y) :
    oiFree loss (|s| * a + b) (fun i => s * z i + y i) := by
  intro i
  have h1 : |z i| ≤ a * loss i := hz i
  have h2 : |y i| ≤ b * loss i := hy i
  dsimp only
  calc |s * z i + y i| ≤ |s * z i| + |y i| := abs_add_le _ _
    _ = |s| * |z i| + |y i| := by rw [abs_mul]
    _ ≤ |s| * (a * loss i) + b * loss i :=
        add_le_add (mul_le_mul_of_nonneg_left h1 (abs_nonneg s)) h2
    _ = (|s| * a + b) * loss i := by ring

public theorem OiFreeStable : Parisi.oiFreeStableStatement := by
  intro loss hloss
  unfold oiStable
  exact ⟨oiFree_zero_cost loss,
    fun a b z ha hab hz => oiFree_mono loss hloss a b z hab hz,
    fun a b s z y _ _ hz hy => oiFree_comb loss a b s z y hz hy⟩

end Parisi.OddIteration.Proofs
