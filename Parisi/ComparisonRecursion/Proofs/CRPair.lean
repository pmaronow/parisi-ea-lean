module
public import Parisi.ComparisonRecursion.Statements.Positive

namespace Parisi.ComparisonRecursion.Proofs

private theorem one_le_dim_real (d : Parisi.Dim) : (1 : ℝ) ≤ (d.val : ℝ) := by
  have h1 : 1 ≤ d.val := d.pos
  exact_mod_cast h1

private theorem budget_mono_of_le (d : Parisi.Dim) (D K : ℝ) (m : ℕ) (hD : D ≤ K) :
    Parisi.Spatial.budget d D m ≤ Parisi.Spatial.budget d K m := by
  unfold Parisi.Spatial.budget
  apply Real.rpow_le_rpow_of_exponent_le (one_le_dim_real d)
  gcongr

private theorem crH_mono_of_le (d : Parisi.Dim) (D K : ℝ) (m : ℕ) (hD : D ≤ K) :
    Real.rpow d.val (D - m) ≤ Parisi.crH d K m := by
  unfold Parisi.crH
  apply Real.rpow_le_rpow_of_exponent_le (one_le_dim_real d)
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  linarith

private theorem weight_nonneg_of_eta (d : Parisi.Dim) (j : ℕ) (hη : 0 ≤ Parisi.Spatial.eta d) :
    0 ≤ Parisi.Spatial.w d j := by
  unfold Parisi.Spatial.w
  split_ifs
  · exact zero_le_one
  · exact hη

public theorem CRPair : Parisi.CRPairStatement := by
  intro p d L c A K h B m n v R hB hext hη F e r hF he hw i
  obtain ⟨D, hD, hpair⟩ := h.pair
  have hbound := (hpair m n v R B hB hext i).1 F e r hF he hw
  have hg : 0 ≤ Parisi.Spatial.g p d L i := h.base.grad i
  have hwt : 0 ≤ Parisi.Spatial.w d (Parisi.Spatial.len e.chain) :=
    weight_nonneg_of_eta d _ hη
  have hB' := budget_mono_of_le d D K m hD
  have hC := crH_mono_of_le d D K m hD
  exact hbound.trans
    (add_le_add (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hB' hwt) hg) hC)

end Parisi.ComparisonRecursion.Proofs
