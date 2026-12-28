module
public import Parisi.OddIteration.Statements.Free

namespace Parisi.OddIteration.Proofs

open Parisi Parisi.Spatial

private theorem oiResidual_eq_discount (p : Parameters) (d : Dim) (L : Side)
    (F : Field d L) (h : ℕ) (N : Node d L) (E : Expansion d L) (i : System) :
    oiResidual (oiZ p F) h N E.children i =
      oiDiscount d h * (N.eval p i F - E.regular p i F) := by
  simp only [oiResidual, oiValue, oiSum, oiZ, Expansion.regular]
  ring

public theorem OiFreeResidual : Parisi.oiFreeResidualStatement := by
  unfold Parisi.oiFreeResidualStatement
  intro _hSigns hW d L x k h F N E u hd hF hkh hcost hu0 huJ herr
  unfold Parisi.oiWeightsStatement at hW
  have key : ∀ i : System,
      |oiResidual (oiZ x.p F) h N E.children i| ≤
        x.cost 0 * (oiJ x.C x.m x.n x.v x.R * weightedError x.p i F k x.m) := by
    intro i
    obtain ⟨h0, -, hmono⟩ := hW x.p d L i x.n x.m F hd hF k
    have hdisc : (0:ℝ) ≤ oiDiscount d h := by
      unfold oiDiscount
      positivity
    have hJ : (0:ℝ) ≤ oiJ x.C x.m x.n x.v x.R := le_trans hu0 huJ
    have hmono' : oiDiscount d h * weightedError x.p i F (len N.chain) x.m ≤
        weightedError x.p i F k x.m := hmono h (len N.chain) hkh
    have hE := herr i
    rw [oiResidual_eq_discount x.p d L F h N E i]
    calc |oiDiscount d h * (N.eval x.p i F - E.regular x.p i F)|
        = oiDiscount d h * |N.eval x.p i F - E.regular x.p i F| := by
          rw [abs_mul, abs_of_nonneg hdisc]
      _ ≤ oiDiscount d h * (u * weightedError x.p i F (len N.chain) x.m) :=
          mul_le_mul_of_nonneg_left hE hdisc
      _ = u * (oiDiscount d h * weightedError x.p i F (len N.chain) x.m) := by ring
      _ ≤ u * weightedError x.p i F k x.m := mul_le_mul_of_nonneg_left hmono' hu0
      _ ≤ oiJ x.C x.m x.n x.v x.R * weightedError x.p i F k x.m :=
          mul_le_mul_of_nonneg_right huJ h0
      _ ≤ x.cost 0 * (oiJ x.C x.m x.n x.v x.R * weightedError x.p i F k x.m) :=
          le_mul_of_one_le_left (mul_nonneg hJ h0) hcost
  exact key

end Parisi.OddIteration.Proofs
