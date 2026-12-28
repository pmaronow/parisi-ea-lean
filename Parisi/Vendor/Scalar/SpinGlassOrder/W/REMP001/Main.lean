-- Modified for this formalization. See THIRD_PARTY_NOTICES.md.
module

/- SPDX-License-Identifier: Apache-2.0 -/

public import Parisi.Vendor.Scalar.SpinGlassOrder.BP.REMP.Statements
public import Parisi.Vendor.Scalar.SKMB.Paper.Hyperbolic

@[expose] public section

namespace SpinGlass.W.REMP001

open Set

theorem main : SpinGlass.BP.REMP.TanhDivArgumentAntitone := by
  have hderiv : ∀ x : ℝ, 0 < x →
      HasDerivAt (fun y : ℝ => Real.tanh y / y)
        ((Paper.sech x ^ 2 * x - Real.tanh x * 1) / x ^ 2) x := by
    intro x hx
    exact (Paper.hasDerivAt_tanh x).div (hasDerivAt_id x) hx.ne'
  have hanti : StrictAntiOn (fun y : ℝ => Real.tanh y / y) (Ioi 0) := by
    apply strictAntiOn_of_deriv_neg (convex_Ioi 0)
    · intro x hx
      exact (hderiv x (Set.mem_Ioi.mp hx)).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Ioi] at hx
      have hx0 : 0 < x := hx
      rw [(hderiv x hx0).deriv]
      apply div_neg_of_neg_of_pos
      · have h := Paper.tanh_sub_mul_sech_sq_pos hx0
        linarith
      · exact pow_pos hx0 2
  exact hanti.antitoneOn

end SpinGlass.W.REMP001
