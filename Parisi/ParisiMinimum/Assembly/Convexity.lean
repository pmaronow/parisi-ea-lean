module
public import Parisi.ParisiMinimum.Statements.Convexity
import Parisi.Vendor.Scalar.SKMB.Paper.JTVariational
import Mathlib.Tactic.Ring

public section
namespace Parisi.ParisiMinimum
open Cascade Contracts

theorem momentMix_of_integral : MomentMixStatement := by
  intro μ ν θ
  have he : mix μ ν θ = Paper.parisiMix μ ν θ.val := by
    exact Subtype.ext (Paper.parisiMix_measure μ ν θ.val θ.property).symm
  rw [he]
  exact Paper.integral_parisiMix (continuous_subtype_val.pow 2) μ ν θ.val θ.property

theorem strictFunctional_of_average (ha : StrictAverageStatement) (hm : MomentMixStatement) :
    StrictFunctionalStatement := by
  intro hstrict hrec p μ ν hne θ hθ
  unfold functional
  refine (sub_lt_sub_right (ha hstrict hrec p μ ν hne θ hθ) _).trans_eq ?_
  rw [hm μ ν θ]
  ring

theorem convexFunctional_of_strict (hs : StrictFunctionalStatement) (hb : BoundaryMixStatement) :
    ConvexFunctionalStatement := by
  intro hstrict hrec p μ ν θ
  by_cases hd : μ = ν ∨ θ.val = 0 ∨ θ.val = 1
  · exact (hb μ ν θ hd (functional p)).le
  have hne : μ ≠ ν := fun e => hd (.inl e)
  have h₀ : θ.val ≠ 0 := fun e => hd (.inr (.inl e))
  have h₁ : θ.val ≠ 1 := fun e => hd (.inr (.inr e))
  exact (hs hstrict hrec p μ ν hne θ
    ⟨lt_of_le_of_ne θ.property.1 h₀.symm, lt_of_le_of_ne θ.property.2 h₁⟩).le

end Parisi.ParisiMinimum
