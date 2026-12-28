-- Modified for this formalization. See THIRD_PARTY_NOTICES.md.
module

public import Mathlib.Analysis.InnerProductSpace.LinearPMap
public import Mathlib.Analysis.InnerProductSpace.LaxMilgram

@[expose] public section

noncomputable section

open InnerProductSpace

open scoped RealInnerProductSpace

namespace FunctionalInequalities.Analysis.Semigroup

variable {H₀ H₁ : Type*} [NormedAddCommGroup H₀] [InnerProductSpace ℝ H₀] [CompleteSpace H₀]
  [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]

theorem completeSpace_graph (T : H₀ →ₗ.[ℝ] H₁) (hT : T.IsClosed) : CompleteSpace T.graph :=
  hT.completeSpace_coe

omit [CompleteSpace H₀] [CompleteSpace H₁] in

theorem min_one_mul_graphNormSq_le (T : H₀ →ₗ.[ℝ] H₁) (s : ℝ) (u : T.domain) :
    min 1 s * (‖(u : H₀)‖ ^ 2 + ‖T u‖ ^ 2) ≤ ‖(u : H₀)‖ ^ 2 + s * ‖T u‖ ^ 2 := by
  have ha : (0 : ℝ) ≤ ‖(u : H₀)‖ ^ 2 := sq_nonneg _
  have hb : (0 : ℝ) ≤ ‖T u‖ ^ 2 := sq_nonneg _
  calc min 1 s * (‖(u : H₀)‖ ^ 2 + ‖T u‖ ^ 2)
      = min 1 s * ‖(u : H₀)‖ ^ 2 + min 1 s * ‖T u‖ ^ 2 := by ring
    _ ≤ 1 * ‖(u : H₀)‖ ^ 2 + s * ‖T u‖ ^ 2 :=
        add_le_add (mul_le_mul_of_nonneg_right (min_le_left _ _) ha)
          (mul_le_mul_of_nonneg_right (min_le_right _ _) hb)
    _ = ‖(u : H₀)‖ ^ 2 + s * ‖T u‖ ^ 2 := by ring

def WeakResolvent (T : H₀ →ₗ.[ℝ] H₁) (s : ℝ) (f : H₀) (u : T.domain) : Prop :=
  ∀ v : T.domain, ⟪(u : H₀), (v : H₀)⟫ + s * ⟪T u, T v⟫ = ⟪f, (v : H₀)⟫

section WeakResolventEstimates

omit [CompleteSpace H₀] [CompleteSpace H₁]

theorem graphNormSq_eq_inner_of_weakResolvent {T : H₀ →ₗ.[ℝ] H₁} {s : ℝ} {f : H₀} {u : T.domain}
    (hu : WeakResolvent T s f u) :
    ‖(u : H₀)‖ ^ 2 + s * ‖T u‖ ^ 2 = ⟪f, (u : H₀)⟫ := by
  have := hu u
  rwa [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at this

theorem norm_le_of_weakResolvent {T : H₀ →ₗ.[ℝ] H₁} {s : ℝ} (hs : 0 < s) {f : H₀} {u : T.domain}
    (hu : WeakResolvent T s f u) : ‖(u : H₀)‖ ≤ ‖f‖ := by
  have key := graphNormSq_eq_inner_of_weakResolvent hu
  have hcs : ⟪f, (u : H₀)⟫ ≤ ‖f‖ * ‖(u : H₀)‖ := real_inner_le_norm _ _
  have hb : (0 : ℝ) ≤ s * ‖T u‖ ^ 2 := mul_nonneg hs.le (sq_nonneg _)
  rcases eq_or_lt_of_le (norm_nonneg (u : H₀)) with h0 | h0
  · rw [← h0]; exact norm_nonneg f
  · have hmul : ‖(u : H₀)‖ * ‖(u : H₀)‖ ≤ ‖f‖ * ‖(u : H₀)‖ := by nlinarith
    exact le_of_mul_le_mul_right hmul h0

theorem inner_nonneg_of_weakResolvent {T : H₀ →ₗ.[ℝ] H₁} {s : ℝ} (hs : 0 < s) {f : H₀}
    {u : T.domain} (hu : WeakResolvent T s f u) : 0 ≤ ⟪(u : H₀), f⟫ := by
  have key := graphNormSq_eq_inner_of_weakResolvent hu
  have hb : (0 : ℝ) ≤ s * ‖T u‖ ^ 2 := mul_nonneg hs.le (sq_nonneg _)
  rw [real_inner_comm]
  nlinarith [sq_nonneg ‖(u : H₀)‖]

end WeakResolventEstimates

end FunctionalInequalities.Analysis.Semigroup
