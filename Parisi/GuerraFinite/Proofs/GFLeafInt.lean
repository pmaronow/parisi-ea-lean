module
public import Parisi.GuerraFinite.Statements.Sections

namespace Parisi.GuerraFinite.Proofs

open MeasureTheory

private theorem leaf_inner
    (hspin : GFSpinRefStatement) (V : Type) [Fintype V] [DecidableEq V]
    (h : V → ℝ) (r : ℕ) (H : GFState V r → ℝ) (F : Cascade.Branches r → ℝ) (c : ℝ)
    (hZ : ∀ α, gfSpinZ h (fun σ => H (α, σ)) = Real.exp (c + F α)) (α : Cascade.Branches r) :
    Integrable (fun σ => Real.exp (H (α, σ))) (boltzmann (gfField h)).toMeasure ∧
      (∫ σ, Real.exp (H (α, σ)) ∂(boltzmann (gfField h)).toMeasure) =
        Real.exp (c + F α) / partition (gfField h) := by
  have h1 := hspin V h (fun σ => H (α, σ))
  refine ⟨h1.1, ?_⟩
  rw [← hZ α]
  exact h1.2

public theorem GFLeafInt : Parisi.GFLeafIntStatement := by
  intro hspin V _ _ r h w H F c hF hZ
  have hint : ∀ α, Integrable (fun σ => Real.exp (H (α, σ)))
      (boltzmann (gfField h)).toMeasure :=
    fun α => (leaf_inner hspin V h r H F c hZ α).1
  have hval : ∀ α, (∫ σ, Real.exp (H (α, σ)) ∂(boltzmann (gfField h)).toMeasure) =
      Real.exp (c + F α) / partition (gfField h) :=
    fun α => (leaf_inner hspin V h r H F c hZ α).2
  have hmeas : Measurable (fun x : GFState V r => Real.exp (H x)) :=
    measurable_of_countable _
  have hF2 : Integrable (fun α => Real.exp (c + F α) / partition (gfField h)) w.toMeasure := by
    have e : (fun α => Real.exp (c + F α) / partition (gfField h)) =
        fun α => (Real.exp c / partition (gfField h)) * Real.exp (F α) := by
      funext α
      rw [Real.exp_add]
      ring
    rw [e]
    exact hF.const_mul _
  have hprod : Integrable (fun x : GFState V r => Real.exp (H x))
      (w.toMeasure.prod (boltzmann (gfField h)).toMeasure) := by
    refine (integrable_prod_iff hmeas.aestronglyMeasurable).2
      ⟨Filter.Eventually.of_forall hint, ?_⟩
    refine hF2.congr (Filter.Eventually.of_forall fun α => ?_)
    show Real.exp (c + F α) / partition (gfField h) =
      ∫ σ, ‖Real.exp (H (α, σ))‖ ∂(boltzmann (gfField h)).toMeasure
    have hn : (fun σ => ‖Real.exp (H (α, σ))‖) = fun σ => Real.exp (H (α, σ)) :=
      funext fun σ => Real.norm_of_nonneg (Real.exp_pos _).le
    rw [hn, hval α]
  refine ⟨?_, ?_⟩
  · unfold gfRef
    exact hprod
  · unfold gfRef
    rw [integral_prod _ hprod]
    simp only [hval]
    rw [integral_div]
    simp only [Real.exp_add, integral_const_mul]

end Parisi.GuerraFinite.Proofs
