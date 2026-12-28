module
public import Parisi.Branch.Statements.Moment

namespace Parisi.Branch.Proofs

open MeasureTheory

private lemma section_bound_of_dominated {n : ℕ} (x : Parisi.Branch.Site n)
    (hm : x.moments)
    (Z : Type) [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
    (f : x.A → x.G → Z) (K : ℝ) (hK : 0 ≤ K)
    (hsm : StronglyMeasurable (Function.uncurry f))
    (hdom : ∀ a g, ‖f a g‖ ≤ K * x.major a g) (a : x.A) :
    Integrable (f a) x.μG ∧ ‖∫ g, f a g ∂x.μG‖ ≤ K * x.d.W := by
  unfold Parisi.Branch.Site.moments at hm
  obtain ⟨_, hM⟩ := hm
  have hmaj : Integrable (x.major a) x.μG := (hM a).1
  have hW : (∫ g, x.major a g ∂x.μG) ≤ x.d.W := (hM a).2
  have hsecm : StronglyMeasurable (f a) := by
    have hc : Measurable (fun g : x.G => (a, g)) := measurable_const.prodMk measurable_id
    exact hsm.comp_measurable hc
  have hdomK : Integrable (fun g => K * x.major a g) x.μG := hmaj.const_mul K
  have hint : Integrable (f a) x.μG :=
    Integrable.mono' hdomK hsecm.aestronglyMeasurable (ae_of_all _ (fun g => hdom a g))
  refine ⟨hint, ?_⟩
  calc ‖∫ g, f a g ∂x.μG‖ ≤ ∫ g, ‖f a g‖ ∂x.μG := norm_integral_le_integral_norm _
    _ ≤ ∫ g, K * x.major a g ∂x.μG :=
        integral_mono hint.norm hdomK (fun g => hdom a g)
    _ = K * ∫ g, x.major a g ∂x.μG := integral_const_mul K _
    _ ≤ K * x.d.W := mul_le_mul_of_nonneg_left hW hK

public theorem BranchSection : Parisi.BranchSectionStatement := by
  unfold Parisi.BranchSectionStatement
  intro n x hm Z _ _ _ f K hK hsm hdom a
  exact section_bound_of_dominated x hm Z f K hK hsm hdom a

end Parisi.Branch.Proofs
