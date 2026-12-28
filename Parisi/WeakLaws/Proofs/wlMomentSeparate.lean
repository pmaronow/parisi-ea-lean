module
public import Parisi.WeakLaws.Statements.Moments

@[expose] public section
noncomputable section
open MeasureTheory

namespace Parisi.WeakLaws.Proofs

private lemma signed_eq_of_integral_eq (A B : Law Signed)
    (h : ∀ f : C(Signed, ℝ), ∫ x, f x ∂A.toMeasure = ∫ x, f x ∂B.toMeasure) : A = B := by
  apply ProbabilityMeasure.toMeasure_injective
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  exact h f.toContinuousMap

private lemma signed_exists_integral_ne (A B : Law Signed) (hAB : A ≠ B) :
    ∃ f : C(Signed, ℝ), ∫ x, f x ∂A.toMeasure ≠ ∫ x, f x ∂B.toMeasure := by
  by_contra hcon
  exact hAB (signed_eq_of_integral_eq A B fun f => by
    by_contra hne
    exact hcon ⟨f, hne⟩)

private lemma continuous_integral_coord {k : ℕ} (f : C(Signed, ℝ)) (i : Fin k) :
    Continuous fun M : Fin k → Law Signed => ∫ x, f x ∂(M i).toMeasure :=
  (ProbabilityMeasure.continuous_integral_continuousMap f).comp (continuous_apply i)

theorem wlMomentSeparate : Parisi.wlMomentSeparateStatement := by
  intro k M N hMN
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hMN
  obtain ⟨f, hf⟩ := signed_exists_integral_ne (M i) (N i) hi
  refine ⟨⟨fun P => ∫ x, f x ∂(P i).toMeasure, continuous_integral_coord f i⟩, ?_, ?_⟩
  · refine ⟨1, fun _ => i, fun _ => f, fun P => ?_⟩
    simp [evalProduct]
  · exact hf

end Parisi.WeakLaws.Proofs
