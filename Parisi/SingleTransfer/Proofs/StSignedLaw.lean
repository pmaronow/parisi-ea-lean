module
public import Parisi.SingleTransfer.Statements.Symmetry

open MeasureTheory ProbabilityTheory

namespace Parisi.SingleTransfer.Proofs

private lemma iid_toMeasure_eq_pi (I : Type) [Fintype I] :
    (Parisi.iid I).toMeasure = Measure.pi fun _ : I => gaussianReal 0 1 := by
  show Measure.infinitePi (fun _ : I => gaussianReal 0 1) = _
  rw [Measure.infinitePi_eq_pi]

private lemma perm_coe_eq (I : Type) [Fintype I] (g : Equiv.Perm I) :
    (⇑(MeasurableEquiv.piCongrLeft (fun _ : I => ℝ) g.symm)) =
      fun z : I → ℝ => fun i => z (g i) := by
  funext z i
  have h1 := MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : I => ℝ) g.symm z (g i)
  simpa using h1

private lemma perm_measurePreserving {I : Type} [Fintype I] (g : Equiv.Perm I) :
    MeasurePreserving (fun z : I → ℝ => fun i => z (g i))
      (Measure.pi fun _ : I => gaussianReal 0 1) (Measure.pi fun _ : I => gaussianReal 0 1) := by
  have h := measurePreserving_piCongrLeft (fun _ : I => gaussianReal 0 1) g.symm
  rw [perm_coe_eq I g] at h
  exact h

private lemma sign_factor_measurePreserving (c : ℝ) (hc : c = 1 ∨ c = -1) :
    MeasurePreserving (fun x : ℝ => c * x) (gaussianReal 0 1) (gaussianReal 0 1) := by
  rcases hc with h | h
  · subst h
    simp only [one_mul]
    exact MeasurePreserving.id _
  · subst h
    refine ⟨by fun_prop, ?_⟩
    have hf : (fun x : ℝ => (-1 : ℝ) * x) = fun x => -x := by
      funext x
      ring
    rw [hf, gaussianReal_map_neg, neg_zero]

private lemma sign_measurePreserving {I : Type} [Fintype I] (e : I → ℝ)
    (he : ∀ i, e i = 1 ∨ e i = -1) :
    MeasurePreserving (fun w : I → ℝ => fun i => e i * w i)
      (Measure.pi fun _ : I => gaussianReal 0 1) (Measure.pi fun _ : I => gaussianReal 0 1) :=
  measurePreserving_pi _ _ (fun i => sign_factor_measurePreserving (e i) (he i))

private lemma signed_measurePreserving {I : Type} [Fintype I] {R : (I → ℝ) → I → ℝ}
    (hR : Parisi.ST.Signed R) :
    MeasurePreserving R (Measure.pi fun _ : I => gaussianReal 0 1)
      (Measure.pi fun _ : I => gaussianReal 0 1) := by
  obtain ⟨g, e, he, hRe⟩ := hR
  have hfun : R = (fun w : I → ℝ => fun i => e i * w i) ∘
      (fun z : I → ℝ => fun i => z (g i)) := by
    funext z i
    exact hRe z i
  rw [hfun]
  exact (sign_measurePreserving e he).comp (perm_measurePreserving g)

private lemma signed_measurable_toFun {I : Type} (g : Equiv.Perm I) (e : I → ℝ) :
    Measurable (fun z : I → ℝ => fun i => e i * z (g i)) :=
  measurable_pi_iff.mpr (fun i => by fun_prop)

private lemma signed_measurable_invFun {I : Type} (g : Equiv.Perm I) (e : I → ℝ) :
    Measurable (fun w : I → ℝ => fun j => e (g.symm j) * w (g.symm j)) :=
  measurable_pi_iff.mpr (fun j => by fun_prop)

private lemma signed_measurableEmbedding {I : Type} (g : Equiv.Perm I) (e : I → ℝ)
    (he : ∀ i, e i = 1 ∨ e i = -1) :
    MeasurableEmbedding (fun z : I → ℝ => fun i => e i * z (g i)) := by
  have hsq : ∀ i, e i * e i = 1 := by
    intro i
    rcases he i with h | h <;> rw [h] <;> norm_num
  let E : (I → ℝ) ≃ᵐ (I → ℝ) :=
    { toFun := fun z i => e i * z (g i)
      invFun := fun w j => e (g.symm j) * w (g.symm j)
      left_inv := by
        intro z
        funext j
        show e (g.symm j) * (e (g.symm j) * z (g (g.symm j))) = z j
        rw [Equiv.apply_symm_apply, ← mul_assoc, hsq, one_mul]
      right_inv := by
        intro w
        funext i
        show e i * (e (g.symm (g i)) * w (g.symm (g i))) = w i
        rw [Equiv.symm_apply_apply, ← mul_assoc, hsq, one_mul]
      measurable_toFun := signed_measurable_toFun g e
      measurable_invFun := signed_measurable_invFun g e }
  exact E.measurableEmbedding

public theorem StSignedLaw : Parisi.StSignedLawStatement := by
  intro I _ R hR
  refine ⟨?_, ?_⟩
  · rw [iid_toMeasure_eq_pi I]
    exact signed_measurePreserving hR
  · obtain ⟨g, e, he, hRe⟩ := hR
    have hfun : R = fun z : I → ℝ => fun i => e i * z (g i) := by
      funext z i
      exact hRe z i
    rw [hfun]
    exact signed_measurableEmbedding g e he

end Parisi.SingleTransfer.Proofs
