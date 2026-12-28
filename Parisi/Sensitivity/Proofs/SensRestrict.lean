module
public import Parisi.Sensitivity.Statements.Site

namespace Parisi.Sensitivity.Proofs

open MeasureTheory ProbabilityTheory Set

private lemma sensRestrict_map (A I : Type) (e : A → I) (he : Function.Injective e) :
    (Measure.infinitePi fun _ : I => gaussianReal 0 1).map
        (fun z : I → ℝ => fun j => z (e j)) =
      Measure.infinitePi fun _ : A => gaussianReal 0 1 := by
  let E : A ≃ Set.range e := Equiv.ofInjective e he
  have h1 : (Measure.infinitePi fun _ : I => gaussianReal 0 1).map (Set.range e).domRestrict =
      Measure.infinitePi fun _ : Set.range e => gaussianReal 0 1 :=
    Measure.infinitePi_map_restrict' (fun _ : I => gaussianReal 0 1)
  have h2 : (Measure.infinitePi fun _ : Set.range e => gaussianReal 0 1).map
      (Equiv.piCongrLeft (fun _ : A => ℝ) E.symm) =
        Measure.infinitePi fun _ : A => gaussianReal 0 1 :=
    Measure.infinitePi_map_piCongrLeft (X := fun _ : A => ℝ) (fun _ : A => gaussianReal 0 1) E.symm
  have hF : (fun z : I → ℝ => fun j => z (e j)) =
      (Equiv.piCongrLeft (fun _ : A => ℝ) E.symm) ∘ (Set.range e).domRestrict := by
    funext z a
    simp [Function.comp_apply, Equiv.piCongrLeft_apply_eq_cast]
    rfl
  have hm : Measurable ((Set.range e).domRestrict : (I → ℝ) → (Set.range e → ℝ)) := by
    fun_prop
  have hgf : (Equiv.piCongrLeft (fun _ : A => ℝ) E.symm : (Set.range e → ℝ) → (A → ℝ)) =
      fun f a => f (E a) := by
    funext f a
    simp [Equiv.piCongrLeft_apply_eq_cast]
  have hg : Measurable (Equiv.piCongrLeft (fun _ : A => ℝ) E.symm :
      (Set.range e → ℝ) → (A → ℝ)) := by
    rw [hgf]
    exact measurable_pi_iff.mpr (fun a => measurable_pi_apply (E a))
  rw [hF, ← Measure.map_map hg hm, h1, h2]

public theorem SensRestrict : Parisi.SensRestrictStatement := by
  intro A I e he
  refine ⟨?_, ?_⟩
  · fun_prop
  · show Measure.map (fun z : I → ℝ => fun j => z (e j))
        (Measure.infinitePi fun _ : I => gaussianReal 0 1) =
      Measure.infinitePi fun _ : A => gaussianReal 0 1
    exact sensRestrict_map A I e he

end Parisi.Sensitivity.Proofs
