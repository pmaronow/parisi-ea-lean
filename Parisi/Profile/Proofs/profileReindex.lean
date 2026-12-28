module
public import Parisi.Profile.Statements.Columns

namespace Parisi.Profile.Proofs

open MeasureTheory ProbabilityTheory

private theorem piCongrLeft_apply_comp {I J : Type} (E : I ≃ J) (z : J → ℝ) (i : I) :
    (MeasurableEquiv.piCongrLeft (fun _ : I => ℝ) E.symm) z i = z (E i) := by
  have h := MeasurableEquiv.piCongrLeft_apply_apply E.symm (β := fun _ : I => ℝ) z (E i)
  simp only [Equiv.symm_apply_apply] at h
  exact h

private theorem infinitePi_map_reindex {I J : Type} (E : I ≃ J) :
    (Measure.infinitePi fun _ : J => gaussianReal 0 1).map
        (MeasurableEquiv.piCongrLeft (fun _ : I => ℝ) E.symm) =
      Measure.infinitePi fun _ : I => gaussianReal 0 1 :=
  Measure.infinitePi_map_piCongrLeft (fun _ : I => gaussianReal 0 1) E.symm

public theorem profileReindex : Parisi.profileReindexStatement := by
  intro I J _ _ e he
  let E : I ≃ J := Equiv.ofBijective e he
  let g : (J → ℝ) ≃ᵐ (I → ℝ) := MeasurableEquiv.piCongrLeft (fun _ : I => ℝ) E.symm
  have hfun : (fun z : J → ℝ => z ∘ e) = ⇑g := by
    funext z i
    exact (piCongrLeft_apply_comp E z i).symm
  have hmap : (Measure.infinitePi fun _ : J => gaussianReal 0 1).map g =
      Measure.infinitePi fun _ : I => gaussianReal 0 1 :=
    infinitePi_map_reindex E
  show MeasurePreserving (fun z : J → ℝ => z ∘ e)
    (Measure.infinitePi fun _ : J => gaussianReal 0 1)
    (Measure.infinitePi fun _ : I => gaussianReal 0 1)
  rw [hfun]
  exact ⟨g.measurable, hmap⟩

end Parisi.Profile.Proofs
