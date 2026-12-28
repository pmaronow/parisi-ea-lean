module
public import Parisi.Profile.Statements.Kernels

namespace Parisi.Profile.Proofs

open MeasureTheory

private lemma map_eq_bind_dirac_swap {B Y : Type} [MeasurableSpace B] [MeasurableSpace Y]
    (ρ : Measure B) {g : B → Y} (hg : Measurable g) :
    ρ.map g = ρ.bind (fun b => Measure.dirac (g b)) :=
  (Measure.bind_dirac_eq_map ρ hg).symm

public theorem profileBindSwap : Parisi.profileBindSwapStatement := by
  unfold Parisi.profileBindSwapStatement
  intro S B Y _ _ _ κ ρ _ _ F hF
  have hD : Measurable (fun p : S × B => (Measure.dirac (F p) : Measure Y)) :=
    Measure.measurable_dirac.comp hF
  have hrow : ∀ s : S, ρ.map (fun b => F (s, b)) =
      ρ.bind (fun b => Measure.dirac (F (s, b))) :=
    fun s => map_eq_bind_dirac_swap ρ (hF.comp (measurable_const.prodMk measurable_id))
  have hcol : ∀ b : B, κ.map (fun s => F (s, b)) =
      κ.bind (fun s => Measure.dirac (F (s, b))) :=
    fun b => map_eq_bind_dirac_swap κ (hF.comp (measurable_id.prodMk measurable_const))
  simp_rw [hrow, hcol]
  exact Measure.bind_comm (μ := κ) (ν := ρ) (f := fun s b => Measure.dirac (F (s, b))) hD

end Parisi.Profile.Proofs
