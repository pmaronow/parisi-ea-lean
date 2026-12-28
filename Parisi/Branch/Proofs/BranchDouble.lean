module
public import Parisi.Branch.Statements.Flip

namespace Parisi.Branch.Proofs

open MeasureTheory

private theorem integral_turn_eq {V : Type} [MeasurableSpace (V → ℝ)] (μ : Measure (V → ℝ))
    (turn : (V → ℝ) → (V → ℝ)) (hturn : MeasurePreserving turn μ μ) (g : (V → ℝ) → ℂ)
    (hg : Measurable g) :
    ∫ z, g (turn z) ∂μ = ∫ z, g z ∂μ := by
  have h := integral_map (μ := μ) (φ := turn) hturn.measurable.aemeasurable
    (hg.aestronglyMeasurable (μ := Measure.map turn μ))
  rw [hturn.map_eq] at h
  exact h.symm

public theorem BranchDouble : Parisi.BranchDoubleStatement := by
  intro n x hflip hcov k hS hsplit hint
  obtain ⟨-, hturn, -⟩ := hflip
  have hPm : Measurable x.parts := MeasurePreserving.measurable hsplit
  have hg : Measurable (fun z => x.splitTest k (x.parts z)) := hS.comp hPm
  have hcov' : x.cov k = ∫ z, (x.splitTest k (x.parts z) + x.splitTest k (x.parts (x.turn z)))
      ∂x.μZ := by
    unfold Parisi.Branch.Site.cov Parisi.Local.factorCov
    congr 1
    funext z
    exact hcov k z
  have hint' : Integrable (fun z => x.splitTest k (x.parts (x.turn z))) x.μZ :=
    hturn.integrable_comp_of_integrable hint
  have hswap : ∫ z, x.splitTest k (x.parts (x.turn z)) ∂x.μZ
      = ∫ z, x.splitTest k (x.parts z) ∂x.μZ :=
    integral_turn_eq x.μZ x.turn hturn (fun z => x.splitTest k (x.parts z)) hg
  rw [hcov', integral_add hint hint', hswap, two_mul]

end Parisi.Branch.Proofs
