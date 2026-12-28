module
public import Parisi.Chaining.Statements.Image

namespace Parisi.Chaining.Proofs

open MeasureTheory

private theorem maxVal_eq_ciSup {I : Type} [Fintype I] [Nonempty I] (f : I → ℝ) :
    Parisi.Local.maxVal f = ⨆ i, f i := by
  unfold Parisi.Local.maxVal
  exact Finset.sup'_univ_eq_ciSup f

private theorem ae_witness {Ω T I : Type} [MeasurableSpace Ω] [Fintype T] [Fintype I]
    (μ : Measure Ω) (X : T → Ω → ℝ) (r : I → T)
    (hwit : ∀ v, ∃ i, ∀ᵐ x ∂μ, X (r i) x = X v x) :
    ∀ᵐ x ∂μ, ∀ v, ∃ i, X (r i) x = X v x := by
  have h : ∀ v, ∀ᵐ x ∂μ, ∃ i, X (r i) x = X v x := by
    intro v
    obtain ⟨i, hi⟩ := hwit v
    exact hi.mono fun x hx => ⟨i, hx⟩
  exact ae_all_iff.2 h

private theorem ae_max_eq {Ω T I : Type} [MeasurableSpace Ω] [Fintype T] [Nonempty T]
    [Fintype I] [Nonempty I] (μ : Measure Ω) (X : T → Ω → ℝ) (r : I → T)
    (hwit : ∀ v, ∃ i, ∀ᵐ x ∂μ, X (r i) x = X v x) :
    ∀ᵐ x ∂μ, Parisi.Local.maxVal (fun v => X v x) = ⨆ i, X (r i) x := by
  filter_upwards [ae_witness μ X r hwit] with x hx
  have hm : Parisi.Local.maxVal (fun v => X v x) = ⨆ v, X v x :=
    maxVal_eq_ciSup (fun v => X v x)
  rw [hm]
  apply le_antisymm
  · apply ciSup_le
    intro v
    obtain ⟨i, hi⟩ := hx v
    exact (le_of_eq hi.symm).trans (le_ciSup (Set.finite_range (fun i => X (r i) x)).bddAbove i)
  · apply ciSup_le
    intro i
    exact le_ciSup (Set.finite_range (fun v => X v x)).bddAbove (r i)

public theorem ChainingRestriction : Parisi.ChainingRestrictionStatement := by
  unfold Parisi.ChainingRestrictionStatement
  intro Ω T I _ _ _ _ _ P X r hwit hint
  have hae := ae_max_eq P.toMeasure X r hwit
  have hcongr : (fun x => ⨆ i, X (r i) x) =ᵐ[P.toMeasure]
      (fun x => Parisi.Local.maxVal (fun v => X v x)) :=
    hae.mono fun x hx => hx.symm
  refine ⟨hae, hint.congr hcongr, ?_⟩
  exact (integral_congr_ae hcongr).symm

end Parisi.Chaining.Proofs
