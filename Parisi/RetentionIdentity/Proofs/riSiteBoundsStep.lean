module
public import Parisi.RetentionIdentity.Statements.Bounds

open MeasureTheory ProbabilityTheory
namespace Parisi.RetentionIdentity.Proofs
open Parisi Parisi.Local

private theorem riSite_lower {p : Parameters} {f : ℝ → ℝ}
    (hEll : Integrable riEll (gaussianReal 0 p.γ.toNNReal))
    (hf : Integrable f (gaussianReal 0 p.γ.toNNReal))
    (hle : ∀ h, riEll h ≤ f h) :
    atField p riEll ≤ atField p f := by
  unfold atField
  exact integral_mono hEll hf hle

private theorem riSite_upper {p : Parameters} {f : ℝ → ℝ} {c : ℝ}
    (hEll : Integrable riEll (gaussianReal 0 p.γ.toNNReal))
    (hf : Integrable f (gaussianReal 0 p.γ.toNNReal))
    (hle : ∀ h, f h ≤ riEll h + c) :
    atField p f ≤ atField p riEll + c := by
  have hconst : Integrable (fun _ : ℝ => c) (gaussianReal 0 p.γ.toNNReal) :=
    integrable_const c
  have hsum : Integrable (fun h => riEll h + c) (gaussianReal 0 p.γ.toNNReal) :=
    hEll.add hconst
  have hmono : ∫ h, f h ∂gaussianReal 0 p.γ.toNNReal ≤
      ∫ h, (riEll h + c) ∂gaussianReal 0 p.γ.toNNReal :=
    integral_mono hf hsum hle
  have hsplit : ∫ h, (riEll h + c) ∂gaussianReal 0 p.γ.toNNReal =
      (∫ h, riEll h ∂gaussianReal 0 p.γ.toNNReal) + c := by
    rw [integral_add hEll hconst]
    simp [integral_const]
  unfold atField
  rw [← hsplit]
  exact hmono

public theorem riSiteBoundsStep : Parisi.riSiteBoundsStepStatement := by
  unfold Parisi.riSiteBoundsStepStatement Parisi.riBaseStatement Parisi.riSiteStatement
    Parisi.riSiteBoundsStatement Parisi.riC
  intro hBase hSite p V _ _ _ K hK i
  obtain ⟨hpt, hint, -⟩ := hSite p V K hK i
  have hEll : Integrable riEll (gaussianReal 0 p.γ.toNNReal) := (hBase p).1
  refine ⟨riSite_lower hEll hint (fun h => (hpt h).1), ?_⟩
  exact riSite_upper (c := p.t * row K i / 2) hEll hint (fun h => (hpt h).2)

end Parisi.RetentionIdentity.Proofs
