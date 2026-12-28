module
public import Parisi.WindowCoupling.Statements.Radius

public section
open Filter
namespace Parisi
open Contracts Main

theorem wcRadiusAt_of_witness_steps (hw : WCSupportWitnessStatement)
    (hs : WCTwoStepsStatement) : WCRadiusAtStatement := by
  intro d L hD k A j x hx r s hrs hdiam l y z hy hz hne
  obtain ⟨i, u, hu, huy⟩ := hw d L hD k A j l x y hx hy
  obtain ⟨i', v, hv, hvz⟩ := hw d L hD k A j l x z hx hz
  exact hs _ _ hD r s u v y z huy hvz (hdiam i i' u hu v hv) hrs hne

theorem wcCommonRadius_of_radiusAt (hr : WCRadiusAtStatement) :
    WCCommonRadiusStatement := by
  intro hscale hgeo k hk L A b hb hdiam
  let j : Fin k := ⟨0, hk⟩
  let x : ∀ d, Torus d (L d) := fun d => Classical.choose (A d j).property
  have hx : ∀ d, x d ∈ (A d j).val := fun d => Classical.choose_spec (A d j).property
  refine ⟨x, hx, ?_⟩
  apply (hdiam.and (hscale.2 b hb).2.2.1).mono
  intro d hd
  exact hr d (L d) ((hgeo d).2.2 (L d)).1 k (A d) j (x d) (hx d)
    (scale d b) (scale d (b+1)) hd.2.2.1 hd.1

end Parisi
