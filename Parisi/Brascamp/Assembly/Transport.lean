module

public import Parisi.Brascamp.Statements.Transport

public section
namespace Parisi
open Local

theorem blDensity_of_normalize_reindex (hm : blNormalizeStatement) (hr : blReindexStatement) :
    blDensityStatement := by
  intro I _ n e P U hU hP
  obtain ⟨Z, h₀, hfin, hmass, hnorm⟩ := hm I P U hU hP
  obtain ⟨heq, hmap⟩ := hr I n e P U Z hmass hnorm
  exact ⟨heq.symm ▸ h₀, heq.symm ▸ hfin, hmap⟩

theorem blSmooth_of_density_pointwise_kls
    (hd : blDensityStatement) (hp : blPointwiseStatement)
    (hi : blIntegralStatement) (hk : blKLSStatement) : blSmoothStatement := by
  intro I _ _ P c hc hP f hf hf₂ hgrad
  cases isEmpty_or_nonempty I with
  | inl h =>
    have hconst : f = fun _ => f 0 := funext fun x => congrArg f (Subsingleton.elim x 0)
    rw [hconst]
    simp [varOf, energyGrad]
  | inr _ =>
    obtain ⟨U, hU, hcurv, hden⟩ := hP
    let e := (Fintype.equivFin I).symm
    obtain ⟨hpos, hfin, hmap⟩ := hd I _ e P U hU.continuous hden
    obtain ⟨hpd, hcont, hle⟩ := hp I _ e U f c hc hU hcurv hf
    obtain ⟨hint, hbound⟩ := hi I _ e P _ _ _ c hc hmap hcont hgrad hle
    have hvar := hk I _ e P U f hU hf hpd hpos hfin hmap hf₂ hint
    exact (mul_le_mul_of_nonneg_left hvar hc.le).trans hbound

end Parisi
