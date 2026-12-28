module
public import Parisi.Concentration.Statements.Smoothing

@[expose] public section
namespace Parisi

theorem concSmoothStep_of_kernel (hu : ConcUniformStatement) (hk : ConcKernelStatement)
    (ha : ConcAverageLipStatement) : ConcSmoothStepStatement := by
  intro n u L h ε hε
  have hc := hu (Fin n) u L h
  obtain ⟨ρ, hρ, hd, he⟩ := hk n u hc ε hε
  exact ⟨concAverage ρ u, hd, ha n ρ u L hρ hc.continuous h, he⟩

theorem concApproximation_of_step (hc : ConcClipStatement) (hs : ConcSmoothStepStatement)
    (hl : ConcClipLimitStatement) : ConcApproximationStatement := by
  intro n f L _ h
  have hclip := hc n f L h
  have hstep := fun k : ℕ => hs n _ L (hclip k).1 (1 / ((k : ℝ) + 1))
    (one_div_pos.mpr (add_pos_of_nonneg_of_pos (Nat.cast_nonneg k) one_pos))
  let Z := fun k => Classical.choose (hstep k)
  have hz := fun k => Classical.choose_spec (hstep k)
  obtain ⟨hb, hdom, hlim⟩ := hl n f Z (fun k => (hclip k).2) (fun k => (hz k).2.2)
  exact ⟨Z, fun k => ⟨(hz k).1, hb k, (hz k).2.1⟩, hdom, hlim⟩

theorem concApproximation_of_leaves (hu : ConcUniformStatement) (hc : ConcClipStatement)
    (hk : ConcKernelStatement) (ha : ConcAverageLipStatement) (hl : ConcClipLimitStatement) :
    ConcApproximationStatement :=
  concApproximation_of_step hc (concSmoothStep_of_kernel hu hk ha) hl

end Parisi
