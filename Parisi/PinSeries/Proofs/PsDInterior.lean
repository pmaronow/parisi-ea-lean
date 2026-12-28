module
public import Parisi.PinSeries.Statements.Derivatives
public import Mathlib.Analysis.Calculus.SmoothSeries

namespace Parisi.PinSeries.Proofs

open Set

public theorem PsDInterior : Parisi.PsDInteriorStatement := by
  intro f f' g g' hf hg hsum hu θ hθ
  rcases hu with ⟨u, hu_sum, hu_bd⟩
  have hIcc : Ioo (0:ℝ) 1 ⊆ Icc (0:ℝ) 1 := Set.Ioo_subset_Icc_self
  have hderiv : ∀ k : ℕ, ∀ y ∈ Ioo (0:ℝ) 1, HasDerivAt (f k) (f' k y) y := fun k y hy =>
    (hf k y (hIcc hy)).hasDerivAt (Icc_mem_nhds hy.1 hy.2)
  have hbound : ∀ k : ℕ, ∀ y ∈ Ioo (0:ℝ) 1, ‖f' k y‖ ≤ u k :=
    fun k y hy => hu_bd k y (hIcc hy)
  have hsum0 : Summable fun k => f k θ := (hsum θ (hIcc hθ)).summable
  have hT := hasDerivAt_tsum_of_isPreconnected hu_sum isOpen_Ioo isPreconnected_Ioo
    hderiv hbound hθ hsum0 hθ
  have hevent : g =ᶠ[nhds θ] (fun z => ∑' k, f k z) := by
    filter_upwards [Icc_mem_nhds hθ.1 hθ.2] with z hz
    exact ((hsum z hz).tsum_eq).symm
  have hGd : HasDerivAt g (∑' k, f' k θ) θ := hT.congr_of_eventuallyEq hevent
  have hgd : HasDerivAt g (g' θ) θ := (hg θ (hIcc hθ)).hasDerivAt (Icc_mem_nhds hθ.1 hθ.2)
  have heq : g' θ = ∑' k, f' k θ := hgd.unique hGd
  have hsumd : Summable fun k => f' k θ :=
    Summable.of_norm_bounded hu_sum (fun k => hu_bd k θ (hIcc hθ))
  rw [heq]
  exact hsumd.hasSum

end Parisi.PinSeries.Proofs
