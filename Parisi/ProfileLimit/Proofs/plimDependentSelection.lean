module
public import Parisi.ProfileLimit.Statements.Uniform

namespace Parisi.ProfileLimit.Proofs

open Filter Topology

private theorem plimDependentSelection_aux (I : Parisi.Dim → Type)
    (r : ∀ d, I d → ℝ) (b : ℝ) (hI : ∀ d, Nonempty (I d))
    (hr : ∀ i : ∀ d, I d, Tendsto (fun d => r d (i d)) atTop (𝓝 b))
    (y : Parisi.Dim → ℝ) (hy : ∀ᶠ d in atTop, ∃ i, y d = r d i) :
    Tendsto y atTop (𝓝 b) := by
  classical
  have key : ∀ d, ∃ i : I d, (∃ j, y d = r d j) → y d = r d i := by
    intro d
    by_cases h : ∃ j, y d = r d j
    · obtain ⟨j, hj⟩ := h
      exact ⟨j, fun _ => hj⟩
    · exact ⟨(hI d).some, fun h' => absurd h' h⟩
  choose s hs using key
  have hcongr : (fun d => r d (s d)) =ᶠ[atTop] y := by
    filter_upwards [hy] with d hd
    exact (hs d hd).symm
  exact Tendsto.congr' hcongr (hr s)

public theorem plimDependentSelection : Parisi.plimDependentSelectionStatement := by
  intro I r b hI hr y hy
  exact plimDependentSelection_aux I r b hI hr y hy

end Parisi.ProfileLimit.Proofs
