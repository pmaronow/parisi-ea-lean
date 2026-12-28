module
public import Parisi.UniformLimits.Statements.Selection

namespace Parisi.UniformLimits.Proofs

private theorem slice_choice (J : Type) (r : J → ℝ) (b ε : ℝ) :
    ∃ z : ℝ, (Nonempty J → ∃ i, z = r i) ∧ (|z - b| ≤ ε → ∀ i, |r i - b| ≤ ε) := by
  by_cases h : ∃ i, ε < |r i - b|
  · obtain ⟨i, hi⟩ := h
    exact ⟨r i, fun _ => ⟨i, rfl⟩, fun h2 => absurd h2 (not_le.mpr hi)⟩
  · have hall : ∀ i, |r i - b| ≤ ε := fun i => not_lt.mp (fun hi => h ⟨i, hi⟩)
    by_cases hne : Nonempty J
    · obtain ⟨i⟩ := hne
      exact ⟨r i, fun _ => ⟨i, rfl⟩, fun _ => hall⟩
    · exact ⟨b, fun hn => absurd hn hne, fun _ => hall⟩

public theorem uniformLimitsDetection : Parisi.uniformLimitsDetectionStatement := by
  unfold Parisi.uniformLimitsDetectionStatement
  intro I r b ε _
  choose y hy using fun d => slice_choice (I d) (r d) b ε
  exact ⟨y, fun d => (hy d).1, fun d => (hy d).2⟩

end Parisi.UniformLimits.Proofs
