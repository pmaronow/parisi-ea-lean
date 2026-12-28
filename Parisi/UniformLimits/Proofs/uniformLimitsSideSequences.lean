module
public import Parisi.UniformLimits.Statements.BoundedSides

open Filter Topology

namespace Parisi.UniformLimits.Proofs

open Classical in
private noncomputable def pickSide (r : Dim → Side → ℝ) (a : ℝ) (y : Dim → ℝ) (d : Dim) : Side :=
  if h : ∃ i : Parisi.smallSides d a, y d = r d i.val then (Classical.choose h).val else ⟨3, le_rfl⟩

private theorem pickSide_le (r : Dim → Side → ℝ) (a : ℝ) (y : Dim → ℝ) (d : Dim)
    (h : ∃ i : Parisi.smallSides d a, y d = r d i.val) :
    (((pickSide r a y d).val : ℕ) : ℝ) ≤ Parisi.scale d a := by
  unfold pickSide
  split
  · rename_i h'
    exact (Classical.choose h').property
  · contradiction

private theorem pickSide_spec (r : Dim → Side → ℝ) (a : ℝ) (y : Dim → ℝ) (d : Dim)
    (h : ∃ i : Parisi.smallSides d a, y d = r d i.val) :
    r d (pickSide r a y d) = y d := by
  unfold pickSide
  split
  · rename_i h'
    exact (Classical.choose_spec h').symm
  · contradiction

private theorem forward_direction (r : Dim → Side → ℝ) (a b : ℝ)
    (hA : ∀ L : Dim → Side, (∀ᶠ d in atTop, ((L d).val : ℝ) ≤ Parisi.scale d a) →
      Tendsto (fun d => r d (L d)) atTop (𝓝 b)) :
    ∀ y : Dim → ℝ, (∀ᶠ d in atTop, ∃ i : Parisi.smallSides d a, y d = r d i.val) →
      Tendsto y atTop (𝓝 b) := by
  intro y hy
  have hL : ∀ᶠ d in atTop, ((pickSide r a y d).val : ℝ) ≤ Parisi.scale d a :=
    hy.mono fun d hd => pickSide_le r a y d hd
  have hEq : (fun d => r d (pickSide r a y d)) =ᶠ[atTop] y :=
    hy.mono fun d hd => pickSide_spec r a y d hd
  exact Tendsto.congr' hEq (hA (pickSide r a y) hL)

private theorem backward_direction (r : Dim → Side → ℝ) (a b : ℝ)
    (hB : ∀ y : Dim → ℝ, (∀ᶠ d in atTop, ∃ i : Parisi.smallSides d a, y d = r d i.val) →
      Tendsto y atTop (𝓝 b)) :
    ∀ L : Dim → Side, (∀ᶠ d in atTop, ((L d).val : ℝ) ≤ Parisi.scale d a) →
      Tendsto (fun d => r d (L d)) atTop (𝓝 b) := by
  intro L hL
  refine hB (fun d => r d (L d)) ?_
  exact hL.mono fun d hd => ⟨⟨L d, hd⟩, rfl⟩

public theorem uniformLimitsSideSequences : Parisi.uniformLimitsSideSequencesStatement := by
  unfold Parisi.uniformLimitsSideSequencesStatement
  intro r a b
  exact ⟨forward_direction r a b, backward_direction r a b⟩

end Parisi.UniformLimits.Proofs
