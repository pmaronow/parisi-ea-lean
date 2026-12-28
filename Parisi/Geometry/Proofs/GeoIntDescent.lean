module
public import Parisi.Geometry.Statements.Metrics

namespace Parisi.Geometry.Proofs

private theorem step_up_facts (a b : ℤ) (h : a < b) :
    (a - (a + 1)).natAbs = 1 ∧ ((a + 1) - b).natAbs + 1 = (a - b).natAbs := by
  constructor <;> omega

private theorem step_down_facts (a b : ℤ) (h : b < a) :
    (a - (a - 1)).natAbs = 1 ∧ ((a - 1) - b).natAbs + 1 = (a - b).natAbs := by
  constructor <;> omega

public theorem GeoIntDescent : Parisi.GeoIntDescentStatement := by
  unfold Parisi.GeoIntDescentStatement Parisi.geoDescent
  dsimp only
  intro a b hab
  rcases lt_or_gt_of_ne hab with h | h
  · obtain ⟨h1, h2⟩ := step_up_facts a b h
    exact ⟨a + 1, h1, h2⟩
  · obtain ⟨h1, h2⟩ := step_down_facts a b h
    exact ⟨a - 1, h1, h2⟩

end Parisi.Geometry.Proofs
