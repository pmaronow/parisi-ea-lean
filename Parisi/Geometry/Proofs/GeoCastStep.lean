module
public import Parisi.Geometry.Statements.Metrics

namespace Parisi.Geometry.Proofs

private theorem geoCastStep_core (L : Side)
    (H : ∀ (u v : ZMod L.val) (n : ℤ), u - v = (n : ZMod L.val) → geoCost L u v ≤ n.natAbs)
    (a b : ZMod L.val) (m z : ℤ) (hab : a - b = (m : ZMod L.val))
    (hm : (m - z).natAbs = 1) (hz : z.natAbs + 1 = geoCost L a b) :
    ∃ c, geoCost L a c ≤ 1 ∧ geoCost L c b + 1 ≤ geoCost L a b := by
  refine ⟨(z : ZMod L.val) + b, ?_, ?_⟩
  · have h1 : a - ((z : ZMod L.val) + b) = ((m - z : ℤ) : ZMod L.val) := by
      rw [Int.cast_sub, ← hab]
      abel
    have h2 := H a ((z : ZMod L.val) + b) (m - z) h1
    rw [hm] at h2
    exact h2
  · have h1 : ((z : ZMod L.val) + b) - b = (z : ZMod L.val) := add_sub_cancel_right _ _
    have h2 := H ((z : ZMod L.val) + b) b z h1
    omega

public theorem GeoCastStep : Parisi.GeoCastStepStatement := by
  unfold Parisi.GeoCastStepStatement
  intro L H a b m z hab hm hz
  exact geoCastStep_core L H a b m z hab hm hz

end Parisi.Geometry.Proofs
