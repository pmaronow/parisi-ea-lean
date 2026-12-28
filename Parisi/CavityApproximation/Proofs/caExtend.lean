module
public import Parisi.CavityApproximation.Statements.Continuity
public import Mathlib.Topology.TietzeExtension
public import Mathlib.Topology.ContinuousOn

namespace Parisi.CavityApproximation.Proofs

private theorem caExtend_aux (C : ℝ) (hs : IsClosed {R : Parisi.Overlaps C | Parisi.Gram R})
    (f : Parisi.Overlaps C → ℝ) (hf : ContinuousOn f {R : Parisi.Overlaps C | Parisi.Gram R}) :
    ∃ g : C(Parisi.Overlaps C, ℝ), ∀ R, Parisi.Gram R → f R = g R := by
  let G : Set (Parisi.Overlaps C) := {R | Parisi.Gram R}
  let F : C(G, ℝ) := ⟨G.domRestrict f, hf.domRestrict⟩
  obtain ⟨g, hg⟩ := ContinuousMap.exists_restrict_eq hs F
  refine ⟨g, fun R hR => ?_⟩
  have h := DFunLike.congr_fun hg ⟨R, hR⟩
  exact h.symm

public theorem caExtend : Parisi.caExtendStatement := by
  unfold Parisi.caExtendStatement
  intro C hC f hf
  exact caExtend_aux C hC f hf

end Parisi.CavityApproximation.Proofs
