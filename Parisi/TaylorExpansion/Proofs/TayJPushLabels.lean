module
public import Parisi.TaylorExpansion.Statements.Jets

namespace Parisi.TaylorExpansion.Proofs

public theorem TayJPushLabels : Parisi.TayJPushLabelsStatement := by
  intro j n A V hA hV
  unfold Parisi.tayJShape at hV ⊢
  intro u hu
  unfold Parisi.tayJPush at hu
  obtain ⟨a, ha, hu'⟩ := List.mem_flatMap.mp hu
  obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hu'
  obtain ⟨hlen, hlab⟩ := hV v hv
  obtain ⟨h1, h2, h3⟩ := hA a ha
  refine ⟨?_, ?_⟩
  · show (a.2 :: v.2).length = j + 1
    rw [List.length_cons, hlen]
  · intro z hz
    have hz' : z ∈ a.2 :: v.2 := hz
    rcases List.mem_cons.mp hz' with rfl | hz2
    · exact ⟨by omega, by omega, h3⟩
    · obtain ⟨g1, g2, g3⟩ := hlab z hz2
      exact ⟨by omega, by omega, g3⟩

end Parisi.TaylorExpansion.Proofs
