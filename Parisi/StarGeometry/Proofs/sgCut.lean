module
public import Parisi.StarGeometry.Statements.Design

namespace Parisi.StarGeometry.Proofs

private lemma sgCut_torusDist_symm (hG : Parisi.Contracts.GeometryStatement)
    (d : Parisi.Dim) (L : Parisi.Side) (x y : Parisi.Torus d L) :
    Parisi.torusDist x y = Parisi.torusDist y x :=
  ((hG d).2.2 L).1.2.1 x y

public theorem sgCut : Parisi.sgCutStatement := by
  intro hG d L S z hz hstar
  refine ⟨⟨z, hz⟩, ?_⟩
  intro A hAS hAne
  by_cases hzA : z ∈ A
  ·
    obtain ⟨y, hyS, hyA⟩ := Finset.exists_of_ssubset hAS
    have hyz : y ≠ z := fun h => hyA (h ▸ hzA)
    exact ⟨z, hzA, y, hyS, hyA, hstar y hyS hyz⟩
  ·
    obtain ⟨x, hxA⟩ := hAne
    have hsub : A ⊆ S := hAS.subset
    have hxS : x ∈ S := hsub hxA
    have hxz : x ≠ z := fun h => hzA (h ▸ hxA)
    have hd : Parisi.torusDist z x = 1 := hstar x hxS hxz
    exact ⟨x, hxA, z, hz, hzA, (sgCut_torusDist_symm hG d L x z).trans hd⟩

end Parisi.StarGeometry.Proofs
