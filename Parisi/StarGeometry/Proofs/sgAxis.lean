module
public import Parisi.StarGeometry.Statements.Design

namespace Parisi.StarGeometry.Proofs

private lemma one_ne_zero_of_side (L : Parisi.Side) : (1 : ZMod L.val) ≠ 0 := by
  have hL : L.val ≠ 1 := by
    have h := L.property
    omega
  have : Nontrivial (ZMod L.val) := ZMod.nontrivial_iff.mpr hL
  exact one_ne_zero

private lemma axis_injective_of_side (L : Parisi.Side) {d : Parisi.Dim} :
    Function.Injective (fun i : Parisi.Axis d => (Parisi.axis i : Parisi.Torus d L)) := by
  intro i j h
  by_contra hne
  have h1 : (Parisi.axis i : Parisi.Torus d L) i = (Parisi.axis j : Parisi.Torus d L) i :=
    congrFun h i
  unfold Parisi.axis at h1
  have h2 : (1 : ZMod L.val) = 0 := by
    simpa [hne] using h1
  exact one_ne_zero_of_side L h2

public theorem sgAxis : Parisi.sgAxisStatement := by
  unfold Parisi.sgAxisStatement
  intro d L
  exact ⟨one_ne_zero_of_side L, axis_injective_of_side L⟩

end Parisi.StarGeometry.Proofs
