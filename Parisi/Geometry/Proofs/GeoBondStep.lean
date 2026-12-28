module
public import Parisi.Geometry.Statements.Incidence

namespace Parisi.Geometry.Proofs

private theorem geoMove_true {d : Dim} {L : Side} (x : Torus d L) (i : Axis d) :
    Parisi.geoMove x (true, i) = x + axis i :=
  rfl

private theorem geoMove_false {d : Dim} {L : Side} (x : Torus d L) (i : Axis d) :
    Parisi.geoMove x (false, i) = x - axis i :=
  rfl

private theorem bondStep_direct {d : Dim} {L : Side}
    (h : ∀ x : Torus d L, Function.Injective (Parisi.geoMove x))
    (x y : Torus d L) (i j : Axis d) (hx : x = y)
    (hi : x + axis i = y + axis j) : (x, i) = (y, j) := by
  have hm : Parisi.geoMove x (true, i) = Parisi.geoMove x (true, j) := by
    rw [geoMove_true, geoMove_true, hi, hx]
  have hij : i = j := congrArg Prod.snd (h x hm)
  rw [hx, hij]

private theorem bondStep_reversed {d : Dim} {L : Side}
    (h : ∀ x : Torus d L, Function.Injective (Parisi.geoMove x))
    (x y : Torus d L) (i j : Axis d) (hx : x = y + axis j)
    (hi : x + axis i = y) : (x, i) = (y, j) := by
  exfalso
  have hm : Parisi.geoMove x (true, i) = Parisi.geoMove x (false, j) := by
    rw [geoMove_true, geoMove_false, hi]
    exact eq_sub_of_add_eq hx.symm
  have hb : (true : Bool) = false := congrArg Prod.fst (h x hm)
  exact absurd hb (by decide)

public theorem GeoBondStep : Parisi.GeoBondStepStatement := by
  intro d L h
  rintro ⟨x, i⟩ ⟨y, j⟩ heq
  dsimp only at heq
  rw [Sym2.eq_iff] at heq
  rcases heq with ⟨hx, hi⟩ | ⟨hx, hi⟩
  · exact bondStep_direct h x y i j hx hi
  · exact bondStep_reversed h x y i j hx hi

end Parisi.Geometry.Proofs
