module
public import Parisi.OddIteration.Statements.Collect

namespace Parisi.OddIteration.Proofs

private theorem listMass_append {X : Type} (l m : List (ℝ × X)) :
    Parisi.Spatial.mass (l ++ m) = Parisi.Spatial.mass l + Parisi.Spatial.mass m := by
  unfold Parisi.Spatial.mass
  rw [List.map_append, List.sum_append]

private theorem listMass_scale {X : Type} (s : ℝ) (l : List (ℝ × X)) :
    Parisi.Spatial.mass (l.map fun a => (s * a.1, a.2)) = |s| * Parisi.Spatial.mass l := by
  induction l with
  | nil => simp [Parisi.Spatial.mass]
  | cons a t ih =>
    unfold Parisi.Spatial.mass at ih ⊢
    simp only [List.map_cons, List.sum_cons]
    rw [ih, abs_mul, mul_add]

private theorem atomMass_append {d : Parisi.Dim} {L : Parisi.Side}
    (l m : List (Parisi.Spatial.Atom d L)) :
    ((l ++ m).map fun a => |a.scalar|).sum =
      (l.map fun a => |a.scalar|).sum + (m.map fun a => |a.scalar|).sum := by
  rw [List.map_append, List.sum_append]

private theorem atomMass_scale {d : Parisi.Dim} {L : Parisi.Side} (s : ℝ)
    (l : List (Parisi.Spatial.Atom d L)) :
    ((l.map fun a => {a with scalar := s * a.scalar}).map fun a => |a.scalar|).sum =
      |s| * (l.map fun a => |a.scalar|).sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [ih, abs_mul, mul_add]

public theorem OiCombineMass : Parisi.oiCombineMassStatement := by
  unfold Parisi.oiCombineMassStatement
  intro d L s E G
  refine ⟨?_, ?_⟩
  · show Parisi.Spatial.mass ((E.signals.map fun a => (s * a.1, a.2)) ++ G.signals) =
      |s| * Parisi.Spatial.mass E.signals + Parisi.Spatial.mass G.signals
    rw [listMass_append, listMass_scale]
  · show (((E.correction.atoms.map fun (a : Parisi.Spatial.Atom d L) =>
          ({a with scalar := s * a.scalar} : Parisi.Spatial.Atom d L)) ++
        G.correction.atoms).map fun (a : Parisi.Spatial.Atom d L) => |a.scalar|).sum =
      |s| * (E.correction.atoms.map fun (a : Parisi.Spatial.Atom d L) => |a.scalar|).sum +
        (G.correction.atoms.map fun (a : Parisi.Spatial.Atom d L) => |a.scalar|).sum
    rw [atomMass_append, atomMass_scale]

end Parisi.OddIteration.Proofs
