module
public import Parisi.LocalChain.Statements.Forms

namespace Parisi.LocalChain.Proofs

open Parisi Parisi.Spatial

private theorem sum_flatMap_map {α β : Type} (A : List α) (k : α → List β)
    (f : β → ℝ) :
    ((A.flatMap k).map f).sum = (A.map fun a => ((k a).map f).sum).sum := by
  induction A with
  | nil => simp
  | cons a A ih =>
    simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons,
      List.sum_cons, ih]

private theorem mass_pair_row {d : Dim} {L : Side} (a : Atom d L) (B : List (Atom d L)) :
    ((B.map (lcPair a)).map (fun x => |x.scalar|)).sum =
      |a.scalar| * (B.map (fun x => |x.scalar|)).sum := by
  induction B with
  | nil => simp
  | cons b B ih =>
    simp only [List.map_cons, List.sum_cons, ih, lcPair, abs_mul]
    ring

private theorem value_pair_row {d : Dim} {L : Side} (a : Atom d L) (B : List (Atom d L))
    (m : Config d L) :
    ((B.map (lcPair a)).map (fun x => x.scalar * x.test m)).sum =
      (a.scalar * a.test m) * (B.map (fun x => x.scalar * x.test m)).sum := by
  induction B with
  | nil => simp
  | cons b B ih =>
    simp only [List.map_cons, List.sum_cons, ih, lcPair]
    ring

private theorem mass_times {d : Dim} {L : Side} (F G : Form d L) :
    (lcTimes F G).mass = F.mass * G.mass := by
  unfold Form.mass
  show ((F.atoms.flatMap fun a => G.atoms.map (lcPair a)).map
      (fun x => |x.scalar|)).sum =
    (F.atoms.map fun a => |a.scalar|).sum * (G.atoms.map fun b => |b.scalar|).sum
  rw [sum_flatMap_map]
  simp only [mass_pair_row]
  rw [← List.sum_map_mul_right]

private theorem value_times {d : Dim} {L : Side} (F G : Form d L)
    (σ : Config d L) (x : Torus d L) :
    (lcTimes F G).value σ x = F.value σ x * G.value σ x := by
  unfold Form.value
  show ((F.atoms.flatMap fun a => G.atoms.map (lcPair a)).map
      (fun y => y.scalar * y.test (move σ x))).sum =
    (F.atoms.map fun a => a.scalar * a.test (move σ x)).sum *
      (G.atoms.map fun b => b.scalar * b.test (move σ x)).sum
  rw [sum_flatMap_map]
  simp only [value_pair_row]
  rw [← List.sum_map_mul_right]

public theorem LCFormProductSums : Parisi.LCFormProductSumsStatement := by
  intro d L F G
  exact ⟨mass_times F G, fun σ x => value_times F G σ x⟩

public theorem _root_.Parisi.LCFormProductSums : Parisi.LCFormProductSumsStatement :=
  Parisi.LocalChain.Proofs.LCFormProductSums

end Parisi.LocalChain.Proofs
