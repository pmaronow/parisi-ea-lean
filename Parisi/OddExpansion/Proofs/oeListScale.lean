module
public import Parisi.OddExpansion.Statements.Blend

namespace Parisi.OddExpansion.Proofs

private lemma oeScaleList_mass (a : ℝ) {X : Type} (l : List (ℝ × X)) :
    Parisi.Spatial.mass (Parisi.oeScaleList a l) = |a| * Parisi.Spatial.mass l := by
  induction l with
  | nil => simp [Parisi.oeScaleList, Parisi.Spatial.mass]
  | cons u l ih =>
    simp only [Parisi.oeScaleList, Parisi.Spatial.mass, List.map_cons, List.sum_cons,
      abs_mul] at ih ⊢
    linear_combination ih

private lemma oeScaleList_eval (a : ℝ) {X : Type} (l : List (ℝ × X)) (f : X → ℝ) :
    Parisi.Spatial.evalList (Parisi.oeScaleList a l) f = a * Parisi.Spatial.evalList l f := by
  induction l with
  | nil => simp [Parisi.oeScaleList, Parisi.Spatial.evalList]
  | cons u l ih =>
    simp only [Parisi.oeScaleList, Parisi.Spatial.evalList, List.map_cons, List.sum_cons] at ih ⊢
    linear_combination ih

private lemma oeScaleList_filter (a : ℝ) {X : Type} (l : List (ℝ × X)) (P : X → Bool) :
    (Parisi.oeScaleList a l).filter (fun z => P z.2) =
      Parisi.oeScaleList a (l.filter (fun z => P z.2)) := by
  simp [Parisi.oeScaleList, List.filter_map, Function.comp_def]

public theorem oeListScale : Parisi.oeListScaleStatement := by
  intro X l a
  exact ⟨oeScaleList_mass a l, fun f => oeScaleList_eval a l f, fun P => oeScaleList_filter a l P⟩

end Parisi.OddExpansion.Proofs
